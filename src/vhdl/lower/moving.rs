//! Slices of constant length at a position known at run time (§8.5):
//! `x(i*8 + 7 downto i*8)` always has 8 elements. The bounds of such a
//! slice are not static, but its value packs like that of a static slice,
//! instead of going through a dynamic array for each evaluation.

use std::collections::BTreeMap;
use std::fmt::Write;

use super::leaves::DSel;
use super::packed::bounds_len;
use super::{Lw, Repr, sv_string};
use crate::vhdl::ast::Dir;
use crate::vhdl::sema::hir::*;

impl<'a> Lw<'a> {
    /// The element width and the length of slice `h` when its bounds are
    /// not static but always the same distance apart, and the array it is
    /// taken from is packed with static bounds in the slice's direction.
    /// Null slices and slices longer than the array are left to the
    /// run-time checks.
    pub(super) fn moving_slice(&mut self, h: &HExpr) -> Option<(u32, i64)> {
        let HExprKind::Slice(b, r) = &h.kind else { return None };
        if r.of_obj.is_some() || self.range_bounds(r).is_some() {
            return None;
        }
        let Repr::Pk(w, n) = self.erepr(b) else { return None };
        let (_, dir, _) = self.shape(b)?;
        if dir != r.dir {
            return None;
        }
        let len = self.range_len(r)?;
        (len >= 1 && len <= n).then_some((w, len))
    }

    /// The length of range `r` when its bounds are sums that differ by a
    /// constant (`i*8 + 7 downto i*8`).
    fn range_len(&mut self, r: &HRange) -> Option<i64> {
        let mut terms = BTreeMap::new();
        let mut dist = 0i64;
        let (hi, lo) = match r.dir {
            Dir::To => (&r.right, &r.left),
            Dir::Downto => (&r.left, &r.right),
        };
        self.add_terms(hi, 1, &mut terms, &mut dist)?;
        self.add_terms(lo, -1, &mut terms, &mut dist)?;
        if terms.values().any(|k| *k != 0) {
            return None;
        }
        dist.checked_add(1)
    }

    /// Add `k` times integer expression `e` to the sum `terms` (a factor
    /// per object) `+ sum`. Only objects, constants and the predefined
    /// `+`, `-` and `*` by a constant: evaluating those twice in one
    /// statement gives the same value. `None` for anything else.
    fn add_terms(
        &mut self,
        e: &HExpr,
        k: i64,
        terms: &mut BTreeMap<ObjId, i64>,
        sum: &mut i64,
    ) -> Option<()> {
        if !self.d.is_integer(self.base(e.ty)) {
            return None;
        }
        if let Some(v) = self.eval_env(e) {
            *sum = sum.checked_add(k.checked_mul(v.as_i64()?)?)?;
            return Some(());
        }
        match &e.kind {
            HExprKind::Obj(o) => {
                let t = terms.entry(*o).or_insert(0);
                *t = t.checked_add(k)?;
                Some(())
            }
            HExprKind::Qualified(x) | HExprKind::Convert(x) => self.add_terms(x, k, terms, sum),
            HExprKind::Call(s, args) => {
                let Some(Builtin::Op(op)) = &self.d.subprograms[*s].builtin else {
                    return None;
                };
                match (op.as_str(), args.as_slice()) {
                    ("+", [a]) => self.add_terms(a, k, terms, sum),
                    ("-", [a]) => self.add_terms(a, k.checked_neg()?, terms, sum),
                    ("+", [a, b]) => {
                        self.add_terms(a, k, terms, sum)?;
                        self.add_terms(b, k, terms, sum)
                    }
                    ("-", [a, b]) => {
                        self.add_terms(a, k, terms, sum)?;
                        self.add_terms(b, k.checked_neg()?, terms, sum)
                    }
                    ("*", [a, b]) => {
                        if !self.d.is_integer(self.base(a.ty)) || !self.d.is_integer(self.base(b.ty)) {
                            return None;
                        }
                        let (c, x) = match (self.eval_env(a), self.eval_env(b)) {
                            (Some(c), None) => (c, b),
                            (None, Some(c)) => (c, a),
                            _ => return None,
                        };
                        self.add_terms(x, k.checked_mul(c.as_i64()?)?, terms, sum)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The offset (SV) of moving slice `h` in its array. Both bounds are
    /// evaluated and checked (§8.5), as for any slice.
    pub(super) fn moving_offset(&mut self, h: &HExpr) -> Option<String> {
        let HExprKind::Slice(b, r) = &h.kind else { return None };
        let bounds = self.shape(b)?;
        let (left, right, _) = self.range_parts(r);
        let (bl, br, dn) = self.bounds_sv(bounds);
        let (f, line, _) = self.file_line(&h.loc);
        Some(format!(
            "vh_ixs({left}, {right}, {bl}, {br}, {dn}, {}, {line})",
            sv_string(&f)
        ))
    }

    /// `h` as a packed value of `n` elements of `w` bits, when it is a
    /// moving slice of that length or `(others => x)` whose length the
    /// context gives (`n`: that of the moving slice it is assigned to).
    pub(super) fn moving_ex(&mut self, h: &HExpr, w: u32, n: i64) -> Option<String> {
        match &h.kind {
            HExprKind::Qualified(x) | HExprKind::Convert(x)
                if self.ndims(h.ty) == 1 && !self.constrained_dim0(h.ty) =>
            {
                self.moving_ex(x, w, n)
            }
            HExprKind::Slice(b, _) => {
                if self.moving_slice(h)? != (w, n) {
                    return None;
                }
                let Repr::Pk(_, bn) = self.erepr(b) else { return None };
                let off = self.moving_offset(h)?;
                let base = self.ex(b);
                let get = self.pk_get_fn(w, bn, n);
                Some(format!("{get}({base}, {off})"))
            }
            _ => None,
        }
    }

    /// Value `v` for a target that is a moving slice of `n` elements of
    /// `w` bits, packed.
    pub(super) fn moving_value(&mut self, v: &HExpr, w: u32, n: i64) -> String {
        // `(others => x)`: its subtype is the target's (§9.3.3.3), so it
        // has the target's length whatever the position.
        if let HExprKind::ArrayAgg(items) = &v.kind
            && let [(choices, x)] = items.as_slice()
            && matches!(choices.as_slice(), [HChoice::Others])
            && self.ndims(v.ty) == 1
            && !matches!(self.erepr(v), Repr::Pk(..))
            && !self.d.agg_array_value(v.ty, x)
            && self.agg_len(v.ty) == Some(n)
        {
            let et = self.d.element_subtype(v.ty).unwrap_or(v.ty);
            let er = self.repr(et, &v.loc);
            let x = self.ex_as(x, &er);
            let x = self.as_tmp(x, &er.sv());
            return format!("{{{n}{{{x}[{}:0]}}}}", w - 1);
        }
        self.ex_as(v, &Repr::Pk(w, n))
    }

    /// The length of array subtype `t` when constant, its bounds static or
    /// not.
    fn agg_len(&mut self, t: TypeId) -> Option<i64> {
        if let Some(b) = self.type_bounds(t) {
            return Some(bounds_len(b));
        }
        let r = self.d.array_constraint(t)?.first()?.clone()?;
        if r.of_obj.is_some() {
            return None;
        }
        self.range_len(&r)
    }

    /// A variable assignment to a moving slice: the part stored in one
    /// step. `None` for any other target.
    pub(super) fn assign_moving(&mut self, target: &HExpr, v: &HExpr, ind: usize) -> Option<String> {
        let (w, n) = self.moving_slice(target)?;
        let HExprKind::Slice(b, _) = &target.kind else { return None };
        let Repr::Pk(_, bn) = self.erepr(b) else { return None };
        let val = self.moving_value(v, w, n);
        let off = self.moving_offset(target)?;
        let base = self.ex(b);
        let put = self.pk_put_fn(w, bn, n);
        let stored = format!("{put}({base}, {off}, {val})");
        Some(self.assign_to(b, stored, ind))
    }

    /// The path of a signal target that is a moving slice with its offset
    /// in a temporary (checked once, not for each element), after the
    /// statement storing it in `out`.
    pub(super) fn moving_path(&mut self, path: &[DSel], pad: &str, out: &mut String) -> Vec<DSel> {
        let mut path = path.to_vec();
        if let Some(DSel::Slice(off, ..)) = path.last_mut() {
            self.tmp += 1;
            let tmp = format!("vh_so{}", self.tmp);
            self.temps.push((tmp.clone(), "longint".into()));
            let _ = writeln!(out, "{pad}{tmp} = {off};");
            *off = tmp;
        }
        path
    }

    /// The function reading `len` elements from offset `off` of a packed
    /// value of `n` elements.
    fn pk_get_fn(&mut self, w: u32, n: i64, len: i64) -> String {
        let fname = format!("vh_pkget{w}_{n}_{len}");
        if self.pk_fns.insert(fname.clone()) {
            let _ = write!(
                self.type_defs,
                "  function automatic bit [{phi}:0] {fname}(bit [{hi}:0] vh_v, longint vh_off);\n    int vh_sh;\n    vh_sh = {w} * ({n} - vh_off - {len});\n    return vh_v >> vh_sh;\n  endfunction\n",
                phi = w as i64 * len - 1,
                hi = w as i64 * n - 1,
            );
        }
        fname
    }
}
