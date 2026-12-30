//! The language boundary of a mixed design: a VHDL entity instantiated
//! from SystemVerilog is lowered to a module with SV ports.
//!
//! An SV value entering the VHDL design is a driver of the port's signal
//! (a link without sources, `elab::Link`): the kernel samples the SV side
//! at the start of every simulation cycle, and an `always` block counting
//! its changes wakes the kernel when SV changes it. A VHDL value leaving
//! the design is written to the SV side after every signal update in which
//! the signal has an event. Values cross as Questa passes them: std_ulogic
//! to 4-state as `U X W -` → x, `0 L` → 0, `1 H` → 1, `Z` → z, and back as
//! 0 1 x z → `'0' '1' 'X' 'Z'`; bit and boolean as 0/1 (x and z → 0);
//! integers as 32-bit two's complement; reals as reals. A one-dimensional
//! array of integers or reals crosses as an SV unpacked array. Any other
//! composite (a record, a multi-dimensional array, an array of records or
//! of arrays) crosses as one packed `logic` vector: the left index and the
//! first field are the most significant bits, each `std_logic`, bit or
//! boolean is one bit and each integer 32 bits. A composite with a real
//! cannot cross.

use std::fmt::Write as _;

use super::elab::{Cov, Link, Part, SigRef};
use super::{Lw, Repr, port_ident, sv_ident};
use crate::vhdl::ast::{Dir, Mode};
use crate::vhdl::sema::hir::*;

/// How a value of a VHDL type crosses the boundary.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Bnd {
    /// std_ulogic (`true`) or bit/boolean (`false`).
    Bit(bool),
    /// A one-dimensional array of them: n elements, the left one the most
    /// significant bit.
    Vec(bool, i64),
    Int,
    Real,
    /// A one-dimensional array of integers or reals: an SV unpacked array
    /// with the VHDL bounds, `[left:right]`. Also one dimension of a packed
    /// composite (a record, or an array of records or vectors): `.d[0]` is
    /// the left index.
    Arr(Box<Bnd>, i64, i64),
    /// A record, fields in declaration order. The first field is the most
    /// significant when the record is packed onto the boundary.
    Rec(Vec<Bnd>),
}

impl Bnd {
    /// A value that crosses as one `logic [width-1:0]`, not as an unpacked
    /// array of integers or reals.
    fn is_packed(&self) -> bool {
        match self {
            Bnd::Rec(_) => true,
            Bnd::Arr(e, _, _) => !matches!(e.as_ref(), Bnd::Int | Bnd::Real),
            _ => false,
        }
    }

    /// `std_logic` bits of a packed value. A real has none. `bnd()` only
    /// makes values whose width fits (`checked_width`).
    fn width(&self) -> i64 {
        self.checked_width().unwrap_or(i64::MAX)
    }

    fn checked_width(&self) -> Option<i64> {
        match self {
            Bnd::Bit(_) => Some(1),
            Bnd::Vec(_, n) => Some(*n),
            Bnd::Int => Some(32),
            Bnd::Real => Some(0),
            Bnd::Rec(fs) => fs
                .iter()
                .try_fold(0i64, |a, f| a.checked_add(f.checked_width()?)),
            Bnd::Arr(e, l, r) => e.checked_width()?.checked_mul(arr_len(*l, *r)?),
        }
    }

    /// The scalars converted when the value crosses: what a conversion
    /// costs.
    fn cells(&self) -> i64 {
        match self {
            Bnd::Vec(_, n) => *n,
            Bnd::Rec(fs) => fs.iter().fold(0i64, |a, f| a.saturating_add(f.cells())),
            Bnd::Arr(e, l, r) => e
                .cells()
                .saturating_mul(arr_len(*l, *r).unwrap_or(i64::MAX)),
            _ => 1,
        }
    }

    /// The width of a packed value, when this representation is one.
    fn packed_width(&self) -> Option<i64> {
        if !self.is_packed() {
            return None;
        }
        let w = self.width();
        (w > 0).then_some(w)
    }

    /// A real, or a composite that contains one: it cannot be packed.
    fn has_real(&self) -> bool {
        match self {
            Bnd::Real => true,
            Bnd::Rec(fs) => fs.iter().any(Bnd::has_real),
            Bnd::Arr(e, _, _) => e.has_real(),
            _ => false,
        }
    }

    /// The SV data type on the boundary.
    fn sv(&self) -> String {
        if let Some(w) = self.packed_width() {
            return format!("logic [{}:0]", w - 1);
        }
        match self {
            Bnd::Bit(_) => "logic".into(),
            Bnd::Vec(_, n) => format!("logic [{}:0]", n - 1),
            Bnd::Int => "logic signed [31:0]".into(),
            Bnd::Real => "real".into(),
            Bnd::Arr(e, _, _) => e.sv(),
            Bnd::Rec(_) => "logic".into(),
        }
    }
    /// The unpacked dimension of a declaration.
    fn dims(&self) -> String {
        if self.is_packed() {
            return String::new();
        }
        match self {
            Bnd::Arr(_, l, r) => format!(" [{}:{}]", l, r),
            _ => String::new(),
        }
    }
    /// The inequality of two values on the boundary.
    fn ne(&self, a: &str, b: &str) -> String {
        if self.is_packed() {
            return format!("{a} !== {b}");
        }
        match self {
            Bnd::Real | Bnd::Arr(..) => format!("{a} != {b}"),
            _ => format!("{a} !== {b}"),
        }
    }
}

/// The length of index range `l`..`r` (either direction).
fn arr_len(l: i64, r: i64) -> Option<i64> {
    l.checked_sub(r)?.checked_abs()?.checked_add(1)
}

/// The largest root signal mirrored for SV, in converted scalars: a
/// mirror is converted again on every event of its signal. Not
/// `MAX_PK_BITS`: a wide packed vector is still one signal, and a memory
/// larger than this stays unmirrored (its copy would refresh on every
/// change). 2048 cells is what the VHDL guide describes.
const MAX_MIRROR_CELLS: i64 = 2048;

/// An SV value driving a VHDL signal.
#[derive(Clone, Debug)]
pub(super) struct ForeignIn {
    /// The SV expression sampled.
    pub sv: String,
    pub bnd: Bnd,
    pub ty: TypeId,
    /// An input of an exposed top (its signal): until SV drives it with
    /// something other than all z, the signal keeps its value, the port's
    /// default.
    pub keep: Option<usize>,
}

/// A VHDL signal (or constant) written to SV.
#[derive(Clone, Debug)]
pub(super) struct ForeignOut {
    /// The SV variable written.
    pub sv: String,
    pub bnd: Bnd,
    pub ty: TypeId,
    /// The signal, or a constant's value (SV, written once).
    pub sig: Option<SigRef>,
    pub konst: Option<String>,
    /// The variable is declared by the boundary (a mirror, not a port).
    pub decl: bool,
    /// The net of an `inout` port this variable drives: it holds the value
    /// of the signal's VHDL drivers alone (`vh_so`), not the signal's.
    pub drives: Option<String>,
}

impl<'a> Lw<'a> {
    /// How values of type `t` cross the boundary.
    pub(super) fn bnd(&self, t: TypeId) -> Option<Bnd> {
        let b = self.base(t);
        let ul = Some(b) == self.d.std.std_ulogic;
        if matches!(&self.d.types[b].kind, TypeKind::Enum(_)) && self.d.is_logic_enum(b) {
            return Some(Bnd::Bit(ul));
        }
        if matches!(&self.d.types[b].kind, TypeKind::Integer) {
            return Some(Bnd::Int);
        }
        if matches!(&self.d.types[b].kind, TypeKind::Real) {
            return Some(Bnd::Real);
        }
        if let TypeKind::Record(fields) = &self.d.types[b].kind {
            let tys: Vec<TypeId> = fields.iter().map(|(_, ft)| *ft).collect();
            if tys.is_empty() {
                return None;
            }
            let mut fs = Vec::new();
            for ft in tys {
                let fb = self.bnd(ft)?;
                if fb.has_real() {
                    return None;
                }
                fs.push(fb);
            }
            let rec = Bnd::Rec(fs);
            return rec.checked_width().map(|_| rec);
        }
        let arr = match &self.d.types[b].kind {
            TypeKind::Array { index, elem } => Some((index.len(), *elem)),
            _ => None,
        };
        let Some((nindex, elem)) = arr else {
            return None;
        };
        let e = self.base(elem);
        if nindex == 1 && self.d.is_logic_enum(e) {
            let (l, dir, r) = self.static_bounds(t)?;
            let n = match dir {
                Dir::To => r - l + 1,
                Dir::Downto => l - r + 1,
            };
            return (n > 0).then_some(Bnd::Vec(Some(e) == self.d.std.std_ulogic, n));
        }
        if nindex == 1
            && let Some(x @ (Bnd::Int | Bnd::Real)) = self.bnd(elem)
        {
            let (l, _, r) = self.static_bounds(t)?;
            return Some(Bnd::Arr(Box::new(x), l, r));
        }
        // Every dimension has to be static: an unconstrained array still
        // cannot be a port. Dimensions are wrapped innermost first so the
        // outermost index is the outer `.d`.
        let mut dims = Vec::new();
        for k in 0..nindex {
            let sr = self.static_dim(t, k)?;
            if sr.length() == 0 {
                return None;
            }
            dims.push((sr.left.as_i64()?, sr.right.as_i64()?));
        }
        let mut inner = self.bnd(elem)?;
        if inner.has_real() {
            return None;
        }
        for (l, r) in dims.into_iter().rev() {
            inner = Bnd::Arr(Box::new(inner), l, r);
        }
        inner.checked_width().map(|_| inner)
    }

    /// The port list of a root (an entity instantiated from SV), and its
    /// boundary: the ports' SV values drive their signals, their signals'
    /// values are written to the SV ports.
    pub(super) fn boundary_ports(&mut self, top: usize) -> String {
        let ports = self.d.archs[top].ports.clone();
        let mut decls = Vec::new();
        for p in ports {
            let info = self.d.objects[p].clone();
            let ObjKind::Port(mode) = info.kind else {
                continue;
            };
            if self.d.port_views.contains_key(&p) {
                self.unconnectable(
                    &info.loc,
                    format!(
                        "port '{}' has a mode view (VHDL-2019), which cannot be connected to SystemVerilog",
                        info.name
                    ),
                );
                continue;
            }
            let Some(bnd) = self.bnd(info.ty) else {
                self.unconnectable(
                    &info.loc,
                    format!(
                        "port '{}' has a type that cannot be connected to SystemVerilog",
                        info.name
                    ),
                );
                continue;
            };
            let name = port_ident(&info.name);
            let sig = SigRef {
                sig: self.sig_map[&(0, p)].sig,
                part: Part::Whole,
            };
            let net = if bnd == Bnd::Real { "var" } else { "wire" };
            match mode {
                Mode::In if matches!(&bnd, Bnd::Arr(e, ..) if matches!(e.as_ref(), Bnd::Int | Bnd::Real)) =>
                {
                    self.unconnectable(
                        &info.loc,
                        format!(
                            "input port '{}' of an array of integers or reals cannot be connected to SystemVerilog yet",
                            info.name
                        ),
                    );
                }
                Mode::In => {
                    decls.push(format!("input {} {} {}", net, bnd.sv(), name));
                    let keep = (self.exposed && bnd != Bnd::Real).then_some(sig.sig);
                    self.foreign_driver(sig, name, bnd, info.ty, p);
                    if let Some(f) = self.fins.last_mut() {
                        f.keep = keep;
                    }
                }
                Mode::Out | Mode::Buffer => {
                    decls.push(format!("output {} {}{}", bnd.sv(), name, bnd.dims()));
                    self.fouts.push(ForeignOut {
                        sv: name,
                        bnd,
                        ty: info.ty,
                        sig: Some(sig),
                        konst: None,
                        decl: false,
                        drives: None,
                    });
                }
                // A resolved std_ulogic scalar or vector: a net both sides
                // drive (IEEE 1800 §23.3.3.2). The net's value is one more
                // driver of the port's signal, and the VHDL drivers'
                // resolved value (the port's driving value, §14.7.3.3)
                // drives the net; a 'Z' there leaves it to SystemVerilog.
                Mode::InOut
                    if (bnd == Bnd::Bit(true)
                        || matches!(bnd, Bnd::Vec(true, _))
                            && matches!(self.repr(info.ty, &info.loc), Repr::Pk(4, _)))
                        && self.resolution(info.ty).is_some()
                        && self.sig_kind(sig.sig).is_none() =>
                {
                    decls.push(format!("inout wire {} {}", bnd.sv(), name));
                    let io = format!("vh_io_{}", name);
                    self.fouts.push(ForeignOut {
                        sv: io,
                        bnd: bnd.clone(),
                        ty: info.ty,
                        sig: Some(sig.clone()),
                        konst: None,
                        decl: true,
                        drives: Some(name.clone()),
                    });
                    self.inouts
                        .insert(sig.sig, super::elab::PSEUDO + self.links.len());
                    self.foreign_driver(sig, name, bnd, info.ty, p);
                }
                Mode::InOut | Mode::Linkage => {
                    self.unconnectable(
                        &info.loc,
                        format!(
                            "{} port '{}' cannot be connected to SystemVerilog yet{}",
                            if mode == Mode::InOut { "inout" } else { "linkage" },
                            info.name,
                            if mode == Mode::InOut {
                                " (only a resolved std_logic scalar or vector can)"
                            } else {
                                ""
                            }
                        ),
                    );
                }
            }
        }
        self.mirrors(top);
        decls.join(", ")
    }

    /// A port that cannot cross: an error, or for an exposed top a warning
    /// (the port is then not visible to VPI).
    fn unconnectable(&mut self, loc: &Loc, msg: String) {
        if self.exposed {
            self.warn(loc, format!("{msg}; it is not visible to VPI"));
        } else {
            self.err(loc, msg);
        }
    }

    /// The root's signals and constants as SV variables of the same names,
    /// for hierarchical references from SV (`dut.sig`). One wider than
    /// `MAX_MIRROR_CELLS` (a memory) is left out.
    fn mirrors(&mut self, top: usize) {
        let arch = &self.d.archs[top];
        let objs: Vec<ObjId> = arch
            .signals
            .iter()
            .chain(&arch.constants)
            .copied()
            .collect();
        for o in objs {
            let info = self.d.objects[o].clone();
            let Some(bnd) = self.bnd(info.ty) else {
                continue;
            };
            if bnd.cells() > MAX_MIRROR_CELLS {
                continue;
            }
            let sv = port_ident(&info.name);
            if self.fouts.iter().any(|f| f.sv == sv) {
                continue;
            }
            let (sig, konst) = match self.sig_map.get(&(0, o)) {
                Some(r) => (Some(r.clone()), None),
                None if matches!(info.kind, ObjKind::Constant) => {
                    self.inst = 0;
                    (None, Some(self.obj_name(o)))
                }
                None => continue,
            };
            self.fouts.push(ForeignOut {
                sv,
                bnd,
                ty: info.ty,
                sig,
                konst,
                decl: true,
                drives: None,
            });
        }
    }

    /// A driver of signal `sig` with the value of SV expression `sv`.
    fn foreign_driver(&mut self, sig: SigRef, sv: String, bnd: Bnd, ty: TypeId, o: ObjId) {
        let k = self.fins.len();
        self.fins.push(ForeignIn {
            sv,
            bnd,
            ty,
            keep: None,
        });
        let drv = super::elab::PSEUDO + self.links.len();
        let cov = match &sig.part {
            Part::Path(path) => self.path_cov(self.sigs[sig.sig].ty, &super::elab::dsels(path)),
            Part::Whole => Cov::All,
        };
        let slots = sig.part != Part::Whole;
        self.add_driver(sig.sig, drv, cov, slots);
        let loc = self.d.objects[o].loc.clone();
        self.links.push(Link {
            inn: false,
            target: sig,
            value: HExpr {
                kind: HExprKind::Obj(o),
                ty,
                loc,
            },
            ctx: 0,
            sources: Vec::new(),
            drv,
            foreign: Some(k),
        });
    }

    /// The driver of signal `s` that carries the net of the `inout` port
    /// the signal belongs to, when it is one connected to SystemVerilog.
    pub(super) fn inout_driver(&self, s: usize) -> Option<usize> {
        self.inouts.get(&s).copied()
    }

    /// Whether the signal of an `inout` port has VHDL drivers.
    fn inout_inner(&self, s: usize) -> bool {
        let Some(fd) = self.inout_driver(s) else {
            return false;
        };
        self.drivers.keys().any(|(x, p)| *x == s && *p != fd)
    }

    /// Whether the design has a language boundary (the kernel then waits
    /// for SV instead of ending the simulation when VHDL is quiet).
    pub(super) fn has_boundary(&self) -> bool {
        self.boundary.is_some() || !self.fins.is_empty() || !self.fouts.is_empty()
    }

    /// The value of foreign driver `k` as a VHDL value (SV).
    pub(super) fn foreign_value(&mut self, k: usize) -> String {
        match self.fins[k].keep {
            Some(s) => format!("(vh_fd{k} ? vh_fci{k}(vh_fl{k}) : vh_s{s})"),
            None => format!("vh_fci{}(vh_fl{})", k, k),
        }
    }

    /// The boundary's declarations: the sampled SV values, the change
    /// counter and the conversions.
    pub(super) fn boundary_sv(&mut self) -> String {
        let mut s = String::new();
        if !self.has_boundary() {
            return s;
        }
        s.push_str("  int vh_extn, vh_exts;\n");
        s.push_str(
            "  // std_ulogic codes (U X 0 1 Z W L H -) and SV bits.\n  function automatic byte unsigned vh_l2u(logic b);\n    case (b)\n      1'b0: return 2;\n      1'b1: return 3;\n      1'bz: return 4;\n      default: return 1;\n    endcase\n  endfunction\n  // The forcing or the weak part of a std_ulogic value for a net with drive strengths: 'Z' where the other part drives.\n  function automatic byte unsigned vh_iop(byte unsigned c, bit wk);\n    case (c)\n      5: return wk ? 1 : 4;\n      6: return wk ? 2 : 4;\n      7: return wk ? 3 : 4;\n      default: return wk ? 4 : c;\n    endcase\n  endfunction\n  function automatic logic vh_u2l(byte unsigned c);\n    case (c)\n      2, 6: return 1'b0;\n      3, 7: return 1'b1;\n      4: return 1'bz;\n      default: return 1'bx;\n    endcase\n  endfunction\n",
        );
        for (k, f) in self.fins.clone().into_iter().enumerate() {
            let loc = self.d.objects[0].loc.clone();
            let r = self.repr(f.ty, &loc);
            let _ = writeln!(
                s,
                "  {} vh_fl{k};\n  bit vh_fx{k}, vh_fd{k};",
                f.bnd.sv(),
                k = k
            );
            let _ = writeln!(s, "  always @({}) vh_extn++;", f.sv);
            let body = self.conv_in(&f.bnd, &r, f.ty);
            let _ = write!(
                s,
                "  function automatic {t} vh_fci{k}({b} vh_v);\n{body}  endfunction\n",
                t = r.sv(),
                k = k,
                b = f.bnd.sv(),
                body = body
            );
        }
        for (k, f) in self.fouts.clone().into_iter().enumerate() {
            let loc = self.d.objects[0].loc.clone();
            let r = self.repr(f.ty, &loc);
            match &f.drives {
                // The forcing values drive the net strongly and the weak
                // ones ('W', 'L', 'H') weakly (IEEE 1800 §28.11), each
                // from a variable that is z where the other one drives.
                Some(net) => {
                    let _ = writeln!(
                        s,
                        "  {b} {v} = 'z;\n  {b} {v}_w = 'z;\n  assign (strong0, strong1) {net} = {v};\n  assign (weak0, weak1) {net} = {v}_w;",
                        b = f.bnd.sv(),
                        v = f.sv,
                        net = net
                    );
                    if let Repr::Pk(4, n) = r {
                        let _ = write!(
                            s,
                            "  function automatic {t} vh_iop{k}({t} a, bit wk);\n    for (int i = 0; i < {n}; i++) a[4 * i +: 4] = vh_iop(a[4 * i +: 4], wk);\n    return a;\n  endfunction\n",
                            t = r.sv(),
                            k = k,
                            n = n
                        );
                    }
                }
                None if f.decl => {
                    let _ = writeln!(s, "  {} {}{};", f.bnd.sv(), f.sv, f.bnd.dims());
                }
                None => {}
            }
            let part = f
                .sig
                .as_ref()
                .map(|r| r.part.clone())
                .unwrap_or(Part::Whole);
            let sty = f.sig.as_ref().map(|r| self.sigs[r.sig].ty).unwrap_or(f.ty);
            let body = self.conv_out(&f.bnd, &part, sty);
            let ret = if matches!(f.bnd, Bnd::Arr(..)) && !f.bnd.is_packed() {
                let _ = writeln!(s, "  typedef {} vh_fat{}{};", f.bnd.sv(), k, f.bnd.dims());
                format!("vh_fat{}", k)
            } else {
                f.bnd.sv()
            };
            let _ = write!(
                s,
                "  function automatic {b} vh_fco{k}({t} vh_a);\n{body}  endfunction\n",
                t = r.sv(),
                k = k,
                b = ret,
                body = body
            );
        }
        s
    }

    /// The body of the conversion of SV value `v` to a VHDL value.
    fn conv_in(&mut self, bnd: &Bnd, r: &Repr, ty: TypeId) -> String {
        if bnd.is_packed() {
            let hi = bnd.width() - 1;
            let mut decls = String::new();
            let mut body = String::new();
            let v = self.unpack_in("vh_v", bnd, ty, 0, &mut decls, &mut body);
            return format!("    int vh_bit;\n{decls}    vh_bit = {hi};\n{body}    return {v};\n");
        }
        let bit = |ul: bool, x: &str| {
            if ul {
                format!("vh_l2u({})", x)
            } else {
                format!("({} === 1'b1)", x)
            }
        };
        match bnd {
            Bnd::Bit(ul) => format!("    return {};\n", bit(*ul, "vh_v")),
            Bnd::Vec(ul, n) => {
                if let Repr::Pk(w, _) = r {
                    let fast = if *ul && *w == 4 && *n >= 8 {
                        format!("    if (!$isunknown(vh_v)) return {}(vh_v);\n", self.spr_fn(*n))
                    } else {
                        String::new()
                    };
                    return format!(
                        "    bit [{hi}:0] vh_t;\n{fast}    for (int vh_i = 0; vh_i < {n}; vh_i++) vh_t[{w} * ({m} - vh_i) +: {w}] = {b};\n    return vh_t;\n",
                        hi = *w as i64 * n - 1,
                        n = n,
                        w = w,
                        m = n - 1,
                        b = bit(*ul, &format!("vh_v[{} - vh_i]", n - 1))
                    );
                }
                let Repr::Arr(name, er) = r else {
                    return "    return 0;\n".into();
                };
                let (l, dir, rr) = self.static_bounds(ty).unwrap_or((n - 1, Dir::Downto, 0));
                format!(
                    "    {et} t[];\n    t = new[{n}];\n    for (int i = 0; i < {n}; i++) t[i] = {b};\n    return {name}_mk({l}, {rr}, {dn}, t);\n",
                    et = er.sv(),
                    n = n,
                    b = bit(*ul, &format!("vh_v[{} - i]", n - 1)),
                    name = name,
                    l = l,
                    rr = rr,
                    dn = (dir == Dir::Downto) as u8
                )
            }
            Bnd::Int => format!("    return $isunknown(vh_v) ? 0 : {}'(vh_v);\n", r.sv()),
            Bnd::Real => "    return vh_v;\n".into(),
            Bnd::Arr(..) | Bnd::Rec(_) => "    return 0;\n".into(),
        }
    }

    /// The body of the conversion of VHDL value `a` (of a signal of type
    /// `sty`; `part` selects the part written) to an SV value.
    fn conv_out(&mut self, bnd: &Bnd, part: &Part, sty: TypeId) -> String {
        let bit = |ul: bool, x: &str| {
            if ul {
                format!("vh_u2l({})", x)
            } else {
                format!("logic'({} != 0)", x)
            }
        };
        let loc = self.d.objects[0].loc.clone();
        let (x, slice, at) = match part {
            Part::Whole => ("vh_a".to_string(), None, sty),
            Part::Path(path) => {
                let (sel, slice, at) = self.path_sv(sty, path, &loc);
                (format!("vh_a{}", sel), slice, at)
            }
        };
        let off = slice.map_or(0, |(o, _)| o);
        if bnd.is_packed() {
            let mut walk = self
                .bnd(at)
                .filter(Bnd::is_packed)
                .unwrap_or_else(|| bnd.clone());
            // A slice: its elements only, from its offset in the array.
            if let (Some((_, len)), Bnd::Arr(e, ..)) = (slice, &walk) {
                walk = Bnd::Arr(e.clone(), 0, len - 1);
            }
            let hi = walk.width() - 1;
            let mut body = String::new();
            self.pack_out("vh_o", &x, &walk, at, 0, off, &mut body);
            return format!(
                "    logic [{hi}:0] vh_o;\n    int vh_bit;\n    vh_bit = {hi};\n{body}    return vh_o;\n"
            );
        }
        let pk = match self.repr(at, &loc) {
            Repr::Pk(w, n) => Some((w, n)),
            _ => None,
        };
        match bnd {
            Bnd::Bit(ul) => format!("    return {};\n", bit(*ul, &x)),
            Bnd::Vec(ul, n) => {
                if *ul && *n >= 8 && pk == Some((4, *n)) && off == 0 {
                    return format!("    return {}({x});\n", self.to_logic_fn(*n));
                }
                let e = match pk {
                    Some((w, pn)) => Lw::pk_sel(&x, w, pn, &format!("{} + vh_i", off)),
                    None => format!("{}.d[{} + vh_i]", x, off),
                };
                format!(
                    "    {t} vh_v;\n    for (int vh_i = 0; vh_i < {n}; vh_i++) vh_v[{m} - vh_i] = {b};\n    return vh_v;\n",
                    t = bnd.sv(),
                    n = n,
                    m = n - 1,
                    b = bit(*ul, &e)
                )
            }
            Bnd::Int | Bnd::Real => format!("    return {};\n", x),
            Bnd::Rec(_) => "    return 0;\n".into(),
            Bnd::Arr(_, l, r) => {
                let n = (l - r).abs() + 1;
                let step = if r >= l { "+" } else { "-" };
                format!(
                    "    {t} v{d};\n    for (int i = 0; i < {n}; i++) v[{l} {step} i] = {x}.d[{off} + i];\n    return v;\n",
                    t = bnd.sv(),
                    d = bnd.dims(),
                    n = n,
                    l = l,
                    step = step,
                    x = x,
                    off = off
                )
            }
        }
    }

    /// What an element of dimension `dim` of array type `ty` is: the next
    /// dimension of `ty`, or (after the last) the element subtype, itself
    /// maybe an array (an array of arrays).
    fn next_dim(&self, ty: TypeId, dim: usize) -> (TypeId, usize) {
        if dim + 1 < self.ndims(ty) {
            (ty, dim + 1)
        } else {
            (self.d.element_subtype(ty).unwrap_or(ty), 0)
        }
    }

    fn fresh(&mut self) -> String {
        self.tmp += 1;
        format!("vh_u{}", self.tmp)
    }

    /// Write VHDL value `src` (type `ty`; dimension `dim` of it when an
    /// array) into packed logic `dst`. `vh_bit` is the next bit, and it
    /// moves toward 0. `.d[0]` and the first record field are written first,
    /// so they land in the most significant bits. `first` is the offset of
    /// the first element written (a slice).
    #[allow(clippy::too_many_arguments)]
    fn pack_out(
        &mut self,
        dst: &str,
        src: &str,
        bnd: &Bnd,
        ty: TypeId,
        dim: usize,
        first: i64,
        body: &mut String,
    ) {
        match bnd {
            Bnd::Bit(ul) => {
                let b = if *ul {
                    format!("vh_u2l({src})")
                } else {
                    format!("logic'({src} != 0)")
                };
                let _ = writeln!(body, "    {dst}[vh_bit] = {b}; vh_bit = vh_bit - 1;");
            }
            Bnd::Vec(ul, n) => {
                let loc = self.d.objects[0].loc.clone();
                let pk = match self.repr(ty, &loc) {
                    Repr::Pk(w, pn) => Some((w, pn)),
                    _ => None,
                };
                if *ul && *n >= 8 && pk == Some((4, *n)) && first == 0 {
                    let convert = self.to_logic_fn(*n);
                    let _ = writeln!(body, "    {dst}[vh_bit -: {n}] = {convert}({src}); vh_bit = vh_bit - {n};");
                    return;
                }
                self.tmp += 1;
                let iv = format!("vh_p{}", self.tmp);
                let _ = writeln!(body, "    for (int {iv} = 0; {iv} < {n}; {iv}++) begin");
                let elem = match pk {
                    Some((w, pn)) => Lw::pk_sel(src, w, pn, &iv),
                    None => format!("{src}.d[{iv}]"),
                };
                let b = if *ul {
                    format!("vh_u2l({elem})")
                } else {
                    format!("logic'({elem} != 0)")
                };
                let _ = writeln!(body, "      {dst}[vh_bit] = {b}; vh_bit = vh_bit - 1; end");
            }
            Bnd::Int => {
                self.tmp += 1;
                let iv = format!("vh_p{}", self.tmp);
                let _ = writeln!(body, "    for (int {iv} = 31; {iv} >= 0; {iv}--) begin");
                let _ = writeln!(
                    body,
                    "      {dst}[vh_bit] = logic'(($unsigned({src}) >> {iv}) & 1); vh_bit = vh_bit - 1; end"
                );
            }
            Bnd::Real => {}
            Bnd::Rec(fields) => {
                let rec = if let TypeKind::Record(rec) = &self.d.types[self.base(ty)].kind {
                    rec.iter().map(|(_, ft)| *ft).collect::<Vec<_>>()
                } else {
                    return;
                };
                for (i, (fb, ft)) in fields.iter().zip(rec).enumerate() {
                    self.pack_out(dst, &format!("{src}.f{i}"), fb, ft, 0, 0, body);
                }
            }
            Bnd::Arr(elem, l, r) => {
                let n = (l - r).abs() + 1;
                self.tmp += 1;
                let iv = format!("vh_p{}", self.tmp);
                // A record array stored as one vector: each field is a
                // part-select of it, element 0 at the high end.
                if let (Bnd::Rec(fields), Some((ew, pn))) = (elem.as_ref(), self.record_array_pack(ty))
                    && let Some(et) = self.d.element_subtype(ty)
                {
                    let _ = writeln!(body, "    for (int {iv} = 0; {iv} < {n}; {iv}++) begin");
                    let base = format!("{ew} * ({} - ({first} + {iv}))", pn - 1);
                    let loc = self.d.objects[0].loc.clone();
                    for (i, (fb, ft)) in fields.iter().zip(self.field_storage(et)).enumerate() {
                        let Some((lo, w)) = self.record_field_lo(et, i) else { continue };
                        match (fb, self.repr(ft, &loc)) {
                            (Bnd::Vec(true, vn), Repr::Pk(4, fln)) if *vn == fln && *vn >= 8 => {
                                let convert = self.to_logic_fn(*vn);
                                let _ = writeln!(body, "    {dst}[vh_bit -: {vn}] = {convert}({src}[{base} + {lo} +: {w}]); vh_bit = vh_bit - {vn};");
                            }
                            (Bnd::Vec(ul, vn), Repr::Pk(fw, fln)) if *vn == fln => {
                                self.tmp += 1;
                                let jv = format!("vh_p{}", self.tmp);
                                let e = format!("{src}[{base} + {lo} + {fw} * ({} - {jv}) +: {fw}]", fln - 1);
                                let b = if *ul { format!("vh_u2l({e})") } else { format!("logic'({e} != 0)") };
                                let _ = writeln!(body, "    for (int {jv} = 0; {jv} < {vn}; {jv}++) begin {dst}[vh_bit] = {b}; vh_bit = vh_bit - 1; end");
                            }
                            _ => self.pack_out(dst, &format!("{src}[{base} + {lo} +: {w}]"), fb, ft, 0, 0, body),
                        }
                    }
                    let _ = writeln!(body, "    end");
                    return;
                }
                let _ = writeln!(body, "    for (int {iv} = 0; {iv} < {n}; {iv}++) begin");
                let inner = format!("{src}.d[{first} + {iv}]");
                let (sub, sub_dim) = self.next_dim(ty, dim);
                self.pack_out(dst, &inner, elem, sub, sub_dim, 0, body);
                let _ = writeln!(body, "    end");
            }
        }
    }

    /// Read a packed logic vector `vec` into a VHDL value of type `ty`.
    /// `vh_bit` is the next bit, moving toward 0. Declarations go in
    /// `decls` (function scope); the filling statements go in `body`.
    fn unpack_in(
        &mut self,
        vec: &str,
        bnd: &Bnd,
        ty: TypeId,
        dim: usize,
        decls: &mut String,
        body: &mut String,
    ) -> String {
        let loc = self.d.objects[0].loc.clone();
        match bnd {
            Bnd::Bit(ul) => {
                let r = self.repr(ty, &loc);
                let t = self.fresh();
                let _ = writeln!(decls, "    {} {t};", r.sv());
                if *ul {
                    let _ = writeln!(body, "    {t} = vh_l2u({vec}[vh_bit]);");
                } else {
                    let _ = writeln!(body, "    {t} = ({vec}[vh_bit] === 1'b1);");
                }
                let _ = writeln!(body, "    vh_bit = vh_bit - 1;");
                t
            }
            Bnd::Vec(ul, n) => {
                let r = self.repr(ty, &loc);
                let t = self.fresh();
                self.tmp += 1;
                let iv = format!("vh_p{}", self.tmp);
                let code = if *ul {
                    format!("vh_l2u({vec}[vh_bit])")
                } else {
                    format!("({vec}[vh_bit] === 1'b1)")
                };
                if let Repr::Pk(w, pn) = r {
                    // Stored through the helper: a part-select store into
                    // a local is not accepted in a function body.
                    let hi = w as i64 * pn - 1;
                    let setf = self.pk_set_fn(w, pn);
                    let _ = writeln!(decls, "    bit [{hi}:0] {t};");
                    let _ = writeln!(body, "    for (int {iv} = 0; {iv} < {n}; {iv}++) begin");
                    let _ = writeln!(
                        body,
                        "      {t} = {setf}({t}, {iv}, {code}); vh_bit = vh_bit - 1; end"
                    );
                    return t;
                }
                let Repr::Arr(name, er) = r else {
                    return "0".into();
                };
                let (l, dir, rr) = self.static_bounds(ty).unwrap_or((n - 1, Dir::Downto, 0));
                let _ = writeln!(decls, "    {} {t}[];", er.sv());
                let _ = writeln!(body, "    {t} = new[{n}];");
                let _ = writeln!(body, "    for (int {iv} = 0; {iv} < {n}; {iv}++) begin");
                let _ = writeln!(body, "      {t}[{iv}] = {code}; vh_bit = vh_bit - 1; end");
                format!(
                    "{name}_mk({l}, {rr}, {dn}, {t})",
                    dn = (dir == Dir::Downto) as u8
                )
            }
            Bnd::Int => {
                let bits = self.fresh();
                let t = self.fresh();
                self.tmp += 1;
                let iv = format!("vh_p{}", self.tmp);
                let _ = writeln!(decls, "    logic [31:0] {bits};");
                let _ = writeln!(decls, "    int {t};");
                let _ = writeln!(body, "    for (int {iv} = 31; {iv} >= 0; {iv}--) begin");
                let _ = writeln!(
                    body,
                    "      {bits}[{iv}] = {vec}[vh_bit]; vh_bit = vh_bit - 1; end"
                );
                let _ = writeln!(body, "    {t} = $isunknown({bits}) ? 0 : int'({bits});");
                t
            }
            Bnd::Real => "0".into(),
            Bnd::Rec(fields) => {
                let rec = if let TypeKind::Record(rec) = &self.d.types[self.base(ty)].kind {
                    rec.iter().map(|(_, ft)| *ft).collect::<Vec<_>>()
                } else {
                    return "0".into();
                };
                let r = self.repr(ty, &loc);
                let t = self.fresh();
                let _ = writeln!(decls, "    {} {t};", r.sv());
                for (i, (fb, ft)) in fields.iter().zip(rec).enumerate() {
                    let sub = self.unpack_in(vec, fb, ft, 0, decls, body);
                    let _ = writeln!(body, "    {t}.f{i} = {sub};");
                }
                t
            }
            Bnd::Arr(elem, l, r) => {
                let (levels, er) = self.arr_levels(ty, &loc);
                let Some(aname) = levels.get(dim).cloned() else {
                    return "0".into();
                };
                let n = (l - r).abs() + 1;
                let (sub, sub_dim) = self.next_dim(ty, dim);
                let et_sv = if sub == ty {
                    levels.get(dim + 1).cloned().unwrap_or_else(|| er.sv())
                } else {
                    er.sv()
                };
                let (bl, br, dn) = if let Some(sr) = self.static_dim(ty, dim) {
                    (
                        sr.left.as_i64().unwrap_or(*l),
                        sr.right.as_i64().unwrap_or(*r),
                        (sr.dir == Dir::Downto) as u8,
                    )
                } else {
                    (*l, *r, (*r < *l) as u8)
                };
                let arr = self.fresh();
                self.tmp += 1;
                let iv = format!("vh_p{}", self.tmp);
                let _ = writeln!(decls, "    {et_sv} {arr}[];");
                let _ = writeln!(body, "    {arr} = new[{n}];");
                let _ = writeln!(body, "    for (int {iv} = 0; {iv} < {n}; {iv}++) begin");
                let sub = self.unpack_in(vec, elem, sub, sub_dim, decls, body);
                let _ = writeln!(body, "      {arr}[{iv}] = {sub}; end");
                format!("{aname}_mk({bl}, {br}, {dn}, {arr})")
            }
        }
    }

    /// An SV module instantiated as a VHDL component in instance `inst`:
    /// its ports connected to SV variables the kernel writes (mode `in`)
    /// and to wires driving the actual signals (`out`).
    pub(super) fn sv_instance(&mut self, inst: usize, fi: &ForeignInst) {
        let m = self
            .d
            .sv_modules
            .get(&fi.module.to_ascii_lowercase())
            .cloned()
            .unwrap_or_default();
        let mut params = Vec::new();
        for (g, e) in &fi.generics {
            let Some(e) = e else { continue };
            let info = self.d.objects[*g].clone();
            let pname = m
                .params
                .iter()
                .find(|p| p.eq_ignore_ascii_case(&info.name))
                .cloned()
                .unwrap_or_else(|| sv_ident(&info.name));
            match self.d.eval(e).and_then(|v| self.sv_literal(info.ty, &v)) {
                Some(lit) => params.push(format!(".{}({})", pname, lit)),
                None => self.err(
                    &e.loc,
                    "the value of a generic of a SystemVerilog module must be a static integer, real, string or logic value",
                ),
            }
        }
        let mut conns = Vec::new();
        for (p, a) in &fi.ports {
            let info = self.d.objects[*p].clone();
            let ObjKind::Port(mode) = info.kind else {
                continue;
            };
            let pname = m
                .ports
                .iter()
                .find(|x| x.eq_ignore_ascii_case(&info.name))
                .cloned()
                .unwrap_or_else(|| sv_ident(&info.name));
            let Some(a) = a else {
                conns.push(format!(".{}()", pname));
                continue;
            };
            // The actual's subtype: the component's ports see the
            // component's default generics, not the generic map.
            let ty = if self.bnd(a.ty).is_some() {
                a.ty
            } else {
                info.ty
            };
            let Some(bnd) = self.bnd(ty) else {
                self.err(
                    &a.loc,
                    format!(
                        "port '{}' of SystemVerilog module '{}' has a type that cannot cross the language boundary",
                        info.name, m.name
                    ),
                );
                continue;
            };
            if bnd.is_packed()
                && m.unpacked
                    .iter()
                    .any(|x| x.eq_ignore_ascii_case(&info.name))
            {
                self.err(
                    &a.loc,
                    format!(
                        "port '{}' of SystemVerilog module '{}' is unpacked; a VHDL record or array crosses as one packed vector",
                        info.name, m.name
                    ),
                );
                continue;
            }
            let k = self.sv_nets;
            self.sv_nets += 1;
            let r = self.actual_ref(inst, a);
            match (mode, r) {
                (Mode::In, Some(r)) => {
                    let sv = format!("vh_x{}", k);
                    let sty = self.sigs[r.sig].ty;
                    conns.push(format!(".{}({})", pname, sv));
                    self.fouts.push(ForeignOut {
                        sv,
                        bnd,
                        ty: sty,
                        sig: Some(r),
                        konst: None,
                        decl: true,
                        drives: None,
                    });
                }
                (Mode::In, None) => match self.d.eval(a).and_then(|v| self.sv_literal(ty, &v)) {
                    Some(lit) => conns.push(format!(".{}({})", pname, lit)),
                    None => self.err(
                        &a.loc,
                        "the actual of an input of a SystemVerilog module must be a signal or a static value",
                    ),
                },
                (Mode::Out | Mode::Buffer, Some(r)) => {
                    let w = format!("vh_w{}", k);
                    let net = if bnd == Bnd::Real { "var" } else { "wire" };
                    let _ = writeln!(self.sv_wires, "  {net} {} {};", bnd.sv(), w);
                    conns.push(format!(".{}({})", pname, w));
                    self.foreign_driver(r, w, bnd, ty, *p);
                }
                (Mode::Out | Mode::Buffer, None) => self.err(
                    &a.loc,
                    "the actual of an output of a SystemVerilog module must be a signal",
                ),
                _ => self.err(
                    &a.loc,
                    "an inout port of a SystemVerilog module cannot be connected yet",
                ),
            }
        }
        let label = self.inst_path(inst, &fi.label);
        let ps = if params.is_empty() {
            String::new()
        } else {
            format!(" #({})", params.join(", "))
        };
        let _ = writeln!(
            self.sv_items,
            "  {}{} {} ({});",
            m.name,
            ps,
            label,
            conns.join(", ")
        );
    }

    /// The SV instance name of `label` in VHDL instance `inst`: the labels
    /// of the instances below the top, joined.
    fn inst_path(&self, mut inst: usize, label: &str) -> String {
        let mut parts = vec![sv_ident(&label.to_ascii_lowercase())];
        while let Some(c) = self.insts[inst].container {
            parts.push(sv_ident(&self.insts[inst].label));
            inst = c;
        }
        parts.reverse();
        parts.join("_")
    }

    /// An SV literal of VHDL value `v` of type `t`.
    fn sv_literal(&self, t: TypeId, v: &Value) -> Option<String> {
        let b = self.base(t);
        let bit = |e: TypeId, v: &Value| -> Option<char> {
            let n = v.as_i64()?;
            if Some(self.base(e)) == self.d.std.std_ulogic {
                Some(match n {
                    2 | 6 => '0',
                    3 | 7 => '1',
                    4 => 'z',
                    _ => 'x',
                })
            } else {
                Some(if n != 0 { '1' } else { '0' })
            }
        };
        match (&self.d.types[b].kind, v) {
            (TypeKind::Integer | TypeKind::UniversalInteger, Value::Int(i)) => Some(i.to_string()),
            (TypeKind::Real | TypeKind::UniversalReal, Value::Real(r)) => Some(format!("{:?}", r)),
            (TypeKind::Enum(_), _) if self.d.is_logic_enum(b) => Some(format!("1'b{}", bit(b, v)?)),
            (TypeKind::Array { elem, .. }, Value::Array(a)) => {
                let e = self.base(*elem);
                if e == self.d.std.character {
                    let s: String = a
                        .elems
                        .iter()
                        .map(|c| c.as_i64().map(|c| c as u8 as char))
                        .collect::<Option<_>>()?;
                    return Some(super::sv_string(&s));
                }
                if !self.d.is_logic_enum(e) || a.elems.is_empty() {
                    return None;
                }
                let bits: String = a.elems.iter().map(|x| bit(e, x)).collect::<Option<_>>()?;
                Some(format!("{}'b{}", bits.len(), bits))
            }
            _ => None,
        }
    }

    /// Kernel, after elaboration: sample the SV values.
    pub(super) fn boundary_sample_init(&self) -> String {
        let mut s = String::new();
        for (k, f) in self.fins.iter().enumerate() {
            let _ = writeln!(s, "    vh_fl{} = {};", k, f.sv);
            if f.keep.is_some() {
                let _ = writeln!(s, "    vh_fd{k} = vh_fl{k} !== 'z;");
            }
        }
        s
    }

    /// Kernel, at the start of a cycle: the SV values that changed.
    pub(super) fn boundary_sample(&self, ind: &str) -> String {
        let mut s = String::new();
        if !self.has_boundary() {
            return s;
        }
        let _ = writeln!(s, "{}vh_exts = vh_extn;", ind);
        for (k, f) in self.fins.iter().enumerate() {
            let _ = writeln!(
                s,
                "{ind}vh_fx{k} = {ne}; if (vh_fx{k}) vh_fl{k} = {sv};",
                ind = ind,
                k = k,
                ne = f.bnd.ne(&f.sv, &format!("vh_fl{}", k)),
                sv = f.sv
            );
            if f.keep.is_some() {
                let _ = writeln!(s, "{ind}if (vh_fx{k} && vh_fl{k} !== 'z) vh_fd{k} = 1;");
            }
        }
        s
    }

    /// The state the kernel shares with the eager evaluation, and the eager
    /// evaluation itself: a change of an SV value runs the simulation
    /// cycles of the current time at once, from a continuous assignment, as
    /// xezim settles SV combinational logic at the write (a cycle that
    /// resumes a process with waits is left to the kernel).
    pub(super) fn eager_sv(&self, delta_only: bool) -> String {
        let mut s = String::from(
            "  bit vh_busy, vh_started, vh_nbt;\n  int vh_hand = -1;\n  int vh_kick, vh_ksn;\n",
        );
        if self.fins.is_empty() {
            return s;
        }
        let changed: Vec<String> = self
            .fins
            .iter()
            .enumerate()
            .map(|(k, f)| format!("({})", f.bnd.ne(&f.sv, &format!("vh_fl{}", k))))
            .collect();
        // Keep every boundary input visible to the continuous assignment
        // without copying all ports into unused function arguments. Only a
        // kernel without timed sources can reject idle calls at the call site.
        let ch = changed.join(" || ");
        let (param, check, due, call) = if delta_only {
            ("", "", "vh_delta_pending",
                format!("({ch} || vh_delta_pending) ? vh_eager() : 0"))
        } else {
            // Deadlines and projected waveforms can mature even when all
            // external inputs are unchanged. Publish vh_now before vh_next.
            ("bit changed", "    if (!changed && vh_next() != $time) return 0;\n",
                "vh_next() == $time", format!("vh_eager({ch})"))
        };
        // The first iteration is known to be necessary. Recheck inputs
        // after each update for feedback across the language boundary.
        let _ = write!(
            s,
            "  function automatic int vh_eager({param});
    int r;
    if (!vh_started || vh_busy || vh_hand >= 0 || vh_clkd || vh_stop) return 0;
    vh_now = $time;
{check}    vh_busy = 1;
    while (1) begin
      vh_update();
      r = vh_resume(0);
      if (r >= 0) begin vh_hand = r; break; end
      if (vh_stop || vh_clkd) break;
      if (!({due} || {ch})) break;
    end
    vh_busy = 0;
    vh_kick++;
    return 0;
  endfunction
  int vh_eagr;
  assign vh_eagr = {call};
"
        );
        s
    }

    /// Kernel: write the VHDL values to SV (`init`: all, else those with
    /// an event).
    pub(super) fn boundary_write(&self, init: bool, ind: &str) -> String {
        let mut s = String::new();
        for (k, f) in self.fouts.iter().enumerate() {
            // An `inout` port's net: the VHDL drivers' value, when the
            // signal has any (`updates_sv` declares `vh_so` then).
            if f.drives.is_some() {
                if let Some(r) = &f.sig
                    && self.inout_inner(r.sig)
                {
                    let part = match f.bnd {
                        Bnd::Bit(_) => "vh_iop".to_string(),
                        _ => format!("vh_iop{}", k),
                    };
                    let _ = writeln!(
                        s,
                        "{ind}{v} = vh_fco{k}({part}(vh_so{sig}, 0));\n{ind}{v}_w = vh_fco{k}({part}(vh_so{sig}, 1));",
                        ind = ind,
                        v = f.sv,
                        k = k,
                        part = part,
                        sig = r.sig
                    );
                }
                continue;
            }
            let (v, sig) = match (&f.sig, &f.konst) {
                (Some(r), _) => (format!("vh_s{}", r.sig), r.sig),
                (None, Some(c)) if init => (c.clone(), 0),
                _ => continue,
            };
            if init {
                let _ = writeln!(s, "{}{} = vh_fco{}({});", ind, f.sv, k, v);
            } else {
                let _ = writeln!(
                    s,
                    "{}if (vh_s{}_ev) {} = vh_fco{}({});",
                    ind, sig, f.sv, k, v
                );
            }
        }
        s
    }
}
