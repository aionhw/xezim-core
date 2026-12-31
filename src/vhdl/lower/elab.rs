//! Elaboration of the design hierarchy (IEEE 1076-2008 §14) into one
//! flattened module, and the generated VHDL simulation kernel.
//!
//! Instances are flattened depth-first in statement order. A port
//! associated with a signal (or a static part of one) is that signal: the
//! formal and the actual share the effective value and the drivers
//! (§14.7.3.4 for ports without conversions), so no delta is added. An
//! unassociated or `open` port is a signal of its own.
//!
//! Each process has one driver per signal it assigns (§14.7.2). A driver
//! of a whole signal keeps a queue of whole values, or one pending value
//! when every assignment has implicit zero delay; a driver assigned
//! through elements or slices keeps per-element transactions, and covers the
//! elements its assignments can reach (the longest static prefix). A signal
//! with one whole driver and no resolution function takes the driver's
//! value; otherwise its value is computed element by element from the
//! drivers covering each element, through the resolution function where
//! there is one (§14.7.3.2).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use super::leaves::{DSel, Sel};
use super::{Lw, Repr, sv_ident, sv_string};
use crate::vhdl::ast::{Dir, Mode, ObjClass, SignalKind};
use crate::vhdl::sema::hir::*;

/// Coalesce adjacent statements with the same activity guard, without
/// reordering process execution or splitting a guard between cycle blocks.
#[derive(Default)]
struct DeltaRuns {
    runs: Vec<(String, usize)>,
    group: Option<String>,
    guarded: bool,
}

impl DeltaRuns {
    fn push(&mut self, group: Option<String>, text: &str, cost: usize) {
        if let Some(g) = &group
            && self.group == group
            && let Some((body, size)) = self.runs.last_mut()
            && *size + cost <= 256
        {
            if !self.guarded {
                self.guarded = true;
                body.insert_str(0, &format!("    if ({g}) begin\n"));
                *size += 2;
            }
            body.push_str(text);
            *size += cost;
            return;
        }
        self.close();
        self.group = group;
        self.runs.push((text.to_owned(), cost));
    }

    fn close(&mut self) {
        if self.guarded && let Some((body, _)) = self.runs.last_mut()
        {
            self.guarded = false;
            body.push_str("    end\n");
        }
    }

    fn finish(mut self) -> Vec<(String, usize)> {
        self.close();
        self.runs
    }
}

/// A signal of the flattened design.
#[derive(Clone, Debug)]
pub(super) struct Sig {
    pub obj: ObjId,
    pub ty: TypeId,
    /// The instance whose context evaluates the initial value.
    pub inst: usize,
    /// An actual's value as the initial value (`port map (p => '0')`).
    pub init_expr: Option<(HExpr, usize)>,
    /// An implicit signal (index into `Lw::imps`).
    pub implicit: Option<usize>,
}

/// The kinds of implicit signals (§16.2.4, §11.2).
#[derive(Clone, Debug)]
pub(super) enum ImpKind {
    Stable,
    Quiet,
    Delayed,
    Transaction,
    /// GUARD: the guard expression and the instance it is evaluated in.
    Guard(HExpr, usize),
}

/// An implicit signal, updated by the kernel after the explicit signals
/// of each simulation cycle (§14.7.5.3 b, c).
#[derive(Clone, Debug)]
pub(super) struct Imp {
    pub kind: ImpKind,
    pub sig: usize,
    /// The prefix's event (`'stable`, `'delayed`) or activity (`'quiet`,
    /// `'transaction`) in this cycle (SV).
    pub trig: String,
    /// `'delayed`: the prefix's value (SV).
    pub value: String,
    /// The time parameter T (SV).
    pub delay: String,
    /// Implicit signals (signal ids) it reads, updated before it.
    pub deps: Vec<usize>,
}

/// A procedure lowered for one calling process and one binding of its
/// signal parameters to the actual signals (§4.2.2.3): it may wait and
/// drive signals for that process.
#[derive(Clone, Debug)]
pub(super) struct Spec {
    pub sub: SubId,
    pub inst: usize,
    pub proc: usize,
    pub binds: Vec<(ObjId, SigRef)>,
}

/// How an object names a signal: the whole signal or a static part.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Part {
    Whole,
    /// Record elements, elements and a trailing slice (offsets from the
    /// left; a slice keeps the formal's bounds).
    Path(Vec<Sel>),
}

#[derive(Clone, Debug)]
pub(super) struct SigRef {
    pub sig: usize,
    pub part: Part,
}

/// An observed static part, updated from transactions rather than value changes.
#[derive(Clone, Debug)]
pub(super) struct PartActivity {
    pub sig: usize,
    pub leaves: Vec<i64>,
    pub loc: Loc,
}

/// The elements a driver covers.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Cov {
    All,
    Set(BTreeSet<i64>),
}

impl Cov {
    /// Whether two coverages share a leaf in `base..base + count`.
    pub(super) fn overlaps(&self, other: &Cov, base: i64, count: i64) -> bool {
        match (self, other) {
            (Cov::All, Cov::All) => count > 0,
            (Cov::All, Cov::Set(x)) | (Cov::Set(x), Cov::All) => {
                x.range(base..base + count).next().is_some()
            }
            (Cov::Set(a), Cov::Set(b)) => a
                .range(base..base + count)
                .any(|k| b.contains(k)),
        }
    }
    fn add(&mut self, other: Cov) {
        match (std::mem::replace(self, Cov::All), other) {
            (Cov::Set(mut a), Cov::Set(b)) => {
                a.extend(b);
                *self = Cov::Set(a);
            }
            _ => *self = Cov::All,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Driver {
    pub cov: Cov,
    /// Assigned through elements or slices: per-element transactions.
    pub slots: bool,
    /// Assigned through a port with a default value, and the instance:
    /// the driver's initial value (§14.7.2).
    pub init: Option<(ObjId, usize)>,
}

#[derive(Clone, Debug)]
pub(super) struct InstInfo {
    pub arch: usize,
    /// Generic values given by the instance's generic map.
    pub generics: BTreeMap<ObjId, (HExpr, usize)>,
    /// The enclosing instance of a block or generate iteration, whose
    /// objects it sees.
    pub parent: Option<usize>,
    /// The instance containing this one, and its label there (the top:
    /// its entity name), for external names (§8.7).
    pub container: Option<usize>,
    pub label: String,
}

/// A wait site: the conditions (SV, kernel scope) of the events it is
/// sensitive to.
pub(super) struct Site {
    pub conds: Vec<String>,
    // A whole signal whose event is necessary for this sensitivity list.
    source: Option<usize>,
}

/// The target of a signal assignment.
enum Target {
    Whole(usize),
    /// A part: signal, path, scalar leaves covered.
    Path(usize, Vec<DSel>, Cov),
}

/// Package objects and top-level instance objects keep plain names.
pub(super) const GLOBAL: usize = usize::MAX;

/// Driver ids from here on are the drivers of port associations with a
/// formal conversion or partial formal (`Link`), not processes.
pub(super) const PSEUDO: usize = 1 << 30;

/// A step of the update phase (`Lw::update_order`).
#[derive(Clone, Copy, Debug)]
enum UpdStep {
    /// A signal's update by its drivers.
    Sig(usize),
    /// An in-port link (index into `links`).
    In(usize),
}

/// Whether two parts of one signal may overlap: `false` only when their
/// paths provably select different elements.
fn parts_overlap(a: &Part, b: &Part) -> bool {
    let (Part::Path(x), Part::Path(y)) = (a, b) else {
        return true;
    };
    for (p, q) in x.iter().zip(y) {
        let disjoint = match (p, q) {
            (Sel::Field(i), Sel::Field(j)) => i != j,
            (Sel::Elem(i), Sel::Elem(j)) => i != j,
            (Sel::Elem(i), Sel::Slice(o, n)) | (Sel::Slice(o, n), Sel::Elem(i)) => {
                *i < *o || *i >= o + n
            }
            (Sel::Slice(o1, n1), Sel::Slice(o2, n2)) => o1 + n1 <= *o2 || o2 + n2 <= *o1,
            _ => return true,
        };
        if disjoint {
            return false;
        }
        if p != q {
            return true;
        }
    }
    true
}

/// A port association through a conversion or a partial formal: a
/// signal (part) computed from others without a delta (§14.7.3.4). Mode
/// `in` writes the formal's effective value; mode `out` the driving value
/// of the actual (a driver of it).
#[derive(Clone, Debug)]
pub(super) struct Link {
    pub inn: bool,
    pub target: SigRef,
    /// The value and the instance context it is evaluated in.
    pub value: HExpr,
    pub ctx: usize,
    /// The signals whose activity recomputes it.
    pub sources: Vec<usize>,
    /// Mode `out`: the driver of the actual.
    pub drv: usize,
    /// A driver with an SV value (`mixed::ForeignIn`, by index).
    pub foreign: Option<usize>,
}

/// How an expression uses the object at its root.
enum PackUse {
    Whole,
    Elem,
    Field,
    FieldElem,
    Other,
}

/// A record-array type seen while deciding whether it can be one vector.
#[derive(Default)]
struct PackSt {
    bad: bool,
    signals: usize,
    drivers: BTreeSet<(usize, usize)>,
    /// Held by a record field of a signal or port (`hwif_in.arr`): driven
    /// by field (`record_pack_split`), so any number of processes.
    nested: bool,
    /// A process assigns part of a field (`r(i).v(3)`), which a leaf per
    /// field cannot hold for one driver of several.
    part_target: bool,
}

impl<'a> Lw<'a> {
    // ---- the instance tree ----------------------------------------------------------

    /// Pack static record arrays only when all their uses are supported.
    /// Direct signals use a single driver. Record fields can use separate
    /// drivers per element field when every write covers a whole field
    /// without delay (§14.7.2, §10.5.2.2).
    fn select_record_packs(&mut self, top: usize) {
        let mut st: BTreeMap<TypeId, PackSt> = BTreeMap::new();
        let objs = self.d.objects.clone();
        for (o, info) in objs.iter().enumerate() {
            if self.record_array_shape(info.ty).is_none() {
                continue;
            }
            let e = st.entry(self.base(info.ty)).or_default();
            match info.kind {
                ObjKind::Signal => {
                    e.signals += 1;
                    if info.init.is_some() || self.d.sig_kinds.contains_key(&o) {
                        e.bad = true;
                    }
                }
                ObjKind::Param(ObjClass::Signal, _) | ObjKind::Port(_) => e.bad = true,
                ObjKind::Variable
                | ObjKind::SharedVariable
                | ObjKind::Constant
                | ObjKind::Generic
                | ObjKind::File
                | ObjKind::Param(_, _)
                | ObjKind::LoopParam => e.bad = true,
            }
        }
        // The top's ports meet SV, whose conversions read a record array
        // element by element (`mixed::unpack_in`).
        let top_ports: BTreeSet<ObjId> = self.d.archs[top].ports.iter().copied().collect();
        for (o, info) in objs.iter().enumerate() {
            if self.record_array_shape(info.ty).is_some() {
                // Below a record array there are only packable fields.
                continue;
            }
            // A record array reached from a signal or port through record
            // fields only is a candidate stored by field; any other
            // nesting (array elements, variables, parameters) is not.
            let holder = match info.kind {
                ObjKind::Signal => info.init.is_none() && !self.d.sig_kinds.contains_key(&o),
                ObjKind::Port(_) => info.init.is_none() && !top_ports.contains(&o),
                _ => false,
            };
            self.pack_scan_fields(info.ty, holder, &mut BTreeSet::new(), &mut st);
        }
        if st.is_empty() {
            return;
        }
        for info in &objs {
            // A permission applies to the base type wherever it is reused.
            // Unconstrained objects do not pass through the direct
            // signal/driver checks above.
            if self.record_array_shape(info.ty).is_some() {
                self.pack_reject_type_uses(info.ty, false, &mut BTreeSet::new(), &mut st);
            }
            if let Some(init) = &info.init {
                self.pack_visit_expr(init, None, false, &mut st);
            }
        }
        // Procedure bodies are lowered per calling process. Without binding
        // their signal actuals here, conservatively retain per-element drivers
        // for global writes in any subprogram, including transitive calls.
        let subprogram_driver = (usize::MAX, usize::MAX);
        let design = self.d;
        for sub in &design.subprograms {
            if let Some(ret) = sub.ret {
                self.pack_reject_type_uses(ret, true, &mut BTreeSet::new(), &mut st);
            }
            if let Some(body) = &sub.body {
                for stmt in &body.stmts {
                    self.pack_visit_stmt(subprogram_driver.0, subprogram_driver.1, stmt, &mut st);
                }
            }
        }
        for (ai, arch) in self.d.archs.clone().iter().enumerate() {
            for (pi, p) in arch.processes.iter().enumerate() {
                if let Some(sens) = &p.sens {
                    for e in sens {
                        self.pack_visit_expr(e, None, false, &mut st);
                    }
                }
                for s in &p.stmts {
                    self.pack_visit_stmt(ai, pi, s, &mut st);
                }
            }
            for inst in &arch.instances {
                for (_, actual) in &inst.port_map {
                    if let Some(e) = actual {
                        self.pack_mark_connected(e, &mut st);
                    }
                }
                for pc in &inst.port_conv {
                    self.pack_mark_connected(&pc.target, &mut st);
                    self.pack_mark_connected(&pc.value, &mut st);
                }
            }
            for f in &arch.foreign {
                for (_, actual) in &f.ports {
                    if let Some(e) = actual {
                        self.pack_mark_connected(e, &mut st);
                    }
                }
            }
        }
        for (ty, e) in st {
            let drivers_ok = if e.nested {
                !e.part_target
            } else {
                e.drivers.len() <= 1
            };
            if !e.bad && e.signals > 0 && drivers_ok && !e.drivers.contains(&subprogram_driver) {
                self.record_pack_ok.insert(ty);
                if e.nested {
                    self.record_pack_split.insert(ty);
                }
            }
        }
    }

    /// Record arrays in type `ty` reached through record fields: held by
    /// a signal or port (`holder`) they are candidates stored by field;
    /// below an array element, or held otherwise, they are not packed.
    fn pack_scan_fields(
        &self,
        ty: TypeId,
        holder: bool,
        seen: &mut BTreeSet<(TypeId, bool)>,
        st: &mut BTreeMap<TypeId, PackSt>,
    ) {
        // A record can be reached both directly and through an array.
        // The latter must disqualify packing regardless of visit order.
        if !seen.insert((ty, holder)) {
            return;
        }
        let b = self.base(ty);
        if self.record_array_shape(ty).is_some() {
            let slot = st.entry(b).or_default();
            if holder {
                slot.nested = true;
                slot.signals += 1;
            } else {
                slot.bad = true;
            }
            return;
        }
        match &self.d.types[b].kind {
            TypeKind::Record(fields) => {
                for (_, ft) in fields {
                    self.pack_scan_fields(*ft, holder, seen, st);
                }
            }
            TypeKind::Array { elem, .. } | TypeKind::Access(elem) | TypeKind::File(elem) => {
                self.pack_scan_fields(*elem, false, seen, st);
            }
            _ => {}
        }
    }

    /// A record array reached from an object through record fields
    /// (`hwif_in.arr(i).f`), and how the expression uses it. `None` when
    /// the root object's own type is the record array (`pack_access`).
    fn pack_nested_access(&self, e: &HExpr) -> Option<(TypeId, PackUse)> {
        let mut chain: Vec<&HExpr> = Vec::new();
        let mut cur = e;
        let root = loop {
            match &cur.kind {
                HExprKind::Obj(o) => break *o,
                HExprKind::Field(b, _) | HExprKind::Index(b, _) | HExprKind::Slice(b, _) => {
                    chain.push(cur);
                    cur = b;
                }
                _ => return None,
            }
        };
        chain.reverse();
        let mut ty = self.d.objects.get(root)?.ty;
        if self.record_array_shape(ty).is_some() {
            return None;
        }
        for (k, x) in chain.iter().enumerate() {
            let HExprKind::Field(_, fi) = &x.kind else {
                return None;
            };
            ty = self.d.record_fields(ty).get(*fi)?.1;
            if self.record_array_shape(ty).is_none() {
                continue;
            }
            let index1 = |x: &HExpr| matches!(&x.kind, HExprKind::Index(_, idx) if idx.len() == 1);
            let field = |x: &HExpr| matches!(&x.kind, HExprKind::Field(..));
            let use_ = match &chain[k + 1..] {
                [] => PackUse::Whole,
                [i] if index1(i) => PackUse::Elem,
                [i, f] if index1(i) && field(f) => PackUse::Field,
                [i, f, j] if index1(i) && field(f) && index1(j) => PackUse::FieldElem,
                _ => PackUse::Other,
            };
            return Some((self.base(ty), use_));
        }
        None
    }

    /// A candidate used inside another type has storage and value paths the
    /// direct-object gate does not inspect. Keep that base type unpacked.
    fn pack_reject_type_uses(
        &self,
        ty: TypeId,
        nested: bool,
        seen: &mut BTreeSet<TypeId>,
        st: &mut BTreeMap<TypeId, PackSt>,
    ) {
        if !seen.insert(ty) {
            return;
        }
        let b = self.base(ty);
        if nested && let Some(slot) = st.get_mut(&b) {
            slot.bad = true;
        }
        match &self.d.types[b].kind {
            TypeKind::Array { elem, .. } | TypeKind::Access(elem) | TypeKind::File(elem) => {
                self.pack_reject_type_uses(*elem, true, seen, st);
            }
            TypeKind::Record(fields) => {
                for (_, field) in fields {
                    self.pack_reject_type_uses(*field, true, seen, st);
                }
            }
            _ => {}
        }
    }

    /// A port actual shares drivers with the formal, so its type is not packed.
    fn pack_mark_connected(&mut self, e: &HExpr, st: &mut BTreeMap<TypeId, PackSt>) {
        if let Some(b) = self.pack_root_type(e) {
            st.entry(b).or_default().bad = true;
        }
        if let Some((b, _)) = self.pack_nested_access(e) {
            st.entry(b).or_default().bad = true;
        }
        self.pack_visit_expr(e, None, false, st);
    }

    fn pack_root_type(&self, e: &HExpr) -> Option<TypeId> {
        let (o, _) = self.pack_access(e)?;
        let ty = self.d.objects.get(o)?.ty;
        // Bounds live on the subtype. `record_array_shape` needs that
        // type; the decision is stored under the base.
        self.record_array_shape(ty)?;
        Some(self.base(ty))
    }

    fn pack_visit_stmt(
        &mut self,
        arch: usize,
        pi: usize,
        s: &HStmt,
        st: &mut BTreeMap<TypeId, PackSt>,
    ) {
        let key = Some((arch, pi));
        match &s.kind {
            HStmtKind::SignalAssign { target, delay, waves } => {
                let delayed = matches!(delay, Some(HDelay::Transport | HDelay::Inertial(Some(_))))
                    || waves.iter().any(|w| w.after.is_some() || w.value.is_none());
                if delayed && let Some(b) = self.pack_root_type(target) {
                    st.entry(b).or_default().bad = true;
                }
                if delayed && let Some((b, _)) = self.pack_nested_access(target) {
                    st.entry(b).or_default().bad = true;
                }
                // A write of a whole record holding a record array.
                self.pack_reject_type_uses(target.ty, false, &mut BTreeSet::new(), st);
                self.pack_visit_expr(target, key, true, st);
                for w in waves {
                    if let Some(v) = &w.value {
                        self.pack_visit_expr(v, key, false, st);
                    }
                    if let Some(a) = &w.after {
                        self.pack_visit_expr(a, key, false, st);
                    }
                }
                if let Some(HDelay::Inertial(Some(r))) = delay {
                    self.pack_visit_expr(r, key, false, st);
                }
            }
            HStmtKind::Wait { on, until, timeout } => {
                for e in on.iter().chain(until).chain(timeout) {
                    self.pack_visit_expr(e, key, false, st);
                }
            }
            HStmtKind::Assert { cond, report, severity } => {
                for e in [cond, report, severity].into_iter().flatten() {
                    self.pack_visit_expr(e, key, false, st);
                }
            }
            HStmtKind::VarAssign { target, value } => {
                self.pack_visit_expr(target, key, false, st);
                self.pack_visit_expr(value, key, false, st);
            }
            HStmtKind::Force { target, value } => {
                if let Some(b) = self.pack_root_type(target) {
                    st.entry(b).or_default().bad = true;
                }
                if let Some((b, _)) = self.pack_nested_access(target) {
                    st.entry(b).or_default().bad = true;
                }
                self.pack_reject_type_uses(target.ty, false, &mut BTreeSet::new(), st);
                self.pack_visit_expr(target, key, false, st);
                if let Some(v) = value {
                    self.pack_visit_expr(v, key, false, st);
                }
            }
            HStmtKind::Call(sub, args) => {
                let params = self.d.subprograms[*sub].params.clone();
                for (i, e) in args.iter().enumerate() {
                    if params.get(i).is_some_and(|p| {
                        matches!(self.d.objects[*p].kind, ObjKind::Param(ObjClass::Signal, _))
                    }) {
                        // A scalar signal formal may assign a field after a
                        // delay or from another process (§14.7.2, §10.5.2.2).
                        if self.needs_signal_activity(params[i]) {
                            self.pack_observe_activity(e, st);
                        }
                        self.pack_mark_connected(e, st);
                    } else {
                        self.pack_visit_expr(e, key, false, st);
                    }
                }
            }
            HStmtKind::If(arms, else_) => {
                for (c, body) in arms {
                    self.pack_visit_expr(c, key, false, st);
                    for s in body {
                        self.pack_visit_stmt(arch, pi, s, st);
                    }
                }
                if let Some(else_) = else_ {
                    for s in else_ {
                        self.pack_visit_stmt(arch, pi, s, st);
                    }
                }
            }
            HStmtKind::Case { expr, alts } => {
                self.pack_visit_expr(expr, key, false, st);
                for (_, body) in alts {
                    for s in body {
                        self.pack_visit_stmt(arch, pi, s, st);
                    }
                }
            }
            HStmtKind::Loop { body, scheme, .. } => {
                if let HLoop::While(c) = scheme {
                    self.pack_visit_expr(c, key, false, st);
                }
                if let HLoop::For(_, r) = scheme {
                    self.pack_visit_expr(&r.left, key, false, st);
                    self.pack_visit_expr(&r.right, key, false, st);
                    if let Some((o, _, _)) = &r.of_obj {
                        self.pack_visit_expr(o, key, false, st);
                    }
                }
                for s in body {
                    self.pack_visit_stmt(arch, pi, s, st);
                }
            }
            HStmtKind::Next(_, c) | HStmtKind::Exit(_, c) => {
                if let Some(c) = c {
                    self.pack_visit_expr(c, key, false, st);
                }
            }
            HStmtKind::Return(v) => {
                if let Some(v) = v {
                    self.pack_visit_expr(v, key, false, st);
                }
            }
            HStmtKind::Null | HStmtKind::InitObj(_) => {}
        }
    }

    fn pack_visit_expr(
        &mut self,
        e: &HExpr,
        proc: Option<(usize, usize)>,
        target: bool,
        st: &mut BTreeMap<TypeId, PackSt>,
    ) {
        if let Some((o, kind)) = self.pack_access(e)
            && let Some(info) = self.d.objects.get(o)
            && let Some(b) = self.record_array_shape(info.ty).map(|_| self.base(info.ty))
        {
            let slot = st.entry(b).or_default();
            match kind {
                PackUse::Field | PackUse::FieldElem => {
                    if target && let Some(p) = proc {
                        slot.drivers.insert(p);
                    }
                    if target && matches!(kind, PackUse::FieldElem) {
                        slot.part_target = true;
                    }
                }
                PackUse::Whole | PackUse::Elem | PackUse::Other => slot.bad = true,
            }
            self.pack_visit_indexes(e, proc, st);
            return;
        }
        if let Some((b, kind)) = self.pack_nested_access(e) {
            let slot = st.entry(b).or_default();
            match kind {
                PackUse::Field => {
                    if target && let Some(p) = proc {
                        slot.drivers.insert(p);
                    }
                }
                PackUse::FieldElem => {
                    if target {
                        slot.part_target = true;
                    }
                }
                // Reading the whole array is reading one vector; writing
                // it, or an element, is not by field.
                PackUse::Whole if !target => {}
                PackUse::Whole | PackUse::Elem | PackUse::Other => slot.bad = true,
            }
            self.pack_visit_indexes(e, proc, st);
            return;
        }
        self.pack_visit_children(e, proc, st);
    }

    /// Index and slice expressions under an access already classified.
    fn pack_visit_indexes(
        &mut self,
        e: &HExpr,
        proc: Option<(usize, usize)>,
        st: &mut BTreeMap<TypeId, PackSt>,
    ) {
        match &e.kind {
            HExprKind::Index(b, idx) => {
                for i in idx {
                    self.pack_visit_expr(i, proc, false, st);
                }
                self.pack_visit_indexes(b, proc, st);
            }
            HExprKind::Field(b, _) | HExprKind::Convert(b) | HExprKind::Qualified(b) => {
                self.pack_visit_indexes(b, proc, st);
            }
            HExprKind::Slice(b, r) => {
                self.pack_visit_expr(&r.left, proc, false, st);
                self.pack_visit_expr(&r.right, proc, false, st);
                self.pack_visit_indexes(b, proc, st);
            }
            _ => {}
        }
    }

    // Part activity uses scalar transaction indices across the entire
    // signal (§16.2.4), including siblings outside the selected field.
    fn pack_observe_activity(&self, e: &HExpr, st: &mut BTreeMap<TypeId, PackSt>) {
        if let Some((o, _)) = self.pack_access(e)
            && !matches!(e.kind, HExprKind::Obj(_))
        {
            self.pack_reject_type_uses(self.d.objects[o].ty, true, &mut BTreeSet::new(), st);
        }
    }

    fn pack_visit_children(
        &mut self,
        e: &HExpr,
        proc: Option<(usize, usize)>,
        st: &mut BTreeMap<TypeId, PackSt>,
    ) {
        match &e.kind {
            HExprKind::Lit(_) | HExprKind::Obj(_) | HExprKind::NewOf(_) => {}
            HExprKind::Call(sub, args) => {
                for (i, a) in args.iter().enumerate() {
                    if let Some(&p) = self.d.subprograms[*sub].params.get(i)
                        && matches!(self.d.objects[p].kind, ObjKind::Param(ObjClass::Signal, _))
                        && self.needs_signal_activity(p)
                    {
                        self.pack_observe_activity(a, st);
                    }
                    self.pack_visit_expr(a, proc, false, st);
                }
            }
            HExprKind::Index(b, idx) => {
                self.pack_visit_expr(b, proc, false, st);
                for i in idx {
                    self.pack_visit_expr(i, proc, false, st);
                }
            }
            HExprKind::Slice(b, r) => {
                self.pack_visit_expr(b, proc, false, st);
                self.pack_visit_expr(&r.left, proc, false, st);
                self.pack_visit_expr(&r.right, proc, false, st);
                if let Some((o, _, _)) = &r.of_obj {
                    self.pack_visit_expr(o, proc, false, st);
                }
            }
            HExprKind::Field(b, _)
            | HExprKind::Convert(b)
            | HExprKind::Qualified(b)
            | HExprKind::Deref(b) => self.pack_visit_expr(b, proc, false, st),
            HExprKind::ArrayAgg(items) => {
                for (choices, v) in items {
                    for c in choices {
                        if let HChoice::Expr(x) = c {
                            self.pack_visit_expr(x, proc, false, st);
                        }
                        if let HChoice::Range(r) = c {
                            self.pack_visit_expr(&r.left, proc, false, st);
                            self.pack_visit_expr(&r.right, proc, false, st);
                        }
                    }
                    self.pack_visit_expr(v, proc, false, st);
                }
            }
            HExprKind::RecordAgg(fs) => {
                for f in fs {
                    self.pack_visit_expr(f, proc, false, st);
                }
            }
            HExprKind::Attr(name, p, param) => {
                if let AttrPrefix::Expr(x) = p.as_ref() {
                    if matches!(name.as_str(), "active" | "last_active" | "quiet" | "transaction") {
                        self.pack_observe_activity(x, st);
                    }
                    self.pack_visit_expr(x, proc, false, st);
                }
                if let Some(x) = param {
                    self.pack_visit_expr(x, proc, false, st);
                }
            }
            HExprKind::New(v) => {
                if let Some(v) = v {
                    self.pack_visit_expr(v, proc, false, st);
                }
            }
            HExprKind::Cond(arms, els) => {
                for (c, v) in arms {
                    self.pack_visit_expr(c, proc, false, st);
                    self.pack_visit_expr(v, proc, false, st);
                }
                self.pack_visit_expr(els, proc, false, st);
            }
        }
    }

    /// How an expression uses an object, if the object is its root.
    fn pack_access(&self, e: &HExpr) -> Option<(ObjId, PackUse)> {
        match &e.kind {
            HExprKind::Obj(o) => Some((*o, PackUse::Whole)),
            HExprKind::Slice(b, _) => {
                let (o, _) = self.pack_access(b)?;
                Some((o, PackUse::Other))
            }
            HExprKind::Index(b, idx) => match &b.kind {
                HExprKind::Field(_, _) => {
                    let (o, inner) = self.pack_access(b)?;
                    if matches!(inner, PackUse::Field) && idx.len() == 1 {
                        Some((o, PackUse::FieldElem))
                    } else {
                        Some((o, PackUse::Other))
                    }
                }
                _ => {
                    let (o, inner) = self.pack_access(b)?;
                    if matches!(inner, PackUse::Whole) && idx.len() == 1 {
                        Some((o, PackUse::Elem))
                    } else {
                        Some((o, PackUse::Other))
                    }
                }
            },
            HExprKind::Field(b, _) => {
                let (o, inner) = self.pack_access(b)?;
                if matches!(inner, PackUse::Elem) {
                    Some((o, PackUse::Field))
                } else {
                    Some((o, PackUse::Other))
                }
            }
            _ => None,
        }
    }

    /// Elaborate the hierarchy below the top architecture: signals,
    /// port associations and processes in elaboration order.
    pub(super) fn elaborate(&mut self, top: usize) {
        self.select_record_packs(top);
        // The objects each architecture's scope declares (for the scopes
        // of blocks and generate iterations).
        self.arch_objs = self
            .d
            .archs
            .iter()
            .map(|a| {
                let mut set: std::collections::HashSet<ObjId> = std::collections::HashSet::new();
                set.extend(
                    a.generics
                        .iter()
                        .chain(&a.ports)
                        .chain(&a.signals)
                        .chain(&a.constants),
                );
                for p in &a.processes {
                    set.extend(p.locals.iter().copied());
                }
                set
            })
            .collect();
        self.insts.push(InstInfo {
            arch: top,
            generics: BTreeMap::new(),
            parent: None,
            container: None,
            label: self.d.archs[top].entity.clone(),
        });
        // Signals declared in packages.
        let pkg_sigs: Vec<ObjId> = self
            .d
            .packages
            .values()
            .flat_map(|(p, _)| p.objects.iter().copied())
            .filter(|o| matches!(self.d.objects[*o].kind, ObjKind::Signal))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        for o in pkg_sigs {
            self.new_sig(GLOBAL, o);
        }
        let ports = self.d.archs[top].ports.clone();
        for p in ports {
            self.new_sig(0, p);
        }
        self.elab_inst(0);
    }

    fn new_sig(&mut self, inst: usize, o: ObjId) -> usize {
        let id = self.sigs.len();
        self.sigs.push(Sig {
            obj: o,
            ty: self.d.objects[o].ty,
            inst,
            init_expr: None,
            implicit: None,
        });
        self.sig_map.insert(
            (inst, o),
            SigRef {
                sig: id,
                part: Part::Whole,
            },
        );
        id
    }

    fn elab_inst(&mut self, inst: usize) {
        let ai = self.insts[inst].arch;
        let signals = self.d.archs[ai].signals.clone();
        for s in signals {
            self.new_sig(inst, s);
        }
        // Concurrent statements in source order.
        let mut items: Vec<(usize, bool, usize)> = Vec::new();
        for (pi, p) in self.d.archs[ai].processes.iter().enumerate() {
            items.push((p.loc.span.start, false, pi));
        }
        for (ii, i) in self.d.archs[ai].instances.iter().enumerate() {
            items.push((i.loc.span.start, true, ii));
        }
        items.sort();
        for (_, is_inst, i) in items {
            if !is_inst {
                self.procs.push((inst, ai, i));
                continue;
            }
            let ins = self.d.archs[ai].instances[i].clone();
            let Some(child_arch) = ins.arch_index else {
                self.err(
                    &ins.loc,
                    "the instantiated design entity has no architecture",
                );
                continue;
            };
            let child = self.insts.len();
            let generics = ins
                .generic_map
                .iter()
                .map(|(f, e)| (*f, (e.clone(), inst)))
                .collect();
            let nested = self.d.archs[child_arch].nested;
            self.insts.push(InstInfo {
                arch: child_arch,
                generics,
                parent: nested.then_some(inst),
                container: Some(inst),
                label: ins.label.to_ascii_lowercase(),
            });
            let mut mapped = BTreeSet::new();
            for (formal, actual) in &ins.port_map {
                mapped.insert(*formal);
                match actual {
                    None => {
                        self.new_sig(child, *formal);
                    }
                    Some(e) => match self.actual_ref(inst, e) {
                        Some(r) => {
                            self.sig_map.insert((child, *formal), r);
                        }
                        None if self.is_static_actual(e) => {
                            // A static expression: a signal of its own with
                            // that value.
                            let s = self.new_sig(child, *formal);
                            self.sigs[s].init_expr = Some((e.clone(), inst));
                        }
                        None => {
                            self.err(&e.loc, "this port actual is not supported yet");
                            self.new_sig(child, *formal);
                        }
                    },
                }
            }
            let ports = self.d.archs[child_arch].ports.clone();
            for p in ports {
                if !mapped.contains(&p) {
                    self.new_sig(child, p);
                }
            }
            for pc in &ins.port_conv {
                let inn = pc.mode == Mode::In;
                let (tctx, vctx) = if inn { (child, inst) } else { (inst, child) };
                let Some(target) = self.actual_ref(tctx, &pc.target) else {
                    self.err(&pc.target.loc, "this port association is not supported yet");
                    continue;
                };
                let mut sources = Vec::new();
                self.sig_sources(vctx, &pc.value, &mut sources);
                let drv = PSEUDO + self.links.len();
                if !inn {
                    let (cov, slots) = match &target.part {
                        Part::Whole => (Cov::All, false),
                        Part::Path(p) => (
                            self.path_cov(self.sigs[target.sig].ty, &dsels(p)),
                            true,
                        ),
                    };
                    self.add_driver(target.sig, drv, cov, slots);
                }
                self.links.push(Link {
                    inn,
                    target,
                    value: pc.value.clone(),
                    ctx: vctx,
                    sources,
                    drv,
                    foreign: None,
                });
            }
            self.elab_inst(child);
        }
        // SV modules bound to components.
        let foreign = self.d.archs[ai].foreign.clone();
        for fi in &foreign {
            self.sv_instance(inst, fi);
        }
    }

    /// The signal (part) an actual names in the context of `inst`.
    pub(super) fn actual_ref(&self, inst: usize, e: &HExpr) -> Option<SigRef> {
        let (base, sel) = match &e.kind {
            HExprKind::Obj(o) => return self.lookup_sig(inst, *o),
            HExprKind::Field(b, i) => (self.actual_ref(inst, b)?, vec![Sel::Field(*i)]),
            HExprKind::Index(b, idx) => {
                let base = self.actual_ref(inst, b)?;
                let mut sels = Vec::new();
                for (k, x) in idx.iter().enumerate() {
                    let i = self.d.eval(x)?.as_i64()?;
                    let (l, dir, _) = if k == 0 {
                        self.static_bounds(b.ty)?
                    } else {
                        let sr = self.d.array_index_ranges(b.ty)?.get(k)?.clone()?;
                        (sr.left.as_i64()?, sr.dir, 0)
                    };
                    sels.push(Sel::Elem(match dir {
                        Dir::To => i - l,
                        Dir::Downto => l - i,
                    }));
                }
                (base, sels)
            }
            HExprKind::Slice(b, r) => {
                let base = self.actual_ref(inst, b)?;
                let (l, dir, _) = self.static_bounds(b.ty)?;
                let (left, len) = match &r.static_val {
                    Some(sr) => (sr.left.as_i64()?, sr.length()),
                    None => {
                        let a = self.d.eval(&r.left)?.as_i64()?;
                        let z = self.d.eval(&r.right)?.as_i64()?;
                        (a, if r.dir == Dir::To { z - a + 1 } else { a - z + 1 })
                    }
                };
                let off = match dir {
                    Dir::To => left - l,
                    Dir::Downto => l - left,
                };
                (base, vec![Sel::Slice(off, len.max(0))])
            }
            _ => return None,
        };
        let mut path = match base.part {
            Part::Whole => Vec::new(),
            Part::Path(p) => p,
        };
        for s in sel {
            // An element or slice of a slice: offsets from the slice's start.
            match (path.last().cloned(), s) {
                (Some(Sel::Slice(o, _)), Sel::Elem(k)) => {
                    path.pop();
                    path.push(Sel::Elem(o + k));
                }
                (Some(Sel::Slice(o, _)), Sel::Slice(k, n)) => {
                    path.pop();
                    path.push(Sel::Slice(o + k, n));
                }
                (Some(Sel::Slice(..)), Sel::Field(_)) => return None,
                (_, s) => path.push(s),
            }
        }
        Some(SigRef {
            sig: base.sig,
            part: Part::Path(path),
        })
    }

    fn is_static_actual(&self, e: &HExpr) -> bool {
        self.d.eval(e).is_some()
    }

    /// The signals an expression reads, in the context of `inst`.
    fn sig_sources(&self, inst: usize, h: &HExpr, out: &mut Vec<usize>) {
        match &h.kind {
            HExprKind::Obj(o) => {
                if matches!(self.d.objects[*o].kind, ObjKind::Signal | ObjKind::Port(_))
                    && let Some(r) = self.lookup_sig(inst, *o)
                    && !out.contains(&r.sig)
                {
                    out.push(r.sig);
                }
            }
            HExprKind::Call(_, a) | HExprKind::RecordAgg(a) => {
                for x in a {
                    self.sig_sources(inst, x, out);
                }
            }
            HExprKind::Cond(arms, last) => {
                for (c, v) in arms {
                    self.sig_sources(inst, c, out);
                    self.sig_sources(inst, v, out);
                }
                self.sig_sources(inst, last, out);
            }
            HExprKind::Index(b, i) => {
                self.sig_sources(inst, b, out);
                for x in i {
                    self.sig_sources(inst, x, out);
                }
            }
            HExprKind::Slice(b, _)
            | HExprKind::Field(b, _)
            | HExprKind::Convert(b)
            | HExprKind::Qualified(b) => self.sig_sources(inst, b, out),
            _ => {}
        }
    }

    /// The function applying link `n`: an `in` link recomputes the
    /// formal's value (`init`: its initial value); an `out` link the
    /// driving value it contributes to the actual.
    fn link_sv(&mut self, n: usize) -> String {
        let l = self.links[n].clone();
        let s = l.target.sig;
        let sig = self.sigs[s].clone();
        let loc = self.d.objects[sig.obj].loc.clone();
        let r = self.repr(sig.ty, &loc);
        let saved = std::mem::replace(&mut self.inst, l.ctx);
        self.temps.clear();
        let dst = if l.inn {
            "nv".to_string()
        } else {
            format!("vh_dv{}_{}", s, l.drv)
        };
        let assign = match (l.target.part.clone(), l.foreign) {
            (Part::Whole, Some(k)) => {
                let v = self.foreign_value(k);
                format!("    {} = {};\n", dst, v)
            }
            (Part::Whole, None) => {
                let target = HExpr {
                    kind: HExprKind::Obj(sig.obj),
                    ty: sig.ty,
                    loc: loc.clone(),
                };
                let v = self.store_value_init(&target, &l.value);
                format!("    {} = {};\n", dst, v)
            }
            (Part::Path(path), f) => {
                let (sel, slice, at) = self.path_sv(sig.ty, &path, &loc);
                let tr = match slice {
                    None => self.repr(at, &loc),
                    Some((_, len)) => match self.repr(at, &loc) {
                        Repr::Pk(w, _) => Repr::Pk(w, len),
                        r => r,
                    },
                };
                let v = match f {
                    Some(k) => {
                        let v = self.foreign_value(k);
                        let fr = self.repr(self.fins[k].ty, &loc);
                        let bsv = self.static_bounds(self.fins[k].ty).map(|b| self.bounds_sv(b));
                        self.coerce(v, &fr, &tr, bsv, &loc)
                    }
                    None => self.ex_as(&l.value, &tr),
                };
                match (slice, &tr) {
                    (None, _) => format!("    {}{} = {};\n", dst, sel, v),
                    (Some((k, len)), Repr::Pk(w, _)) => {
                        let Repr::Pk(_, n) = self.repr(at, &loc) else {
                            unreachable!()
                        };
                        let part = Self::pk_part(&format!("{}{}", dst, sel), *w, n, k, len);
                        format!("    {} = {};\n", part, v)
                    }
                    (Some((k, len)), _) => {
                        let (f, line, _) = self.file_line(&l.value.loc);
                        format!(
                            "    vh_lv = {v};\n    if (vh_lv.d.size() != {len}) vh_fatal($sformatf(\"bound check failure at %s:%0d\", {f}, {line}));\n    else for (int j = 0; j < {len}; j++) {dst}{sel}.d[{k} + j] = vh_lv.d[j];\n",
                            v = v,
                            len = len,
                            f = sv_string(&f),
                            line = line,
                            dst = dst,
                            sel = sel,
                            k = k
                        )
                    }
                }
            }
        };
        let pre = self.flush_pre(4);
        let mut temps = String::new();
        for (name, t) in std::mem::take(&mut self.temps) {
            let _ = writeln!(temps, "    {} {};", t, name);
        }
        if let Part::Path(p) = &l.target.part
            && matches!(p.last(), Some(Sel::Slice(..)))
            && let (_, Some(_), at) = self.path_sv(sig.ty, p, &loc)
            && let r @ Repr::Arr(..) = self.repr(at, &loc)
        {
            let _ = writeln!(temps, "    {} vh_lv;", r.sv());
        }
        self.inst = saved;
        let t = r.sv();
        if l.inn {
            let eq = self.eq_expr(&r, "nv", &format!("vh_s{}", s));
            format!(
                "  function automatic void vh_lnk{n}(bit init);\n    {t} nv;\n{temps}    nv = vh_s{s};\n{pre}{assign}    if (init) begin vh_s{s} = nv; vh_s{s}_last = nv; end\n    else begin\n      vh_s{s}_act = 1;\n      if (!{eq}) begin if (!vh_s{s}_ev) vh_s{s}_last = vh_s{s}; vh_s{s} = nv; vh_s{s}_ev = 1;{event_time} end\n    end\n  endfunction\n",
                event_time = self.write_event_time(s, "$time"),
                n = n,
                t = t,
                temps = temps,
                s = s,
                pre = pre,
                assign = assign,
                eq = eq
            )
        } else {
            format!(
                "  function automatic void vh_lnk{n}();\n{temps}{pre}{assign}    vh_s{s}_act = 1;\n  endfunction\n",
                n = n,
                temps = temps,
                pre = pre,
                assign = assign,
                s = s
            )
        }
    }

    /// The order of the update phase (§14.7.3): each signal's update by
    /// its drivers (`UpdStep::Sig`, with the out-port links that drive it)
    /// and each in-port link (`UpdStep::In`, writing a part of its formal
    /// after the formal's update). A step follows the updates of the
    /// signals it reads and the in-port links that write a part of them it
    /// reads: a port with a mode view (VHDL-2019) has links both ways, and
    /// only parts tell `m.req` (driven inside, read out) from `m.ack`
    /// (written by a link from outside). Otherwise elaboration order.
    fn update_order(&self) -> Vec<UpdStep> {
        let nsig = self.sigs.len();
        let n = nsig + self.links.len();
        let node = |l: usize| {
            if self.links[l].inn {
                nsig + l
            } else {
                self.links[l].target.sig
            }
        };
        let mut deps: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut indeg = vec![0usize; n];
        let mut edge = |a: usize, b: usize, deps: &mut Vec<Vec<usize>>| {
            if a != b && !deps[a].contains(&b) {
                deps[a].push(b);
                indeg[b] += 1;
            }
        };
        for (li, l) in self.links.iter().enumerate() {
            if l.inn {
                edge(l.target.sig, nsig + li, &mut deps);
            }
            let read = self.actual_ref(l.ctx, &l.value);
            for &src in &l.sources {
                if src == l.target.sig {
                    continue;
                }
                edge(src, node(li), &mut deps);
                let part = match &read {
                    Some(r) if r.sig == src => r.part.clone(),
                    _ => Part::Whole,
                };
                for (mi, m) in self.links.iter().enumerate() {
                    if m.inn && mi != li && m.target.sig == src && parts_overlap(&part, &m.target.part) {
                        edge(nsig + mi, node(li), &mut deps);
                    }
                }
            }
        }
        let mut ready: BTreeSet<usize> = (0..n).filter(|&s| indeg[s] == 0).collect();
        let mut order = Vec::with_capacity(n);
        let mut done = vec![false; n];
        while let Some(s) = ready.pop_first() {
            order.push(s);
            done[s] = true;
            for &t in &deps[s] {
                indeg[t] -= 1;
                if indeg[t] == 0 {
                    ready.insert(t);
                }
            }
        }
        // A cycle (a link computed from its own target): the rest in order.
        order.extend((0..n).filter(|&s| !done[s]));
        // Out-port links are part of their targets' updates: no steps.
        order
            .into_iter()
            .filter_map(|s| {
                if s < nsig {
                    Some(UpdStep::Sig(s))
                } else {
                    self.links[s - nsig].inn.then_some(UpdStep::In(s - nsig))
                }
            })
            .collect()
    }

    pub(super) fn lookup_sig(&self, mut inst: usize, o: ObjId) -> Option<SigRef> {
        if self.d.externals.contains_key(&o) {
            let (i, x) = self.resolve_external(inst, o)?;
            return self.lookup_sig(i, x);
        }
        loop {
            if let Some(r) = self.sig_map.get(&(inst, o)) {
                return Some(r.clone());
            }
            match self.insts.get(inst).and_then(|i| i.parent) {
                Some(p) => inst = p,
                None => return self.sig_map.get(&(GLOBAL, o)).cloned(),
            }
        }
    }

    /// The object an external name denotes (§8.7), seen from instance
    /// `inst`: the instance declaring it and the object. An absolute
    /// path starts at the top entity, a relative one at `inst`; `^` goes
    /// up one level.
    pub(super) fn resolve_external(&self, inst: usize, o: ObjId) -> Option<(usize, ObjId)> {
        let path = self.d.externals.get(&o)?;
        let (mut cur, rest) = match path.strip_prefix('.') {
            Some(p) => {
                let mut parts = p.split('.');
                if parts.next()? != self.insts[0].label {
                    return None;
                }
                (0, parts.collect::<Vec<_>>())
            }
            None => (inst, path.split('.').collect::<Vec<_>>()),
        };
        let (last, labels) = rest.split_last()?;
        for l in labels {
            cur = if *l == "^" {
                self.insts[cur].container?
            } else {
                (0..self.insts.len())
                    .find(|&c| self.insts[c].container == Some(cur) && self.insts[c].label == *l)?
            };
        }
        let a = &self.d.archs[self.insts[cur].arch];
        let x = a
            .signals
            .iter()
            .chain(&a.ports)
            .chain(&a.constants)
            .chain(&a.generics)
            .copied()
            .find(|x| self.d.objects[*x].name == *last)?;
        Some((cur, x))
    }

    /// The instance whose scope declares object `o` as seen from `inst`:
    /// `inst` itself or the block or generate iteration enclosing it.
    pub(super) fn owner_inst(&self, inst: usize, o: ObjId) -> usize {
        let mut i = inst;
        loop {
            let Some(info) = self.insts.get(i) else {
                return inst;
            };
            let Some(p) = info.parent else {
                return if i == inst { inst } else { i };
            };
            if self.arch_objs[info.arch].contains(&o) {
                return i;
            }
            i = p;
        }
    }

    /// The SV expression reading a signal object (current or last value).
    pub(super) fn sig_read(&mut self, o: ObjId) -> String {
        let Some(r) = self.lookup_sig(self.inst, o) else {
            if self.d.externals.contains_key(&o) {
                let loc = self.d.objects[o].loc.clone();
                self.err(
                    &loc,
                    format!("no signal at external path '{}'", self.d.objects[o].name),
                );
            }
            return format!("vh_s{}", o);
        };
        if self.sigs[r.sig].implicit.is_some() {
            self.imp_refs.push(r.sig);
        }
        let base = match self.read_drv {
            // A leaf of its own driver alone: the driving value is the
            // signal's (§16.2.4).
            Some((s, _)) if s == r.sig && self.shared_slots.contains_key(&s) => format!("vh_s{}", s),
            Some((s, p)) if s == r.sig => format!("vh_dv{}_{}", s, p),
            _ if self.read_last => format!("vh_s{}_last", r.sig),
            _ => format!("vh_s{}", r.sig),
        };
        match r.part {
            Part::Whole => base,
            Part::Path(path) => {
                let ty = self.d.objects[o].ty;
                let loc = self.d.objects[o].loc.clone();
                self.path_read(&base, &path, r.sig, ty, &loc)
            }
        }
    }

    /// The signal behind a signal name (for the kernel bookkeeping).
    fn sig_of(&self, h: &HExpr) -> Option<usize> {
        match &h.kind {
            HExprKind::Obj(o) => self.lookup_sig(self.inst, *o).map(|r| r.sig),
            HExprKind::Index(b, _) | HExprKind::Slice(b, _) | HExprKind::Field(b, _) => {
                self.sig_of(b)
            }
            _ => None,
        }
    }

    /// Whether `h` names a whole signal (not a part of one).
    pub(super) fn whole_sig(&self, h: &HExpr) -> Option<usize> {
        match &h.kind {
            HExprKind::Obj(o) => match self.lookup_sig(self.inst, *o) {
                Some(SigRef {
                    sig,
                    part: Part::Whole,
                }) => Some(sig),
                _ => None,
            },
            _ => None,
        }
    }

    /// A signal attribute of a signal name (`'event`, `'active`,
    /// `'last_value`, `'last_event`, `'last_active`, §16.2.4): of the whole
    /// signal, or for a part, from the whole signal's flags and the part's
    /// values.
    /// The process being lowered tests a signal's 'event.
    pub(super) fn mark_clocked(&mut self) {
        if let Some(p) = self.cur_proc {
            self.clocked.insert(p);
        }
    }

    /// For `last_event` return the stored timestamp so calls can forward it
    /// through signal formals. The attribute expression computes the elapsed time.
    pub(super) fn sig_attr(&mut self, x: &HExpr, name: &str) -> Option<String> {
        // An implicit signal.
        if let HExprKind::Attr(an, p, prm) = &x.kind
            && is_implicit(an)
            && let AttrPrefix::Expr(px) = p.as_ref()
        {
            let r = self.implicit_sig(an, px, prm.as_deref(), x.ty, &x.loc)?;
            self.imp_refs.push(r);
            return Some(self.whole_attr(r, name));
        }
        // A signal parameter: the attributes passed with it.
        if let HExprKind::Obj(o) = &x.kind
            && matches!(self.d.objects[*o].kind, ObjKind::Param(ObjClass::Signal, _))
            && self.lookup_sig(self.inst, *o).is_none()
        {
            let p = self.obj_name(*o);
            return Some(match name {
                "event" => format!("{}_ev", p),
                "active" => format!("{}_act", p),
                "last_value" => format!("{}_last", p),
                "last_active" => {
                    self.err(
                        &x.loc,
                        "'last_active of a signal parameter is not supported yet",
                    );
                    "0".into()
                }
                _ => format!("{}_lev", p),
            });
        }
        if let HExprKind::Index(b, _) | HExprKind::Slice(b, _) | HExprKind::Field(b, _) = &x.kind
            && let HExprKind::Obj(o) = &b.kind
            && matches!(self.d.objects[*o].kind, ObjKind::Param(ObjClass::Signal, _))
            && self.lookup_sig(self.inst, *o).is_none()
        {
            let p = self.obj_name(*o);
            let cur = self.ex(x);
            let last = self.ex_last(x);
            // Compared as stored (an element of an array of unconstrained
            // arrays is a struct whatever its subtype).
            let r = self.erepr(x);
            return Some(match name {
                "event" => format!("({}_ev && !{})", p, self.eq_expr(&r, &cur, &last)),
                "active" => {
                    self.err(&x.loc, "activity of a signal parameter part is not supported yet");
                    "0".into()
                }
                "last_value" => last,
                "last_active" => {
                    self.err(
                        &x.loc,
                        "'last_active of a signal parameter is not supported yet",
                    );
                    "0".into()
                }
                _ => format!("{}_lev", p),
            });
        }
        let s = self.sig_of(x)?;
        if self.whole_sig(x).is_some() {
            return Some(self.whole_attr(s, name));
        }
        if matches!(name, "active" | "last_active") {
            return Some(self.part_activity_attr(x, name));
        }
        let cur = self.ex(x);
        let last = self.ex_last(x);
        let r = self.erepr(x);
        Some(match name {
            "event" => format!("(vh_s{}_ev && !{})", s, self.eq_expr(&r, &cur, &last)),
            "last_value" => last,
            _ => self.whole_attr(s, name),
        })
    }

    /// Check intermediate names before target_path flattens slices. For
    /// example, q(0 to 0)(1) is outside the slice even if q(1) exists (§8.4).
    fn activity_name_in_bounds(&mut self, x: &HExpr) -> bool {
        match &x.kind {
            HExprKind::Obj(_) => true,
            HExprKind::Field(b, _) => self.activity_name_in_bounds(b),
            HExprKind::Index(b, indices) => {
                if !self.activity_name_in_bounds(b) { return false; }
                for (k, index) in indices.iter().enumerate() {
                    let Some(value) = self.d.eval(index).and_then(|v| v.as_i64()) else { return false };
                    let bounds = if k == 0 {
                        self.shape(b)
                    } else {
                        self.static_dim(b.ty, k).and_then(|r| Some((r.left.as_i64()?, r.dir, r.right.as_i64()?)))
                    };
                    let Some((left, dir, right)) = bounds else { return false };
                    let inside = if dir == Dir::To { left <= value && value <= right } else { right <= value && value <= left };
                    if !inside { return false; }
                }
                true
            }
            HExprKind::Slice(b, range) => {
                if !self.activity_name_in_bounds(b) { return false; }
                let Some(selected) = self.range_bounds(range) else { return false };
                if super::packed::bounds_len(selected) == 0 { return true; }
                let Some((left, dir, right)) = self.shape(b) else { return false };
                let (lo, hi) = if dir == Dir::To { (left, right) } else { (right, left) };
                selected.1 == dir && lo <= selected.0 && selected.0 <= hi && lo <= selected.2 && selected.2 <= hi
            }
            _ => false,
        }
    }

    /// §16.2.4: a composite part is active iff one of its scalar
    /// subelements has a transaction in this cycle, including equal values.
    fn part_activity_attr(&mut self, x: &HExpr, name: &str) -> String {
        let mut invalid_bounds = false;
        let selected = self.target_path(x).and_then(|(s, path)| {
            let static_path = path.iter().all(|p| matches!(p,
                DSel::Field(_) | DSel::Elem(_, Some(_)) | DSel::Slice(_, _, Some(_))));
            let classes = self.leaf_classes(self.sigs[s].ty)?;
            // Packed record arrays collapse several scalars into one leaf.
            let scalar_leaves = classes.iter().all(|c| !matches!(
                self.d.types[self.base(c.scalar)].kind,
                TypeKind::Array { .. } | TypeKind::Record(_)));
            if !static_path || !scalar_leaves || self.has_boundary() {
                return None;
            }
            if !self.activity_name_in_bounds(x)
                || !self.activity_path_in_bounds(self.sigs[s].ty, &path)
            {
                invalid_bounds = true;
                return None;
            }
            match self.path_cov(self.sigs[s].ty, &path) {
                Cov::Set(set) => Some((s, set.into_iter().collect::<Vec<_>>())),
                Cov::All if self.path_covers_all_leaves(self.sigs[s].ty, &path) => {
                    let count = classes.last().map_or(0, |c| c.base + c.count);
                    Some((s, (0..count).collect()))
                }
                Cov::All => None,
            }
        });
        let Some((s, leaves)) = selected else {
            self.err(&x.loc, if invalid_bounds {
                "signal part activity selection is out of bounds"
            } else {
                "activity of this signal part requires static scalar selections"
            });
            return "0".into();
        };
        if leaves.is_empty() {
            return if name == "active" { "0".into() } else { "64'sd9223372036854775807".into() };
        }
        let n = match self.part_activity.iter().position(|a| a.sig == s && a.leaves == leaves) {
            Some(n) => n,
            None => {
                let n = self.part_activity.len();
                self.part_activity.push(PartActivity { sig: s, leaves, loc: x.loc.clone() });
                n
            }
        };
        if name == "active" {
            format!("vh_pa{n}")
        } else {
            // No transaction means TIME'HIGH, independent of the current time.
            format!("(vh_pa{n}_last < 0 ? 64'sd9223372036854775807 : (vh_now - vh_pa{n}_last))")
        }
    }

    /// Mark the observed parts intersecting an applied scalar range. The
    /// marks are ORed across all drivers, before resolution (§14.7.3).
    pub(super) fn part_activity_mark(&self, s: usize, range: Option<(&str, &str)>) -> String {
        let mut out = String::new();
        for (n, a) in self.part_activity.iter().enumerate().filter(|(_, a)| a.sig == s) {
            if let Some((lo, hi)) = range {
                let mut runs: Vec<(i64, i64)> = Vec::new();
                for &k in &a.leaves {
                    match runs.last_mut() {
                        Some((_, end)) if *end + 1 == k => *end = k,
                        _ => runs.push((k, k)),
                    }
                }
                let tests = runs.iter().map(|(start, end)| format!("(({lo}) <= {end} && ({hi}) >= {start})")).collect::<Vec<_>>().join(" || ");
                let _ = write!(out, " if ({tests}) vh_pa{n} = 1;");
            } else {
                let _ = write!(out, " vh_pa{n} = 1;");
            }
        }
        out
    }

    // Event flags are needed for scheduling even when no VHDL expression
    // observes the timestamp. Keep writes at their original update sites.
    fn write_event_time(&self, sig: usize, time: &str) -> String {
        if self.d.uses_last_event {
            format!(" vh_s{sig}_lev = {time};")
        } else {
            String::new()
        }
    }

    /// A signal attribute of a whole signal.
    fn whole_attr(&mut self, s: usize, name: &str) -> String {
        match name {
            "event" => format!("vh_s{}_ev", s),
            "active" => format!("vh_s{}_act", s),
            "last_value" => format!("vh_s{}_last", s),
            "last_active" => {
                self.need_lact.insert(s);
                format!("(vh_now - vh_s{}_lact)", s)
            }
            _ => format!("vh_s{}_lev", s),
        }
    }

    /// The implicit signal `x'name(t)` (§16.2.4), created on first use;
    /// `ty` is its type.
    pub(super) fn implicit_sig(
        &mut self,
        name: &str,
        x: &HExpr,
        param: Option<&HExpr>,
        ty: TypeId,
        loc: &Loc,
    ) -> Option<usize> {
        let root = self.d.sig_root(x);
        if let Some(o) = root
            && matches!(self.d.objects[o].kind, ObjKind::Param(ObjClass::Signal, _))
            && self.lookup_sig(self.inst, o).is_none()
        {
            self.err(
                loc,
                format!("'{} of a signal parameter is not supported yet", name),
            );
            return None;
        }
        let mark = self.imp_refs.len();
        let r = self.repr(x.ty, loc);
        let px = self
            .standalone(
                format!("{}|{:?}|{}|value", self.inst, loc, name),
                &r.sv(),
                |me| Some(me.ex(x)),
            )
            .unwrap_or_default();
        let delay = match param {
            Some(t) => self.ex(t),
            None => "64'sd0".into(),
        };
        let key = format!("{}|{}|{}", name, px, delay);
        if let Some(&r) = self.imp_keys.get(&key) {
            self.imp_refs.truncate(mark);
            return Some(r);
        }
        let attr = if matches!(name, "stable" | "delayed") {
            "event"
        } else {
            "active"
        };
        let trig = self.standalone(
            format!("{}|{:?}|{}|{}", self.inst, loc, name, attr),
            "bit",
            |me| me.sig_attr(x, attr),
        );
        let Some(trig) = trig else {
            self.err(
                loc,
                format!("'{} of this signal is not supported yet", name),
            );
            return None;
        };
        let deps: Vec<usize> = self.imp_refs.drain(mark..).collect();
        let kind = match name {
            "stable" => ImpKind::Stable,
            "quiet" => ImpKind::Quiet,
            "delayed" => ImpKind::Delayed,
            _ => ImpKind::Transaction,
        };
        let r = self.sigs.len();
        self.sigs.push(Sig {
            obj: root.unwrap_or(0),
            ty,
            inst: self.inst,
            init_expr: None,
            implicit: Some(self.imps.len()),
        });
        self.imps.push(Imp {
            kind,
            sig: r,
            trig,
            value: px,
            delay,
            deps,
        });
        self.imp_keys.insert(key, r);
        Some(r)
    }

    /// `x'driving` / `x'driving_value` (§16.2.4): of the current process's
    /// driver of the signal.
    pub(super) fn driving(&mut self, name: &str, x: &HExpr, loc: &Loc) -> String {
        let (Some(p), Some(s)) = (self.cur_proc, self.sig_of(x)) else {
            self.err(loc, format!("'{} is only supported in a process", name));
            return "0".into();
        };
        self.drv_checks.push((s, p, loc.clone()));
        if name == "driving" {
            return if self.sig_kind(s).is_some() {
                format!("vh_don{}_{}", s, p)
            } else {
                "1'b1".into()
            };
        }
        let saved = self.read_drv.replace((s, p));
        let v = self.ex(x);
        self.read_drv = saved;
        v
    }

    /// The kind of a guarded signal (§6.4.2.3).
    pub(super) fn sig_kind(&self, s: usize) -> Option<SignalKind> {
        let sig = &self.sigs[s];
        if sig.implicit.is_some() {
            return None;
        }
        self.d.sig_kinds.get(&sig.obj).copied()
    }

    /// A call of a procedure lowered per process (`Spec`): its signal
    /// parameters are bound to the actual signals, the other actuals are
    /// passed.
    pub(super) fn spec_call(
        &mut self,
        sub: SubId,
        args: &[HExpr],
        ind: usize,
        loc: &Loc,
    ) -> String {
        let pad = " ".repeat(ind);
        let info = self.d.subprograms[sub].clone();
        let Some(p) = self.cur_proc else {
            self.err(
                loc,
                format!(
                    "procedure '{}' waits, assigns signals or has signal parameters; calls outside a process are not supported yet",
                    info.name
                ),
            );
            return String::new();
        };
        // Procedure bodies are emitted during discovery. Keep their callers
        // on the general driver representation, including indirect writes.
        self.signal_procs.insert(p);
        let inst = if self.in_package(sub) { 0 } else { self.inst };
        let mut binds = Vec::new();
        let mut a = Vec::new();
        for (param, x) in info.params.iter().zip(args) {
            if matches!(
                self.d.objects[*param].kind,
                ObjKind::Param(ObjClass::Signal, _)
            ) {
                match self.actual_ref(self.inst, x) {
                    Some(r) => binds.push((*param, r)),
                    None => {
                        self.err(
                            &x.loc,
                            "the actual of a signal parameter must be a static signal name",
                        );
                        return String::new();
                    }
                }
            } else {
                a.extend(self.arg_values(*param, x));
            }
        }
        let key = format!("{}|{}|{}|{:?}", sub, inst, p, binds);
        let n = match self.spec_keys.get(&key) {
            Some(n) => *n,
            None => {
                let n = self.specs.len();
                self.specs.push(Spec {
                    sub,
                    inst,
                    proc: p,
                    binds,
                });
                self.spec_keys.insert(key, n);
                self.spec_todo.push(n);
                n
            }
        };
        format!("{}{}({});\n", pad, self.spec_name(n), a.join(", "))
    }

    fn spec_name(&self, n: usize) -> String {
        let s = self.specs[n].sub;
        let clean: String = self.d.subprograms[s]
            .name
            .chars()
            .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        format!("vh_f{}_{}_x{}", s, clean, n)
    }

    /// Lower procedure specialization `n`: a task when it waits.
    pub(super) fn spec_sv(&mut self, n: usize) {
        let sp = self.specs[n].clone();
        let info = self.d.subprograms[sp.sub].clone();
        let Some(body) = info.body.clone() else {
            return;
        };
        let loc = info.loc.clone().unwrap_or(Loc {
            file: 0,
            span: 0..0,
        });
        let saved_inst = std::mem::replace(&mut self.inst, sp.inst);
        let saved_proc = self.cur_proc.replace(sp.proc);
        let saved_temps = std::mem::take(&mut self.temps);
        let saved_ret = self.cur_ret.take();
        let mut saved_map = Vec::new();
        for (o, r) in &sp.binds {
            saved_map.push((*o, self.sig_map.insert((sp.inst, *o), r.clone())));
        }
        let mut params = Vec::new();
        for p in &info.params {
            if !matches!(self.d.objects[*p].kind, ObjKind::Param(ObjClass::Signal, _)) {
                params.extend(self.param_decls(*p, &loc));
            }
        }
        let mut locals = String::new();
        let mut inits = String::new();
        for l in &body.locals {
            let o = self.d.objects[*l].clone();
            let r = self.repr(o.ty, &o.loc);
            let _ = writeln!(locals, "    {} {};", r.sv(), self.obj_name(*l));
            let v = match &o.init {
                Some(i) => {
                    let target = HExpr {
                        kind: HExprKind::Obj(*l),
                        ty: o.ty,
                        loc: o.loc.clone(),
                    };
                    self.store_value_init(&target, i)
                }
                None => self.default_value(o.ty, &o.loc),
            };
            let flushed = self.flush_pre(4);
            inits.push_str(&flushed);
            let _ = writeln!(inits, "    {} = {};", self.obj_name(*l), v);
        }
        let stmts = self.stmts(&body.stmts, 4);
        let mut temps = String::new();
        for (n, t) in std::mem::take(&mut self.temps) {
            let _ = writeln!(temps, "    {} {};", t, n);
        }
        let (open, close) = if self.sub_waits(sp.sub) {
            ("task automatic", "endtask")
        } else {
            ("function automatic void", "endfunction")
        };
        let _ = write!(
            self.sub_items,
            "  {} {}({});\n{}{}{}{}  {}\n",
            open,
            self.spec_name(n),
            params.join(", "),
            locals,
            temps,
            inits,
            stmts,
            close
        );
        for (o, old) in saved_map {
            match old {
                Some(r) => {
                    self.sig_map.insert((sp.inst, o), r);
                }
                None => {
                    self.sig_map.remove(&(sp.inst, o));
                }
            }
        }
        self.temps = saved_temps;
        self.cur_proc = saved_proc;
        self.cur_ret = saved_ret;
        self.inst = saved_inst;
    }

    /// `x` with the signals it names read at their last values.
    fn ex_last(&mut self, x: &HExpr) -> String {
        let saved = std::mem::replace(&mut self.read_last, true);
        let v = self.ex(x);
        self.read_last = saved;
        v
    }

    // ---- waits and signal assignments -------------------------------------------

    /// `wait on S until C for T` (§10.2): suspend at a site sensitive to S
    /// with an optional deadline; resumed by the kernel on an event of S
    /// (then C must hold) or at the deadline.
    pub(super) fn wait(
        &mut self,
        on: &[HExpr],
        until: Option<&HExpr>,
        timeout: Option<&HExpr>,
        ind: usize,
        loc: &Loc,
    ) -> String {
        let pad = " ".repeat(ind);
        let Some(p) = self.cur_proc else {
            self.err(loc, "wait statements in subprograms are not supported yet");
            return String::new();
        };
        let conds = self.sensitivity(on);
        let site = self.sites[p].len();
        self.sites[p].push(Site { conds, source: None });
        let deadline = match timeout {
            Some(t) => {
                let tv = self.ex(t);
                format!("vh_deadline({})", tv)
            }
            None => "-64'sd1".into(),
        };
        let (pre, cond) = match until {
            Some(c) => self.condition(c, ind + 2),
            None => (String::new(), "1".into()),
        };
        let mut out = String::new();
        let _ = writeln!(out, "{}vh_dl[{}] = {};", pad, p, deadline);
        let _ = writeln!(out, "{}forever begin", pad);
        let _ = writeln!(
            out,
            "{}  vh_site[{p}] = {site}; vh_tmo[{p}] = vh_dl[{p}]; vh_go[{p}] = 0; wait (vh_go[{p}]);",
            pad,
            p = p,
            site = site
        );
        if pre.is_empty() {
            let _ = writeln!(out, "{}  if (vh_tmoh[{}] || ({})) break;", pad, p, cond);
        } else {
            // §10.2: the condition is evaluated at an event, not when the
            // timeout ends the wait, and so are its temporaries.
            let _ = writeln!(out, "{}  if (vh_tmoh[{}]) break;", pad, p);
            out.push_str(&pre);
            let _ = writeln!(out, "{}  if ({}) break;", pad, cond);
        }
        let _ = writeln!(out, "{}end", pad);
        out
    }

    /// An expression of SV type `sv_ty` that the kernel evaluates outside
    /// any statement: a sensitivity test, an implicit signal's trigger or
    /// value. When lowering it needs temporaries (the element of a nested
    /// array of records), they would be declared and computed before the
    /// next statement lowered, wherever that is; the expression is then a
    /// function computing them, emitted with the module's subprograms.
    /// `key` names the use (instance, location): the discovery pass over
    /// the processes lowers it too.
    fn standalone(
        &mut self,
        key: String,
        sv_ty: &str,
        f: impl FnOnce(&mut Self) -> Option<String>,
    ) -> Option<String> {
        let saved = std::mem::take(&mut self.pre_stmts);
        let v = f(self);
        let pre = std::mem::replace(&mut self.pre_stmts, saved);
        let v = v?;
        if pre.is_empty() {
            return Some(v);
        }
        if let Some(n) = self.standalone_fns.get(&key) {
            return Some(format!("{}()", n));
        }
        self.tmp += 1;
        let n = format!("vh_sa{}", self.tmp);
        let mut decls = String::new();
        let mut stmts = String::new();
        for (tn, tt, st) in pre {
            let _ = writeln!(decls, "    {} {};", tt, tn);
            for line in st.lines() {
                let _ = writeln!(stmts, "    {}", line);
            }
        }
        let _ = write!(
            self.lit_items,
            "  function automatic {} {}();\n{}{}    return {};\n  endfunction\n",
            sv_ty, n, decls, stmts, v
        );
        self.standalone_fns.insert(key, n.clone());
        Some(format!("{}()", n))
    }

    /// An edge-triggered process whose entire action is guarded by a scalar
    /// enable does no work while disabled. Keep the ordinary process body for
    /// initialization and enabled edges. Mixed-language processes also arrange
    /// an NBA handshake on wakeup, so leave their dispatch alone.
    fn clock_enable(&mut self, stmts: &[HStmt]) -> Option<String> {
        fn only_if(stmts: &[HStmt]) -> Option<&(HExpr, Vec<HStmt>)> {
            let [stmt] = stmts else { return None };
            let HStmtKind::If(arms, None) = &stmt.kind else { return None };
            let [arm] = arms.as_slice() else { return None };
            Some(arm)
        }

        let (edge, body) = only_if(stmts)?;
        let HExprKind::Call(id, args) = &edge.kind else { return None };
        let [clk] = args.as_slice() else { return None };
        self.whole_sig(clk)?;
        let sub = &self.d.subprograms[*id];
        if !matches!(sub.builtin, Some(Builtin::RisingEdge | Builtin::FallingEdge))
            && !sub.path.eq_ignore_ascii_case("ieee.std_logic_1164.rising_edge")
            && !sub.path.eq_ignore_ascii_case("ieee.std_logic_1164.falling_edge")
        {
            return None;
        }
        let (enable, _) = only_if(body)?;
        let HExprKind::Call(eq, operands) = &enable.kind else { return None };
        let [signal, literal] = operands.as_slice() else { return None };
        if !matches!(&self.d.subprograms[*eq].builtin, Some(Builtin::Op(op)) if op == "=")
            || !matches!(literal.kind, HExprKind::Lit(Value::Enum(_)))
            || self.whole_sig(signal).is_none()
        {
            return None;
        }
        Some(self.ex(enable))
    }

    /// The event conditions of a sensitivity list.
    pub(super) fn sensitivity(&mut self, on: &[HExpr]) -> Vec<String> {
        let mut conds = Vec::new();
        for s in on {
            let key = format!("{}|{:?}|event", self.inst, s.loc);
            match self.standalone(key, "bit", |me| me.sig_attr(s, "event")) {
                Some(c) => {
                    if !conds.contains(&c) {
                        conds.push(c);
                    }
                }
                None => self.err(&s.loc, "this sensitivity is not supported yet"),
            }
        }
        conds
    }

    /// The driver an assignment target updates.
    fn target(&mut self, t: &HExpr) -> Option<Target> {
        let (sig, path) = self.target_path(t)?;
        if path.is_empty() {
            return Some(Target::Whole(sig));
        }
        let cov = self.path_cov(self.sigs[sig].ty, &path);
        Some(Target::Path(sig, path, cov))
    }

    /// A coverage naming exactly one genuine scalar, not a collapsed
    /// packed composite leaf (§14.7.2).
    fn single_scalar_leaf(&self, s: usize, cov: &Cov) -> Option<super::leaves::PendingLeaf> {
        let Cov::Set(leaves) = cov else { return None };
        if leaves.len() != 1 { return None; }
        let global = *leaves.first()?;
        self.leaf_classes(self.sigs[s].ty)?.iter().enumerate().find_map(|(class, c)| {
            (global >= c.base && global < c.base + c.count && self.d.is_scalar(c.scalar))
                .then_some(super::leaves::PendingLeaf { class, local: global - c.base, global })
        })
    }

    /// Static target proof, separate from conservative driver coverage:
    /// a dynamic index in a one-element dimension also has singleton coverage.
    fn static_single_scalar_target(&mut self, s: usize, path: &[DSel], target: &HExpr) -> bool {
        // Require the emitted offset itself to be constant, not just its
        // conservative static coverage (which may ignore a runtime binding).
        path.iter().all(|sel| match sel {
            DSel::Field(_) => true,
            DSel::Elem(off, Some(k)) => off.parse::<i64>().ok() == Some(*k),
            DSel::Slice(off, _, Some((k, n))) => *n > 0 && off.parse::<i64>().ok() == Some(*k),
            _ => false,
        })
            && self.activity_name_in_bounds(target)
            && self.activity_path_in_bounds(self.sigs[s].ty, path)
            && self.single_scalar_leaf(s, &self.path_cov(self.sigs[s].ty, path)).is_some()
    }

    fn group_count(&self) -> usize {
        self.slot_groups.values().next_back()
            .or_else(|| self.delta_groups.values().next_back())
            .map_or(0, |g| g + 1)
    }

    /// projected waveform of this process's driver of s.
    pub(super) fn signal_assign(
        &mut self,
        target: &HExpr,
        delay: Option<&HDelay>,
        waves: &[HWave],
        ind: usize,
    ) -> String {
        let pad = " ".repeat(ind);
        let loc = target.loc.clone();
        let Some(p) = self.cur_proc else {
            self.err(
                &loc,
                "signal assignments in subprograms are not supported yet",
            );
            return String::new();
        };
        let Some(tg) = self.target(target) else {
            self.err(
                &loc,
                "an assignment to this part of a signal is not supported yet",
            );
            return String::new();
        };
        let (sig, path) = match tg {
            Target::Whole(s) => {
                self.add_driver(s, p, Cov::All, false);
                (s, None)
            }
            Target::Path(s, path, cov) => {
                self.add_driver(s, p, cov, true);
                (s, Some(path))
            }
        };
        if let Some(path) = &path
            && !self.non_singleton_slots.contains(&(sig, p))
            && !self.static_single_scalar_target(sig, path, target)
        {
            self.non_singleton_slots.insert((sig, p));
        }
        // §10.5.2: only a single default-inertial transaction with no written
        // delay can be represented by one pending value for every activation.
        // A later delayed, transport, null or multi-element waveform makes
        // this process's driver use projected transaction queues.
        if !matches!(delay, None | Some(HDelay::Inertial(None)))
            || !matches!(waves, [HWave { value: Some(_), after: None }])
        {
            self.queued_drivers.insert((sig, p));
        }
        // A driver of an out port starts with the port's default value
        // (§6.5.2, §14.7.2).
        if let HExprKind::Obj(o) = &target.kind
            && matches!(self.d.objects[*o].kind, ObjKind::Port(_))
            && self.d.objects[*o].init.is_some()
            && let Some(dr) = self.drivers.get_mut(&(sig, p))
        {
            dr.init.get_or_insert((*o, self.inst));
        }
        let mut out = String::new();
        // Shared leaf lists are drained only at their owner's position.
        // A null slice may set the flag without adding any transactions.
        if let Some(g) = self.slot_groups.get(&(sig, self.slot_owner(sig, p))) {
            let _ = writeln!(out, "{pad}vh_dirty{g} = 1;");
        }
        let transport = matches!(delay, Some(HDelay::Transport));
        let reject = match delay {
            Some(HDelay::Inertial(Some(r))) => Some(self.ex(r)),
            _ => None,
        };
        let guarded = self.sig_kind(sig).is_some();
        let moving = self.moving_slice(target);
        for (i, w) in waves.iter().enumerate() {
            let t = match &w.after {
                Some(a) => self.ex(a),
                None => "64'sd0".into(),
            };
            let (val, nl) = match &w.value {
                Some(v) => match moving {
                    Some((w, n)) => (self.moving_value(v, w, n), ", 0"),
                    None => (self.store_value(target, v), ", 0"),
                },
                // A null transaction (§10.5.2.2): turns the driver off.
                None if path.is_none() => (format!("vh_dv{}_{}", sig, p), ", 1"),
                None => {
                    self.err(
                        &loc,
                        "null transactions to part of a signal are not supported yet",
                    );
                    continue;
                }
            };
            let nl = if guarded { nl } else { "" };
            // The first element of an inertial assignment rejects pulses
            // shorter than the reject limit (default: its delay).
            let (mode, rej) = if i == 0 && !transport {
                (1, reject.clone().unwrap_or_else(|| t.clone()))
            } else {
                (if i == 0 { 0 } else { 2 }, "64'sd0".into())
            };
            match &path {
                None if self.pending_drivers.contains(&(sig, p)) => {
                    let mark = self.delta_groups.get(&sig)
                        .map(|g| format!(" vh_dirty{g} = 1;")).unwrap_or_default();
                    let _ = writeln!(
                        out,
                        "{pad}vh_pv{s}_{p} = {v}; vh_pend{s}_{p} = 1; vh_delta_pending = 1;{mark}",
                        pad = pad,
                        s = sig,
                        p = p,
                        v = val
                    );
                }
                // A whole zero-delay assignment to a driver assigned by
                // parts too: pending values leaf by leaf (compiled), not the
                // whole-value function's queued transactions.
                None if t == "64'sd0"
                    && mode == 1
                    && !guarded
                    && self.drivers.get(&(sig, p)).is_some_and(|d| d.slots) =>
                {
                    let vt = self.erepr(target).sv();
                    let tmp = format!("vh_tv{}", self.tmp);
                    self.tmp += 1;
                    self.temps.push((tmp.clone(), vt));
                    let _ = writeln!(out, "{}{} = {};", pad, tmp, val);
                    let code = self.drive_path(sig, p, &[], target.ty, &tmp, (&t, &rej, mode), ind);
                    out.push_str(&code);
                }
                None if t == "64'sd0" && self.fast_driver(sig, p) => {
                    let _ = writeln!(
                        out,
                        "{pad}if (vh_qn{s}_{p} == 0) begin vh_pv{s}_{p} = {v}; vh_pend{s}_{p} = 1; end else vh_drv_{s}_{p}({v}, 64'sd0, {rej}, {mode});",
                        pad = pad,
                        s = sig,
                        p = p,
                        v = val,
                        rej = rej,
                        mode = mode
                    );
                }
                None => {
                    let _ = writeln!(
                        out,
                        "{}vh_drv_{}_{}({}, {}, {}, {}{});",
                        pad, sig, p, val, t, rej, mode, nl
                    );
                }
                Some(path) => {
                    // The value once, then a transaction per scalar leaf.
                    let vt = match moving {
                        Some((w, n)) => Repr::Pk(w, n).sv(),
                        None => self.erepr(target).sv(),
                    };
                    let tmp = format!("vh_tv{}", self.tmp);
                    self.tmp += 1;
                    self.temps.push((tmp.clone(), vt.clone()));
                    let _ = writeln!(out, "{}{} = {};", pad, tmp, val);
                    if moving.is_some()
                        && let HExprKind::Slice(b, _) = &target.kind
                    {
                        // Packed: the storage of the array it is part of.
                        let st = self.storage_type(b);
                        let path = self.moving_path(path, &pad, &mut out);
                        out.push_str(&self.drive_path(sig, p, &path, st, &tmp, (&t, &rej, mode), ind));
                        continue;
                    }
                    if let Some(DSel::Slice(_, n, _)) = path.last()
                        && !vt.starts_with("bit [")
                    {
                        let (f, line, _) = self.file_line(&loc);
                        let _ = writeln!(
                            out,
                            "{}if ({}.d.size() != {}) vh_fatal($sformatf(\"bound check failure at %s:%0d\", {}, {}));",
                            pad,
                            tmp,
                            n,
                            sv_string(&f),
                            line
                        );
                    }
                    let m = mode.to_string();
                    let st = self.storage_type(target);
                    let code = self.drive_path(sig, p, path, st, &tmp, (&t, &rej, mode), ind);
                    let _ = m;
                    out.push_str(&code);
                }
            }
        }
        out
    }

    /// `s <= force v` / `s <= release` (§10.5.2.1): a request applied in
    /// the next simulation cycle (§14.7.3.1); a forced signal keeps the
    /// forced value whatever its drivers do, a released one takes their
    /// value again. A port shares its actual's signal, so the force modes
    /// `in` and `out` act alike.
    pub(super) fn force(&mut self, target: &HExpr, value: Option<&HExpr>, ind: usize) -> String {
        let pad = " ".repeat(ind);
        let Some(s) = self.whole_sig(target) else {
            self.err(&target.loc, "forcing part of a signal is not supported yet");
            return String::new();
        };
        self.forced.insert(s);
        match value {
            Some(v) => {
                let x = self.store_value(target, v);
                format!(
                    "{pad}vh_s{s}_fnv = {x}; vh_s{s}_freq = 1; vh_s{s}_rreq = 0; vh_delta_pending = 1;\n",
                    pad = pad,
                    s = s,
                    x = x
                )
            }
            None => format!(
                "{pad}vh_s{s}_rreq = 1; vh_s{s}_freq = 0; vh_delta_pending = 1;\n",
                pad = pad,
                s = s
            ),
        }
    }

    pub(super) fn add_driver(&mut self, s: usize, p: usize, cov: Cov, slots: bool) {
        match self.drivers.get_mut(&(s, p)) {
            Some(d) => {
                d.cov.add(cov);
                d.slots |= slots;
            }
            None => {
                self.drivers.insert(
                    (s, p),
                    Driver {
                        cov,
                        slots,
                        init: None,
                    },
                );
            }
        }
    }

    // ---- the module -------------------------------------------------------------

    /// The resolution function of a signal's subtype: of the signal itself
    /// (`false`) or of each element (`true`).
    pub(super) fn resolution(&self, t: TypeId) -> Option<(SubId, bool)> {
        let mut cur = t;
        loop {
            match &self.d.types[cur].kind {
                TypeKind::Subtype {
                    resolution: Some(f),
                    ..
                } => return Some((*f, false)),
                TypeKind::Subtype { base, .. } => cur = *base,
                _ => break,
            }
        }
        if self.ndims(t) == 1
            && let Some(e) = self.d.element_subtype(t)
            && let Some((f, false)) = self.resolution(e)
        {
            return Some((f, true));
        }
        None
    }

    /// The objects an instance declares, in elaboration order: generics,
    /// constants, process variables.
    fn inst_objects(&self, inst: usize) -> Vec<ObjId> {
        let a = &self.d.archs[self.insts[inst].arch];
        let mut v: Vec<ObjId> = a.generics.clone();
        v.extend(a.constants.iter().copied());
        v
    }

    pub(super) fn module(&mut self, top: usize) -> String {
        let d = self.d;
        let arch = &d.archs[top];
        let _phase = crate::oom_trace::scope(
            "vhdl.lower.elaborate",
            d.files.get(arch.loc.file).map_or("", |file| file.path.as_str()),
            &arch.entity,
            &arch.entity,
        );
        self.elaborate(top);
        self.trace_lowering("vhdl.lower.processes");
        // A root instantiated from SV: its ports.
        let ports = if self.boundary.is_some() {
            self.boundary_ports(top)
        } else {
            String::new()
        };
        // GUARD signals of guarded blocks (§11.2): implicit signals.
        for si in 0..self.sigs.len() {
            if let Some(e) = d.guards.get(&self.sigs[si].obj) {
                self.sigs[si].implicit = Some(self.imps.len());
                self.imps.push(Imp {
                    kind: ImpKind::Guard(e.clone(), self.sigs[si].inst),
                    sig: si,
                    trig: String::new(),
                    value: String::new(),
                    delay: String::new(),
                    deps: Vec::new(),
                });
            }
        }
        let nprocs = self.procs.len();
        self.sites = (0..nprocs).map(|_| Vec::new()).collect();
        let mut elab = String::new();
        let mut decls = String::new();
        // Package objects (analysis order).
        let mut pkg_objs: Vec<ObjId> = Vec::new();
        for (p, _) in d.packages.values() {
            pkg_objs.extend(p.objects.iter().copied());
        }
        pkg_objs.sort();
        // A deferred constant is listed by its package and its body.
        pkg_objs.dedup();
        self.pkg_objs = pkg_objs.iter().copied().collect();
        self.temps.clear();
        let mut objs: Vec<(usize, ObjId)> = pkg_objs
            .iter()
            .filter(|o| !matches!(d.objects[**o].kind, ObjKind::Signal))
            .map(|o| (GLOBAL, *o))
            .collect();
        for i in 0..self.insts.len() {
            for o in self.inst_objects(i) {
                objs.push((i, o));
            }
        }
        for (inst, ai, pi) in self.procs.clone() {
            for o in &d.archs[ai].processes[pi].locals {
                objs.push((inst, *o));
            }
        }
        for (inst, o) in objs {
            let info = d.objects[o].clone();
            self.inst = if inst == GLOBAL { 0 } else { inst };
            let r = self.repr(info.ty, &info.loc);
            let name = self.obj_name(o);
            // A constant with a static scalar or packed value: a parameter,
            // which compiled code folds instead of reading a variable.
            let param_able = match (&r, &info.static_val) {
                (Repr::Pk(..), Some(Value::Array(_))) => true,
                (Repr::Arr(..) | Repr::Rec(_) | Repr::Pk(..), _) => false,
                (_, Some(Value::Array(_) | Value::Record(_) | Value::Null)) => false,
                (_, Some(_)) => true,
                _ => false,
            };
            if info.kind == ObjKind::Constant && param_able {
                let v = info.static_val.clone().unwrap();
                let lit = self.value(&v, info.ty, &info.loc);
                let _ = writeln!(decls, "  localparam {} {} = {};", r.sv(), name, lit);
                continue;
            }
            let _ = writeln!(decls, "  {} {};", r.sv(), name);
            // A sequential block's object: initialised when the block runs.
            if d.block_objs.contains(&o) {
                continue;
            }
            // A generic: the instance's actual, else its default.
            let init = match info.kind {
                ObjKind::Generic => match self.insts[self.inst].generics.get(&o).cloned() {
                    Some((e, pinst)) => Some((e, pinst)),
                    None => info.init.clone().map(|e| (e, self.inst)),
                },
                _ => info.init.clone().map(|e| (e, self.inst)),
            };
            let v = match init {
                Some((i, ctx)) => {
                    let target = HExpr {
                        kind: HExprKind::Obj(o),
                        ty: info.ty,
                        loc: info.loc.clone(),
                    };
                    let saved = std::mem::replace(&mut self.inst, ctx);
                    let v = self.store_value_init(&target, &i);
                    self.inst = saved;
                    v
                }
                None => self.default_value(info.ty, &info.loc),
            };
            let flushed = self.flush_pre(4);
            elab.push_str(&flushed);
            let _ = writeln!(elab, "    {} = {};", name, v);
            if matches!(info.kind, ObjKind::File) {
                let open = self.file_decl_open(o, 4);
                elab.push_str(&open);
            }
        }
        // Signals.
        let sigs = self.sigs.clone();
        let mut activity_init_offsets = Vec::with_capacity(sigs.len());
        for (si, s) in sigs.iter().enumerate() {
            let info = d.objects[s.obj].clone();
            self.inst = if s.inst == GLOBAL { 0 } else { s.inst };
            let r = self.repr(s.ty, &info.loc);
            let _ = writeln!(
                decls,
                "  {t} vh_s{s}, vh_s{s}_last;",
                s = si,
                t = r.sv()
            );
            let target = HExpr {
                kind: HExprKind::Obj(s.obj),
                ty: s.ty,
                loc: info.loc.clone(),
            };
            let init = match &s.init_expr {
                Some((e, ctx)) => Some((e.clone(), *ctx)),
                None => info.init.clone().map(|e| (e, self.inst)),
            };
            let v = match init {
                Some((i, ctx)) => {
                    let saved = std::mem::replace(&mut self.inst, ctx);
                    let v = self.store_value_init(&target, &i);
                    self.inst = saved;
                    v
                }
                None => self.default_value(s.ty, &info.loc),
            };
            let flushed = self.flush_pre(4);
            elab.push_str(&flushed);
            let _ = writeln!(
                elab,
                "    vh_s{s} = {v};\n    vh_s{s}_last = vh_s{s};{event_time}",
                s = si,
                v = v,
                event_time = self.write_event_time(si, "-64'sd9223372036854775807")
            );
            activity_init_offsets.push(elab.len());
        }
        // The flags and timestamps have identical scalar types across signals.
        // Bound each declaration so even large designs parse in small items.
        for first in (0..sigs.len()).step_by(128) {
            let end = (first + 128).min(sigs.len());
            let _ = write!(decls, "  bit vh_s{first}_ev, vh_s{first}_act");
            for s in first + 1..end {
                let _ = write!(decls, ", vh_s{s}_ev, vh_s{s}_act");
            }
            if self.d.uses_last_event {
                let _ = write!(decls, ";\n  longint vh_s{first}_lev");
                for s in first + 1..end {
                    let _ = write!(decls, ", vh_s{s}_lev");
                }
            }
            decls.push_str(";\n");
        }
        // Temporaries scoped to the one-time initialization block.
        let mut elab_temps = String::new();
        for (n, t) in std::mem::take(&mut self.temps) {
            let _ = writeln!(elab_temps, "    {} {};", t, n);
        }
        // Processes.
        let mut procs = String::new();
        // A process with a sensitivity list cannot wait (§11.3): it is a
        // function the kernel calls.
        self.fprocs = self
            .procs
            .iter()
            .enumerate()
            .filter(|(_, (_, ai, pi))| {
                let p = &d.archs[*ai].processes[*pi];
                p.sens.is_some() && !p.postponed
            })
            .map(|(gp, _)| gp)
            .collect();
        // A discovery pass over the process bodies: the drivers (and
        // whether one assigns parts, which decides its form) must be known
        // before an assignment is emitted.
        let nerr = self.errors.len();
        for (gp, (inst, ai, pi)) in self.procs.clone().into_iter().enumerate() {
            let p = d.archs[ai].processes[pi].clone();
            self.inst = inst;
            self.cur_proc = Some(gp);
            self.temps.clear();
            let _ = self.stmts(&p.stmts, 4);
            self.pre_stmts.clear();
        }
        self.sites = (0..nprocs).map(|_| Vec::new()).collect();
        self.drv_checks.clear();
        self.errors.truncate(nerr);
        // Discover transitive procedure writes before selecting a compact
        // driver form. Keep their emitted wait sites and diagnostics: these
        // bodies are not regenerated by the process-emission pass below.
        self.lower_subprograms();
        self.pending_drivers = self
            .drivers
            .iter()
            .filter_map(|(&(s, p), driver)| {
                (self.fast_driver(s, p)
                    && driver.cov == Cov::All
                    && !self.queued_drivers.contains(&(s, p))
                    && !self.signal_procs.contains(&p)
                    && !self.forced.contains(&s))
                .then_some((s, p))
            })
            .collect();
        self.pending_slot_drivers = self
            .drivers
            .iter()
            .filter_map(|(&(s, p), driver)| {
                (p < PSEUDO
                    && driver.slots
                    && self.leaf_classes(self.sigs[s].ty).is_some()
                    && self.sig_kind(s).is_none()
                    && !self.queued_drivers.contains(&(s, p))
                    && !self.signal_procs.contains(&p)
                    && !self.forced.contains(&s))
                .then_some((s, p))
            })
            .collect();
        self.singleton_slot_drivers = self.pending_slot_drivers.iter().filter_map(|&(s, p)| {
            if self.non_singleton_slots.contains(&(s, p)) { return None; }
            let single = self.single_scalar_leaf(s, &self.drivers.get(&(s, p))?.cov)?;
            Some(((s, p), single))
        }).collect();
        self.shared_slots = self.select_shared_slots();
        // Each write to one of these drivers marks exactly one group. Neither
        // a port link nor a second driver can activate the signal behind its
        // back. Group numbers follow signal order, including across instances.
        const GROUP: usize = 16;
        let linked: BTreeSet<_> = self.links.iter().map(|l| l.target.sig).collect();
        let eligible = self.pending_drivers.iter().map(|&(s, _)| s).filter(|&s| {
            !linked.contains(&s) && !self.inouts.contains_key(&s)
                && self.simple_sig(s, &self.sig_drivers(s))
        }).collect::<Vec<_>>();
        if eligible.len() >= 2 * GROUP {
            self.delta_groups = eligible.into_iter().enumerate().map(|(i, s)| (s, i / GROUP)).collect();
        }
        // Unconditional polling of large composite signals is expensive.
        // Only pending-only drives can rely on a mark from signal_assign.
        let owners: Vec<_> = self.pending_slot_drivers.iter().copied()
            .filter(|&(s, p)| self.slot_owner(s, p) == p)
            .collect();
        if owners.len() >= GROUP {
            let first = self.delta_groups.len().div_ceil(GROUP);
            self.slot_groups = owners.into_iter().enumerate()
                .map(|(i, key)| (key, first + i / GROUP))
                .collect();
        }
        for (gp, (inst, ai, pi)) in self.procs.clone().into_iter().enumerate() {
            let p = d.archs[ai].processes[pi].clone();
            self.inst = inst;
            self.cur_proc = Some(gp);
            self.temps.clear();
            self.proc_slow = false;
            let func = self.fprocs.contains(&gp);
            let body = self.stmts(&p.stmts, if func { 4 } else { 6 });
            let mut implicit = String::new();
            if let Some(sens) = &p.sens {
                let mut conds = self.sensitivity(sens);
                if func && !p.postponed && !self.has_boundary() && !conds.is_empty()
                    && let Some(enable) = self.clock_enable(&p.stmts)
                {
                    conds = vec![format!("({}) && ({enable})", conds.join(" || "))];
                }
                let site = self.sites[gp].len();
                let source = match sens.as_slice() {
                    [x] if func && !p.postponed => self.sig_of(x),
                    _ => None,
                };
                self.sites[gp].push(Site { conds, source });
                let _ = writeln!(
                    implicit,
                    "      vh_site[{p}] = {site}; vh_tmo[{p}] = -64'sd1; vh_go[{p}] = 0; wait (vh_go[{p}]);",
                    p = gp,
                    site = site
                );
            }
            let mut temps = String::new();
            let mut slow = self.proc_slow;
            for (n, t) in std::mem::take(&mut self.temps) {
                // A temporary of a struct type: the body copies structs.
                if t.starts_with("vh_") {
                    slow = true;
                }
                let _ = writeln!(temps, "    {} {};", t, n);
            }
            let label = if p.label.is_empty() {
                format!("p{}", pi)
            } else {
                sv_ident(&p.label)
            };
            if func {
                let clk = if self.has_boundary() && self.clocked.contains(&gp) {
                    "    vh_clkd = 1;\n"
                } else {
                    ""
                };
                let body = format!("{}{}", clk, body);
                {
                    let _ = write!(
                        procs,
                        "  // process {label}\n  function automatic void vh_run{gp}();\n{temps}{body}  endfunction\n",
                        label = label,
                        gp = gp,
                        temps = temps,
                        body = body
                    );
                }
                // §11.3, §14.7.5: the helper already owns this process's
                // body and temporaries. Reuse it for the cycle scan as for
                // initialization, retaining the old inline size estimate
                // so a short call does not create an oversized VM block.
                let inline_lines = if slow { 1 } else { body.lines().count() };
                self.fproc_bodies
                    .push((gp, inline_lines, format!("    vh_run{}();\n", gp)));
                continue;
            }
            let _ = write!(
                procs,
                "  // process {label}\n  initial begin : vh_p{gp}_{label}\n{temps}    wait (vh_go[{gp}]);\n    forever begin\n{body}{implicit}    end\n  end\n",
                label = label,
                gp = gp,
                temps = temps,
                body = body,
                implicit = implicit
            );
        }
        self.cur_proc = None;
        self.inst = 0;
        let mut lnk = String::new();
        for n in 0..self.links.len() {
            let f = self.link_sv(n);
            lnk.push_str(&f);
        }
        let mut imp_fns = String::new();
        for n in 0..self.imps.len() {
            if matches!(self.imps[n].kind, ImpKind::Guard(..)) {
                let f = self.guard_sv(n);
                imp_fns.push_str(&f);
            }
        }
        // Subprograms the design calls (transitively), and the procedures
        // lowered per process.
        self.lower_subprograms();
        // Drivers and signal updates (their resolution functions are
        // lowered with the subprograms).
        self.temps.clear();
        self.trace_lowering("vhdl.lower.drivers");
        let part_activity_count = self.part_activity.len();
        let drv = self.drivers_sv(&mut elab);
        // Temporaries of drivers' initial values (port defaults).
        for (n, t) in std::mem::take(&mut self.temps) {
            let _ = writeln!(elab_temps, "    {} {};", t, n);
        }
        self.trace_lowering("vhdl.lower.updates");
        let (upd, upd_sigs) = self.updates_sv();
        self.lower_subprograms();
        for n in 0..self.imps.len() {
            if !matches!(self.imps[n].kind, ImpKind::Guard(..)) {
                let f = self.imp_sv(n, &mut decls);
                imp_fns.push_str(&f);
            }
        }
        // 'driving and 'driving_value need a driver of the process.
        for (s, p, loc) in std::mem::take(&mut self.drv_checks) {
            if !self.drivers.contains_key(&(s, p)) {
                let name = self.d.objects[self.sigs[s].obj].name.clone();
                self.err(
                    &loc,
                    format!("the process has no driver of signal '{}'", name),
                );
            }
        }
        // Forced signals: the force state and pending requests.
        for s in self.forced.clone() {
            let sig = self.sigs[s].clone();
            let loc = self.d.objects[sig.obj].loc.clone();
            let t = self.repr(sig.ty, &loc).sv();
            let _ = writeln!(
                decls,
                "  bit vh_s{s}_frc, vh_s{s}_freq, vh_s{s}_rreq; {t} vh_s{s}_fnv;",
                s = s,
                t = t
            );
        }
        for (n, a) in self.part_activity.clone().into_iter().enumerate() {
            // Driver helpers already contain their activity marks. A late
            // dependency must not silently read a flag they never update.
            if n >= part_activity_count {
                self.err(&a.loc, "activity of this signal part was discovered after driver emission");
            }
            if self.forced.contains(&a.sig) || self.links.iter().any(|l| l.target.sig == a.sig) {
                self.err(&a.loc, "activity of a forced or converted signal part is not supported yet");
            }
            let _ = writeln!(decls, "  bit vh_pa{n}; longint vh_pa{n}_last;");
            let _ = writeln!(elab, "    vh_pa{n} = 0; vh_pa{n}_last = -64'sd9223372036854775807;");
        }
        self.trace_lowering("vhdl.lower.kernel");
        // Sensitivity-list functions never suspend and need no scheduler slots.
        // Keep absolute process IDs so dispatch and source order stay identical.
        let mut waiters = (0..nprocs).filter(|p| !self.fprocs.contains(p));
        let waiter_bounds = waiters
            .next()
            .map(|first| (first, waiters.next_back().unwrap_or(first)));
        let (kernel, init_offset) = self.kernel(&upd_sigs, waiter_bounds);

        // Assemble.
        let mut logic_defs = String::new();
        for name in self.logic_arrs.clone() {
            let er = self.arr_elem_sv(&name);
            logic_defs.push_str(
                &super::runtime::LOGIC_TEMPLATE
                    .replace("ARR", &name)
                    .replace("ELEM", &er),
            );
        }
        let arch = &d.archs[top];
        let mut m = String::new();
        match self.boundary.clone() {
            Some(name) => {
                let _ = writeln!(m, "module {}({});", name, ports);
            }
            None => {
                let _ = writeln!(m, "module {};", sv_ident(&arch.entity));
            }
        }
        let _ = writeln!(m, "  timeunit 1fs; timeprecision 1fs;");
        let _ = writeln!(
            m,
            "  localparam int VH_STOP_LEVEL = {};\n  localparam int VH_IEEE_ASSERTS = {};",
            self.opts.assert_level, self.opts.ieee_asserts
        );
        // The kernel's state, declared before every function that reads it
        // (IEEE 1800 §6.5: a variable is declared before its use).
        let _ = writeln!(m, "  bit vh_tick, vh_tock;\n  int vh_from, vh_r;\n  longint vh_nxt;\n  // The current time, published by the kernel thread: `$time` in the\n  // cycle block would be an expression the simulator interprets.\n  longint vh_now;");
        for g in 0..self.group_count() {
            let _ = writeln!(m, "  bit vh_dirty{g}, vh_live{g};");
        }
        m.push_str(super::runtime::COMMON);
        // The STRING heap (TEXTIO lines).
        if self.textio {
            let st = self.d.std.string;
            let acc = self
                .d
                .types
                .iter()
                .position(|t| matches!(t.kind, TypeKind::Access(x) if self.d.base(x) == st));
            if let Some(a) = acc {
                let loc = self.d.objects[0].loc.clone();
                self.heap(a, &loc);
            }
        }
        // The boundary's conversions create the structs they use: before
        // the type definitions are copied out.
        let bnd = self.boundary_sv();
        m.push_str(&self.type_defs);
        m.push_str(&self.heap_defs);
        m.push_str(&self.prot_defs);
        m.push_str(&logic_defs);
        m.push_str(super::runtime::MATCHING);
        m.push_str(
            "  function automatic vh_a_u8 vh_str(string s);\n    byte unsigned t[];\n    t = new[s.len()];\n    for (int i = 0; i < s.len(); i++) t[i] = s.getc(i);\n    return vh_a_u8_from(1, 0, t);\n  endfunction\n  function automatic string vh_sv(vh_a_u8 a);\n    string s;\n    s = \"\";\n    for (int i = 0; i < a.d.size(); i++) s = {s, string'(a.d[i])};\n    return s;\n  endfunction\n  // A BIT_VECTOR in digits of w bits (§5.3.2.4), padded with zeros on the left.\n  function automatic vh_a_u8 vh_bvstr(vh_a_u8 v, int w);\n    byte unsigned t[];\n    longint n, nd, x, k;\n    n = v.d.size();\n    nd = (n + w - 1) / w;\n    t = new[nd];\n    for (longint i = 0; i < nd; i++) begin\n      x = 0;\n      for (int j = 0; j < w; j++) begin\n        k = i * w + j - (nd * w - n);\n        x = x * 2 + (k >= 0 ? v.d[k] : 0);\n      end\n      t[i] = x < 10 ? 48 + x : 55 + x;\n    end\n    return vh_a_u8_from(1, 0, t);\n  endfunction\n  function automatic longint vh_deadline(longint t);\n    if (t < 0) return -64'sd1;\n    if (t > 64'sd9223372036854775807 - longint'($time)) return -64'sd1;\n    return longint'($time) + t;\n  endfunction\n",
        );
        // Keep one legal dummy element when no process can enter a wait.
        let (first, last) = waiter_bounds.unwrap_or((0, 0));
        let _ = writeln!(
            m,
            "  bit vh_go [{first}:{last}];\n  bit vh_pres [{first}:{last}];\n  bit vh_post [{first}:{last}];\n  bit vh_tmoh [{first}:{last}];\n  longint vh_tmo [{first}:{last}];\n  longint vh_dl [{first}:{last}];\n  int vh_site [{first}:{last}];\n  bit vh_stop, vh_delta_pending;"
        );
        m.push_str(&self.tx_defs);
        let files = self.files_sv();
        m.push_str(&files);
        // The wires of SV modules' outputs, which the boundary samples, then
        // the boundary (its variables are the modules' inputs), then the
        // module instances.
        m.push_str(&self.sv_wires);
        m.push_str(&bnd);
        m.push_str(&self.sv_items);
        for &sig in self.need_lact.range(..activity_init_offsets.len()) {
            let _ = writeln!(m, "  longint vh_s{sig}_lact;");
        }
        m.push_str(&decls);
        m.push_str(&self.lit_items);
        let tio = self.textio_sv();
        m.push_str(&tio);
        m.push_str(&drv);
        m.push_str(&upd);
        m.push_str(&self.sub_items);
        m.push_str(&lnk);
        m.push_str(&imp_fns);
        // Clocked processes assign vh_clkd from functions emitted above the
        // kernel, so the flag has to be declared first.
        if self.has_boundary() {
            m.push_str("  bit vh_clkd;\n");
        }
        m.push_str(&procs);
        // Emit initialization at its only execution site. A separate function
        // would keep a second, private runtime copy of every initializer.
        let (before_init, after_init) = kernel.split_at(init_offset);
        m.push_str(before_init);
        let _ = write!(
            m,
            "    begin\n{}    for (int p = {first}; p <= {last}; p++) vh_tmo[p] = -64'sd1;\n",
            elab_temps
        );
        // Reads of 'last_active can be discovered in later process bodies.
        // Insert each observed signal's initializer at its original position
        // so subsequent declaration initializers see the initialized timestamp.
        let mut start = 0;
        for &sig in self.need_lact.range(..activity_init_offsets.len()) {
            let end = activity_init_offsets[sig];
            m.push_str(&elab[start..end]);
            let _ = writeln!(m, "    vh_s{sig}_lact = -64'sd9223372036854775807;");
            start = end;
        }
        m.push_str(&elab[start..]);
        m.push_str("    end\n");
        m.push_str(after_init);
        m.push_str("endmodule\n");
        crate::oom_trace::checkpoint(
            "vhdl.lower.assembled",
            &[("generated_sv_bytes", m.len()), ("drivers", self.drivers.len())],
        );
        m
    }

    /// O(1) table sizes identify the active lowering stage without an AST
    /// census or retaining per-instance diagnostic history.
    fn trace_lowering(&self, phase: &str) {
        if crate::oom_trace::enabled() {
            crate::oom_trace::checkpoint(phase, &[
                ("instances", self.insts.len()),
                ("signals", self.sigs.len()),
                ("processes", self.procs.len()),
                ("drivers", self.drivers.len()),
                ("pending_drivers", self.pending_drivers.len()),
                ("pending_slot_drivers", self.pending_slot_drivers.len()),
                ("singleton_slot_drivers", self.singleton_slot_drivers.len()),
                ("links", self.links.len()),
                ("subprogram_bytes", self.sub_items.len()),
            ]);
        }
    }

    fn lower_subprograms(&mut self) {
        loop {
            if let Some(n) = self.spec_todo.pop() {
                self.spec_sv(n);
                continue;
            }
            if let Some(k) = self.pspec_todo.pop() {
                let (s, inst) = (self.pspecs[k].sub, self.pspecs[k].inst);
                let saved = std::mem::replace(&mut self.inst, inst);
                self.subprogram_with(s, Some(k));
                self.inst = saved;
                continue;
            }
            let Some((s, inst)) = self.subs_todo.pop() else {
                break;
            };
            if self.subs_done.insert((s, inst)) {
                let saved = std::mem::replace(&mut self.inst, inst);
                self.subprogram(s);
                self.inst = saved;
            }
        }
    }

    /// The update function of GUARD (implicit signal `n`, §11.2): the
    /// guard expression, recomputed in every cycle.
    fn guard_sv(&mut self, n: usize) -> String {
        let ImpKind::Guard(e, inst) = self.imps[n].kind.clone() else {
            return String::new();
        };
        let r = self.imps[n].sig;
        let saved = std::mem::replace(&mut self.inst, inst);
        let saved_proc = self.cur_proc.take();
        self.temps.clear();
        let mark = self.imp_refs.len();
        let v = self.ex(&e);
        let deps: Vec<usize> = self.imp_refs.drain(mark..).filter(|&x| x != r).collect();
        self.imps[n].deps = deps;
        let pre = self.flush_pre(4);
        let mut temps = String::new();
        for (name, t) in std::mem::take(&mut self.temps) {
            let _ = writeln!(temps, "    {} {};", t, name);
        }
        self.inst = saved;
        self.cur_proc = saved_proc;
        let t = self.repr(e.ty, &e.loc).sv();
        format!(
            "  function automatic void vh_imp{n}(bit init);\n    {t} nv;\n{temps}{pre}    nv = {v};\n    if (init) begin vh_s{r} = nv; vh_s{r}_last = nv; end\n    else if (nv != vh_s{r}) begin vh_s{r}_last = vh_s{r}; vh_s{r} = nv; vh_s{r}_ev = 1; vh_s{r}_act = 1;{event_time} end\n  endfunction\n",
            n = n,
            t = t,
            temps = temps,
            pre = pre,
            v = v,
            event_time = self.write_event_time(r, "$time"),
            r = r
        )
    }

    /// The declarations (into `decls`) and the update function of
    /// implicit signal `n` (§16.2.4): `'stable(T)`/`'quiet(T)` turn FALSE
    /// in the cycle of an event/activity of the prefix and TRUE T later;
    /// `'delayed(T)` follows the prefix's events T later (transport);
    /// `'transaction` toggles in each cycle the prefix is active.
    fn imp_sv(&mut self, n: usize, decls: &mut String) -> String {
        let im = self.imps[n].clone();
        let r = im.sig;
        let sig = self.sigs[r].clone();
        let loc = self.d.objects[sig.obj].loc.clone();
        let rp = self.repr(sig.ty, &loc);
        let t = rp.sv();
        let _ = writeln!(
            decls,
            "  {t} vh_s{r};\n  bit vh_s{r}_ev, vh_s{r}_act; {t} vh_s{r}_last; longint vh_s{r}_lact;",
            t = t,
            r = r
        );
        if self.d.uses_last_event {
            let _ = writeln!(decls, "  longint vh_s{r}_lev;");
        }
        let init_common = format!(
            "vh_s{r}_last = vh_s{r}; vh_s{r}_lact = -64'sd9223372036854775807;{event_time}",
            event_time = self.write_event_time(r, "-64'sd9223372036854775807"),
            r = r
        );
        let ev = format!(
            "    if (!{}) begin vh_s{r}_last = o; vh_s{r}_ev = 1;{event_time} end\n",
            self.eq_expr(&rp, &format!("vh_s{}", r), "o"),
            event_time = self.write_event_time(r, "$time"),
            r = r
        );
        match im.kind {
            ImpKind::Stable | ImpKind::Quiet => {
                let _ = writeln!(decls, "  longint vh_s{}_due;", r);
                format!(
                    "  function automatic void vh_imp{n}(bit init);\n    {t} o;\n    if (init) begin vh_s{r} = 1; vh_s{r}_due = -64'sd1; {ic} return; end\n    o = vh_s{r};\n    if (vh_s{r}_due >= 0 && vh_s{r}_due <= $time) begin vh_s{r}_due = -64'sd1; vh_s{r} = 1; vh_s{r}_act = 1; end\n    if ({trig}) begin vh_s{r} = 0; vh_s{r}_act = 1; vh_s{r}_due = vh_deadline({d}); end\n{ev}  endfunction\n",
                    n = n,
                    t = t,
                    r = r,
                    ic = init_common,
                    trig = im.trig,
                    d = im.delay,
                    ev = ev
                )
            }
            ImpKind::Delayed => {
                let _ = writeln!(
                    decls,
                    "  longint vh_s{r}_qt[$];\n  {t} vh_s{r}_qv[$];",
                    r = r,
                    t = t
                );
                format!(
                    "  function automatic void vh_imp{n}(bit init);\n    {t} o;\n    longint tt;\n    longint qt[$];\n    {t} qv[$];\n    if (init) begin vh_s{r} = {v}; {ic} return; end\n    o = vh_s{r};\n    qt = vh_s{r}_qt;\n    qv = vh_s{r}_qv;\n    if (qt.size() > 0 && qt[0] <= $time) begin void'(qt.pop_front()); vh_s{r} = qv.pop_front(); vh_s{r}_act = 1; end\n    if ({trig}) begin\n      tt = vh_deadline({d});\n      if (tt >= 0) begin\n        while (qt.size() > 0 && qt[qt.size()-1] >= tt) begin void'(qt.pop_back()); void'(qv.pop_back()); end\n        qt.push_back(tt);\n        qv.push_back({v});\n      end\n    end\n    vh_s{r}_qt = qt;\n    vh_s{r}_qv = qv;\n{ev}  endfunction\n",
                    n = n,
                    t = t,
                    r = r,
                    v = im.value,
                    ic = init_common,
                    trig = im.trig,
                    d = im.delay,
                    ev = ev
                )
            }
            ImpKind::Transaction => format!(
                "  function automatic void vh_imp{n}(bit init);\n    if (init) begin vh_s{r} = 1; {ic} return; end\n    if ({trig}) begin vh_s{r}_last = vh_s{r}; vh_s{r} = 1 - vh_s{r}; vh_s{r}_ev = 1; vh_s{r}_act = 1;{event_time} end\n  endfunction\n",
                n = n,
                event_time = self.write_event_time(r, "$time"),
                r = r,
                ic = init_common,
                trig = im.trig
            ),
            ImpKind::Guard(..) => String::new(),
        }
    }

    /// Implicit signals in update order: each after those it reads.
    fn imp_order(&self) -> Vec<usize> {
        let mut order = Vec::new();
        let mut state = vec![0u8; self.imps.len()];
        fn visit(lw: &Lw, n: usize, state: &mut [u8], order: &mut Vec<usize>) {
            if state[n] != 0 {
                return;
            }
            state[n] = 1;
            for &d in &lw.imps[n].deps {
                if let Some(m) = lw.sigs[d].implicit {
                    visit(lw, m, state, order);
                }
            }
            state[n] = 2;
            order.push(n);
        }
        for n in 0..self.imps.len() {
            visit(self, n, &mut state, &mut order);
        }
        order
    }

    /// The drivers: transaction queues and the procedures updating their
    /// projected waveforms (§10.5.2.2).
    fn drivers_sv(&mut self, elab: &mut String) -> String {
        let drv = self.drivers_body(elab);
        // The leaf code's variables: the leaf and index of a pending value,
        // and the loop variables of whole-value assignments to parts.
        let mut head = String::from("  longint vh_lk, vh_lkk;\n  int vh_pi, vh_pj;\n");
        for v in &self.leaf_vars {
            let _ = writeln!(head, "  longint {};", v);
        }
        head + &drv
    }

    fn drivers_body(&mut self, elab: &mut String) -> String {
        let mut drv = String::new();
        let drivers: Vec<((usize, usize), Driver)> =
            self.drivers.iter().map(|(k, v)| (*k, v.clone())).collect();
        for ((s, p), dr) in &drivers {
            let sig = self.sigs[*s].clone();
            let loc = self.d.objects[sig.obj].loc.clone();
            let r = self.repr(sig.ty, &loc);
            let t = r.sv();
            let guarded = self.sig_kind(*s).is_some();
            if guarded {
                // Whether the driver is on (§14.7.3.2): a null transaction
                // turns it off.
                let _ = writeln!(drv, "  bit vh_don{}_{};", s, p);
                let _ = writeln!(elab, "    vh_don{}_{} = 1;", s, p);
            }
            if *p >= PSEUDO {
                // The driver of a port link: a value only.
                let _ = writeln!(drv, "  {} vh_dv{}_{};", t, s, p);
            } else if self.pending_drivers.contains(&(*s, *p)) {
                // §10.5.2, §14.7.2: no assignment to this driver can create
                // a future transaction. Preserve its next-delta activity
                // even when the pending value equals the current value.
                let _ = write!(
                    drv,
                    "  {t} vh_dv{s}_{p}, vh_pv{s}_{p};\n  bit vh_pend{s}_{p};\n",
                    t = t,
                    s = s,
                    p = p
                );
            } else if !dr.slots {
                // Parallel queues of transaction times and values (a queue
                // of structs holding a struct does not round-trip in the
                // simulator); for a guarded signal also null flags.
                let eq = self.eq_expr(&r, "qv[k]", "v");
                let (g_decl, g_param, g_local, g_get, g_pop, g_eq, g_del, g_push, g_put) =
                    if guarded {
                        (
                            format!("  bit vh_dn{s}_{p}[$];\n", s = s, p = p),
                            ", bit nl",
                            "    bit qn[$];\n",
                            format!("    qn = vh_dn{s}_{p};\n", s = s, p = p),
                            " void'(qn.pop_back());",
                            format!("qn[k] == nl && (nl || {})", eq),
                            " qn.delete(k);",
                            "    qn.push_back(nl);\n",
                            format!("    vh_dn{s}_{p} = qn;\n", s = s, p = p),
                        )
                    } else {
                        (
                            String::new(),
                            "",
                            "",
                            String::new(),
                            "",
                            eq.clone(),
                            "",
                            "",
                            String::new(),
                        )
                    };
                if !guarded {
                    // A zero-delay assignment to an empty waveform is kept
                    // as a pending value (no queue); a later transaction
                    // queues it first. `vh_qn` mirrors the queue's length.
                    let tx = self.whole_tx(&r);
                    let _ = write!(
                        drv,
                        "  longint vh_dt{s}_{p}[$];\n  {t} vh_dq{s}_{p}[$];\n  {t} vh_dv{s}_{p}, vh_pv{s}_{p};\n  bit vh_pend{s}_{p};\n  int vh_qn{s}_{p};\n  function automatic void vh_drv_{s}_{p}({t} v, longint after, longint rej, int mode);\n    if (vh_pend{s}_{p}) begin {tx}(vh_dt{s}_{p}, vh_dq{s}_{p}, vh_pv{s}_{p}, 64'sd0, 64'sd0, 0); vh_pend{s}_{p} = 0; end\n    {tx}(vh_dt{s}_{p}, vh_dq{s}_{p}, v, after, rej, mode);\n    vh_qn{s}_{p} = vh_dt{s}_{p}.size();\n  endfunction\n",
                        s = s,
                        p = p,
                        t = t,
                        tx = tx
                    );
                } else {
                let _ = write!(
                    drv,
                    "  longint vh_dt{s}_{p}[$];\n  {t} vh_dq{s}_{p}[$];\n{g_decl}  {t} vh_dv{s}_{p};\n  int vh_qn{s}_{p};\n  // Update the projected output waveform (§10.5.2.2): mode 0 transport,\n  // 1 inertial first element (reject limit), 2 later elements.\n  function automatic void vh_drv_{s}_{p}({t} v, longint after, longint rej, int mode{g_param});\n    longint tt;\n    longint qt[$];\n    {t} qv[$];\n{g_local}    int k;\n    tt = longint'($time) + after;\n    qt = vh_dt{s}_{p};\n    qv = vh_dq{s}_{p};\n{g_get}    while (qt.size() > 0 && qt[qt.size()-1] >= tt) begin void'(qt.pop_back()); void'(qv.pop_back());{g_pop} end\n    if (mode == 1) begin\n      // Pulse rejection: of the old transactions in [tt - rej, tt), keep\n      // the run immediately before the new one that has its value.\n      k = qt.size() - 1;\n      while (k >= 0 && qt[k] >= tt - rej && ({g_eq})) k--;\n      while (k >= 0 && qt[k] >= tt - rej) begin qt.delete(k); qv.delete(k);{g_del} k--; end\n    end\n    qt.push_back(tt);\n    qv.push_back(v);\n{g_push}    vh_dt{s}_{p} = qt;\n    vh_dq{s}_{p} = qv;\n    vh_qn{s}_{p} = qt.size();\n{g_put}  endfunction\n",
                    t = t,
                    s = s,
                    p = p,
                    g_decl = g_decl,
                    g_param = g_param,
                    g_local = g_local,
                    g_get = g_get,
                    g_pop = g_pop,
                    g_eq = g_eq,
                    g_del = g_del,
                    g_push = g_push,
                    g_put = g_put
                );
                }
            } else {
                match self.slot_driver_sv(*s, *p, &t, &loc, guarded) {
                    Some(d) => drv.push_str(&d),
                    None => {
                        self.err(
                            &loc,
                            "an assignment to part of a signal whose bounds are not static is not supported yet",
                        );
                        continue;
                    }
                }
            }
            if self.shared_slots.contains_key(s) {
                continue;
            }
            match dr.init {
                Some((o, inst)) => {
                    let info = self.d.objects[o].clone();
                    let target = HExpr {
                        kind: HExprKind::Obj(o),
                        ty: info.ty,
                        loc: info.loc.clone(),
                    };
                    let saved = std::mem::replace(&mut self.inst, inst);
                    let v = self.store_value_init(&target, info.init.as_ref().unwrap());
                    self.inst = saved;
                    let pre = self.flush_pre(4);
                    elab.push_str(&pre);
                    let _ = writeln!(elab, "    vh_dv{s}_{p} = {v};", s = s, p = p, v = v);
                }
                None => {
                    let _ = writeln!(elab, "    vh_dv{s}_{p} = vh_s{s};", s = s, p = p);
                }
            }
        }
        drv
    }

    /// Whether a signal takes its single whole driver's value directly.
    fn simple_sig(&self, s: usize, ds: &[(usize, Driver)]) -> bool {
        ds.len() == 1
            && !ds[0].1.slots
            && ds[0].1.cov == Cov::All
            && match self.resolution(self.sigs[s].ty) {
                None => true,
                // std_logic_1164.resolved of one value is that value (an
                // unguarded signal: a guarded one may have no driver on).
                Some((f, _)) => {
                    self.sig_kind(s).is_none()
                        && self.d.subprograms[f]
                            .path
                            .eq_ignore_ascii_case("ieee.std_logic_1164.resolved")
                }
            }
    }

    /// Whether signal `s` is an SV scalar (a packed vector included): the
    /// cycle block copies it; a struct is copied in a function (the
    /// simulator's compiled `always` blocks do not copy structs between
    /// module variables).
    fn sig_scalar(&self, s: usize) -> bool {
        let ty = self.sigs[s].ty;
        !matches!(
            self.d.types[self.base(ty)].kind,
            TypeKind::Array { .. } | TypeKind::Record(_)
        ) || self.pk_of(ty).is_some()
    }

    /// Whether driver (s, p) has the zero-delay fast path: a pending value
    /// instead of a queued transaction (whole, unguarded drivers of scalar
    /// signals).
    fn fast_driver(&self, s: usize, p: usize) -> bool {
        p < PSEUDO
            && self.sig_scalar(s)
            && self.sig_kind(s).is_none()
            && self.drivers.get(&(s, p)).is_some_and(|d| !d.slots)
    }

    pub(super) fn sig_drivers(&self, s: usize) -> Vec<(usize, Driver)> {
        self.drivers
            // Drivers are ordered by (signal, process). Visit only this
            // signal's range, retaining process order and pseudo drivers.
            .range((s, 0)..=(s, usize::MAX))
            .map(|((_, p), d)| (*p, d.clone()))
            .collect()
    }

    /// The statements of an update function that leave the value of
    /// signal `s` computed from drivers `ds` in `nv`.
    fn update_body(&mut self, s: usize, ds: &[(usize, Driver)]) -> Option<(String, bool)> {
        let sig = self.sigs[s].clone();
        let info = self.d.objects[sig.obj].clone();
        let r = self.repr(sig.ty, &info.loc);
        let res = self.resolution(sig.ty);
        let kind = self.sig_kind(s);
        let tsv = r.sv();
        let mut body = String::new();
        let any_slots = ds.iter().any(|(_, d)| d.slots);
        match (&r, res) {
            (_, Some((f, false))) if !any_slots => {
                // A resolved signal: f over every driver's value.
                let pt = self.d.objects[self.d.subprograms[f].params[0]].ty;
                let (pname, per) = match self.repr(pt, &info.loc) {
                    Repr::Arr(n, e) => (n, e.sv()),
                    _ => return None,
                };
                self.need_sub(f);
                let _ = writeln!(body, "    {} rv[];\n    {} nv;", per, tsv);
                let _ = writeln!(body, "    rv = new[{}];", ds.len());
                match kind {
                    None => {
                        for (i, (p, _)) in ds.iter().enumerate() {
                            let _ = writeln!(body, "    rv[{}] = vh_dv{}_{};", i, s, p);
                        }
                        let _ = writeln!(
                            body,
                            "    nv = {}({}_mk(0, {}, 0, rv));",
                            self.sub_name(f),
                            pname,
                            ds.len() as i64 - 1
                        );
                    }
                    Some(k) => {
                        // A guarded signal: the drivers that are on;
                        // with none, a register keeps its value
                        // (§14.7.3.2).
                        let _ = writeln!(body, "    {} ra[];\n    int c;\n    c = 0;", per);
                        for (p, _) in ds {
                            let _ = writeln!(
                                body,
                                "    if (vh_don{s}_{p}) begin rv[c] = vh_dv{s}_{p}; c++; end",
                                s = s,
                                p = p
                            );
                        }
                        let _ = writeln!(
                            body,
                            "    ra = new[c];\n    for (int j = 0; j < c; j++) ra[j] = rv[j];"
                        );
                        let call =
                            format!("{}({}_mk(0, c - 1, 0, ra))", self.sub_name(f), pname);
                        if k == SignalKind::Register {
                            let _ = writeln!(body, "    nv = c == 0 ? vh_s{} : {};", s, call);
                        } else {
                            let _ = writeln!(body, "    nv = {};", call);
                        }
                    }
                }
            }
            (Repr::Arr(..) | Repr::Rec(_) | Repr::Pk(..), _) => {
                // Scalar by scalar (§14.7.3.2).
                return self.leaf_update_body(s, ds, &tsv, &info, kind);
            }
            _ => {
                self.err(
                    &info.loc,
                    format!("signal '{}' has several drivers", info.name),
                );
                return None;
            }
        }
        Some((body, false))
    }

    /// The update functions of signals computed from several drivers,
    /// parts, or a resolution function (§14.7.3.2): the new effective value,
    /// then the event. With `init`, the initial value only (§14.7.5.2).
    fn updates_sv(&mut self) -> (String, Vec<usize>) {
        let mut out = String::new();
        let mut list = Vec::new();
        for s in 0..self.sigs.len() {
            let ds = self.sig_drivers(s);
            if ds.is_empty() || self.shared_slots.contains_key(&s) || self.simple_sig(s, &ds) {
                continue;
            }
            let sig = self.sigs[s].clone();
            let info = self.d.objects[sig.obj].clone();
            let r = self.repr(sig.ty, &info.loc);
            let tsv = r.sv();
            let Some((mut body, compare_copies)) = self.update_body(s, &ds) else {
                continue;
            };
            // The signal of an `inout` port connected to SystemVerilog:
            // the net is driven with the value of the VHDL drivers alone
            // (the port's driving value, §14.7.3.3), `vh_so`, since the
            // signal's own value includes the net's.
            if let Some(fd) = self.inout_driver(s) {
                let inner: Vec<(usize, Driver)> =
                    ds.iter().filter(|(p, _)| *p != fd).cloned().collect();
                if !inner.is_empty()
                    && let Some((b2, false)) = self.update_body(s, &inner)
                {
                    let _ = write!(
                        out,
                        "  {tsv} vh_so{s};\n  function automatic void vh_updo{s}();\n{b2}    vh_so{s} = nv;\n  endfunction\n",
                        tsv = tsv,
                        s = s,
                        b2 = b2
                    );
                    let _ = writeln!(body, "    vh_updo{}();", s);
                }
            }
            // A driver can cover multiple leaf classes. Consume its activity
            // only after all of its independent fields have been copied.
            for &(_, p) in self.record_update_drivers.range((s, 0)..=(s, usize::MAX)) {
                let _ = writeln!(out, "  bit vh_changed{s}_{p};");
                let _ = writeln!(body, "    vh_changed{s}_{p} = 0;");
            }
            let changed = if compare_copies {
                "value_changed".into()
            } else {
                format!("!{}", self.eq_expr(&r, "nv", &format!("vh_s{}", s)))
            };
            let _ = write!(
                out,
                "  function automatic void vh_upd{s}(bit init);\n{body}    if (init) begin vh_s{s} = nv; vh_s{s}_last = nv; end\n    else if ({changed}) begin vh_s{s}_last = vh_s{s}; vh_s{s} = nv; vh_s{s}_ev = 1;{event_time} end\n  endfunction\n",
                event_time = self.write_event_time(s, "$time"),
                s = s,
                body = body,
                changed = changed
            );
            list.push(s);
        }
        (out, list)
    }

    /// The kernel: the VHDL simulation cycle (§14.7.5). The work of a cycle
    /// (the update phase, the resumption scan with the sensitized
    /// processes' bodies, the time of the next cycle) is one `always`
    /// block, which the simulator compiles; the kernel thread only
    /// triggers it, hands control to processes that wait, and advances
    /// time. A mixed design's eager evaluation calls the same phases as
    /// functions.
    fn kernel(
        &mut self,
        upd_sigs: &[usize],
        waiter_bounds: Option<(usize, usize)>,
    ) -> (String, usize) {
        let nprocs = self.procs.len();
        let drivers: Vec<((usize, usize), Driver)> =
            self.drivers.iter().map(|(k, v)| (*k, v.clone())).collect();
        let post: Vec<usize> = (0..nprocs)
            .filter(|&p| {
                let (_, ai, pi) = self.procs[p];
                self.d.archs[ai].processes[pi].postponed
            })
            .collect();
        let imp_order = self.imp_order();
        let fp = self.fprocs.clone();
        let boundary = self.has_boundary();
        let order = self.update_order();
        let mut k = String::new();
        // The kernel's state: the cycle block's trigger and acknowledgement,
        // the initialization passes, the scan's start and the process it
        // hands over, the next cycle's time.
        // (vh_tick, vh_tock, vh_from, vh_r, vh_nxt and vh_now are declared at
        // the top of the module: the functions above the kernel use them.)

        // ---- the time of the next simulation cycle (§14.7.5.3 g), into vh_n.
        let mut nx = String::new();
        for ((s, p), dr) in drivers.iter().filter(|((_, p), _)| *p < PSEUDO) {
            if self.pending_drivers.contains(&(*s, *p)) {
                // These drivers mark the shared delta request on every write.
                continue;
            }
            if dr.slots {
                nx.push_str(&self.slot_driver_next(*s, *p).replace("n = ", "vh_n = ").replace("(n < 0", "(vh_n < 0").replace("< n)", "< vh_n)"));
                continue;
            }
            if self.fast_driver(*s, *p) {
                let _ = writeln!(
                    nx,
                    "    if (vh_pend{s}_{p}) vh_n = vh_now; else if (vh_qn{s}_{p} > 0 && (vh_n < 0 || vh_dt{s}_{p}[0] < vh_n)) vh_n = vh_dt{s}_{p}[0];",
                    s = s,
                    p = p
                );
            } else {
                let _ = writeln!(
                    nx,
                    "    if (vh_qn{s}_{p} > 0 && (vh_n < 0 || vh_dt{s}_{p}[0] < vh_n)) vh_n = vh_dt{s}_{p}[0];",
                    s = s,
                    p = p
                );
            }
        }
        // Only processes that can suspend can schedule a timeout (§10.2).
        // Keep a single loop, trimming sensitivity-only processes at either end.
        if let Some((first, last)) = waiter_bounds {
            let _ = writeln!(
                nx,
                "    for (int p = {first}; p <= {last}; p++) if (vh_tmo[p] >= 0 && (vh_n < 0 || vh_tmo[p] < vh_n)) vh_n = vh_tmo[p];",
            );
        }
        for im in &self.imps {
            match im.kind {
                ImpKind::Stable | ImpKind::Quiet => {
                    let _ = writeln!(
                        nx,
                        "    if (vh_s{r}_due >= 0 && (vh_n < 0 || vh_s{r}_due < vh_n)) vh_n = vh_s{r}_due;",
                        r = im.sig
                    );
                }
                ImpKind::Delayed => {
                    let _ = writeln!(
                        nx,
                        "    if (vh_s{r}_qt.size() > 0 && (vh_n < 0 || vh_s{r}_qt[0] < vh_n)) vh_n = vh_s{r}_qt[0];",
                        r = im.sig
                    );
                }
                _ => {}
            }
        }
        let delta_only = nx.is_empty();
        // Compact zero-delay drivers and force/release requests all take effect
        // in the next update. None can cancel the need for that cycle.
        let _ = writeln!(nx, "    if (vh_delta_pending && (vh_n < 0 || vh_now < vh_n)) vh_n = vh_now;");
        let _ = write!(
            k,
            "  function automatic longint vh_next();\n    longint vh_n;\n    vh_n = -64'sd1;\n{}    return vh_n;\n  endfunction\n",
            nx
        );

        // ---- the update phase (§14.7.3, §14.7.5.3 b, c), as text.
        // The eager and ordinary kernels consume the same ordered runs.
        // Keep every guarded run intact across cycle-block splits.
        let mut guards = BTreeMap::new();
        let mut ub = String::new();
        for s in 0..self.sigs.len() {
            if let Some(&g) = self.delta_groups.get(&s) {
                guards.insert(ub.len(), g);
            }
            let _ = writeln!(ub, "    vh_s{s}_ev = 0; vh_s{s}_act = 0;", s = s);
        }
        for n in 0..self.part_activity.len() {
            let _ = writeln!(ub, "    vh_pa{n} = 0;");
        }
        // Clear the PREVIOUS delta's flags before publishing the new
        // groups. Writes during resume belong to the following delta.
        for g in 0..self.group_count() {
            let _ = writeln!(ub, "    vh_live{g} = vh_dirty{g}; vh_dirty{g} = 0;");
        }
        let _ = writeln!(ub, "    vh_delta_pending = 0;");
        ub.push_str(&self.boundary_sample("    "));
        for &s in self.shared_slots.keys() {
            // The first change of a cycle: the event, and the value before it.
            let _ = write!(
                k,
                "  function automatic void vh_chg{s}();\n    vh_s{s}_last = vh_s{s}; vh_s{s}_ev = 1;{event_time}\n  endfunction\n",
                event_time = self.write_event_time(s, "vh_now"),
            );
        }
        for ((s, p), dr) in drivers.iter().filter(|((_, p), _)| *p < PSEUDO) {
            if self.delta_groups.contains_key(s) {
                // Apply the sole pending transaction at the signal's
                // position in the dependency-ordered update phase below.
                continue;
            }
            let part_act = self.part_activity_mark(*s, None);
            if self.pending_drivers.contains(&(*s, *p)) {
                let _ = writeln!(
                    ub,
                    "    if (vh_pend{s}_{p}) begin vh_dv{s}_{p} = vh_pv{s}_{p}; vh_pend{s}_{p} = 0; vh_s{s}_act = 1;{part_act} end",
                    s = s,
                    p = p
                );
            } else if dr.slots {
                let due = self.slot_driver_due(*s, *p, "    ");
                if let Some(&g) = self.slot_groups.get(&(*s, *p)) {
                    // Each pending-list check occupies one complete line.
                    for line in due.split_inclusive('\n') {
                        guards.insert(ub.len(), g);
                        ub.push_str(line);
                    }
                } else {
                    ub.push_str(&due);
                }
            } else if self.fast_driver(*s, *p) {
                let _ = writeln!(
                    ub,
                    "    if (vh_pend{s}_{p}) begin vh_dv{s}_{p} = vh_pv{s}_{p}; vh_pend{s}_{p} = 0; vh_s{s}_act = 1;{part_act} end else if (vh_qn{s}_{p} > 0 && vh_dt{s}_{p}[0] <= vh_now) begin void'(vh_dt{s}_{p}.pop_front()); vh_dv{s}_{p} = vh_dq{s}_{p}.pop_front(); vh_qn{s}_{p}--; vh_s{s}_act = 1;{part_act} end",
                    s = s,
                    p = p
                );
            } else {
                let on = if self.sig_kind(*s).is_some() {
                    format!(" vh_don{s}_{p} = !vh_dn{s}_{p}.pop_front();", s = s, p = p)
                } else {
                    String::new()
                };
                let pop = format!(
                    "void'(vh_dt{s}_{p}.pop_front());{on} vh_dv{s}_{p} = vh_dq{s}_{p}.pop_front(); vh_qn{s}_{p}--; vh_s{s}_act = 1;{part_act}",
                    s = s,
                    p = p,
                    on = on
                );
                let pop = if self.sig_scalar(*s) {
                    format!("begin {} end", pop)
                } else {
                    let _ = write!(
                        k,
                        "  function automatic void vh_pop{s}_{p}();
    {pop}
  endfunction
",
                        s = s,
                        p = p,
                        pop = pop
                    );
                    format!("vh_pop{}_{}();", s, p)
                };
                let _ = writeln!(
                    ub,
                    "    if (vh_qn{s}_{p} > 0 && vh_dt{s}_{p}[0] <= vh_now) {pop}",
                    s = s,
                    p = p,
                    pop = pop
                );
            }
        }
        let link_cond = |l: &Link| {
            if let Some(f) = l.foreign {
                format!("vh_fx{}", f)
            } else if l.sources.is_empty() {
                "0".to_string()
            } else {
                l.sources
                    .iter()
                    .map(|x| format!("vh_s{}_act", x))
                    .collect::<Vec<_>>()
                    .join(" || ")
            }
        };
        for &step in &order {
            // An in-port link: a part of its formal, after the formal's
            // update and the updates of what it reads.
            let s = match step {
                UpdStep::In(n) => {
                    let _ = writeln!(ub, "    if ({}) vh_lnk{}(0);", link_cond(&self.links[n]), n);
                    continue;
                }
                UpdStep::Sig(s) => s,
            };
            // Links into this signal: the driving values from converted or
            // partial out ports, before its update.
            for (n, l) in self.links.iter().enumerate() {
                if !l.inn && l.target.sig == s {
                    let _ = writeln!(ub, "    if ({}) vh_lnk{}();", link_cond(l), n);
                }
            }
            let ds = self.sig_drivers(s);
            // A forced signal keeps its forced value (§14.7.3.1).
            let unforced = if self.forced.contains(&s) {
                let sig = self.sigs[s].clone();
                let loc = self.d.objects[sig.obj].loc.clone();
                let r = self.repr(sig.ty, &loc);
                let eq = self.eq_expr(&r, &format!("vh_s{}_fnv", s), &format!("vh_s{}", s));
                let set = format!(
                    "vh_s{s}_last = vh_s{s}; vh_s{s} = vh_s{s}_fnv; vh_s{s}_ev = 1;{event_time}",
                    event_time = self.write_event_time(s, "vh_now"),
                    s = s
                );
                let set = if self.sig_scalar(s) {
                    format!("if (!{}) begin {} end", eq, set)
                } else {
                    let _ = write!(
                        k,
                        "  function automatic void vh_setf{s}();\n    if (!{eq}) begin {set} end\n  endfunction\n",
                        s = s,
                        eq = eq,
                        set = set
                    );
                    format!("vh_setf{}();", s)
                };
                let _ = writeln!(
                    ub,
                    "    if (vh_s{s}_freq) begin vh_s{s}_freq = 0; vh_s{s}_frc = 1; vh_s{s}_act = 1; {set} end\n    if (vh_s{s}_rreq) begin vh_s{s}_rreq = 0; vh_s{s}_frc = 0; vh_s{s}_act = 1; end",
                    s = s,
                    set = set
                );
                format!(" && !vh_s{}_frc", s)
            } else {
                String::new()
            };
            // The due phase already updated a signal with shared slots.
            if ds.is_empty() || self.shared_slots.contains_key(&s) {
                continue;
            }
            if upd_sigs.contains(&s) {
                let _ = writeln!(
                    ub,
                    "    if (vh_s{s}_act{u}) vh_upd{s}(0);",
                    s = s,
                    u = unforced
                );
                continue;
            }
            let sig = self.sigs[s].clone();
            let loc = self.d.objects[sig.obj].loc.clone();
            let r = self.repr(sig.ty, &loc);
            let ne = format!(
                "!({})",
                self.eq_expr(
                    &r,
                    &format!("vh_dv{}_{}", s, ds[0].0),
                    &format!("vh_s{}", s)
                )
            );
            let set = format!(
                "vh_s{s}_last = vh_s{s}; vh_s{s} = vh_dv{s}_{p}; vh_s{s}_ev = 1;{event_time}",
                event_time = self.write_event_time(s, "vh_now"),
                s = s,
                p = ds[0].0
            );
            // A struct: compared and copied in a function (the compiled
            // cycle block neither copies structs nor passes them).
            let set = if self.sig_scalar(s) {
                format!("if ({}) begin {} end", ne, set)
            } else {
                let _ = write!(
                    k,
                    "  function automatic void vh_set{s}();\n    if ({ne}) begin {set} end\n  endfunction\n",
                    s = s,
                    ne = ne,
                    set = set
                );
                format!("vh_set{}();", s)
            };
            if let Some(&g) = self.delta_groups.get(&s) {
                // No resolution or competing driver. A write always marks
                // activity, but only a value change may mark an event.
                let p = ds[0].0;
                let part_act = self.part_activity_mark(s, None);
                guards.insert(ub.len(), g);
                let _ = writeln!(
                    ub,
                    "    if (vh_pend{s}_{p}) begin vh_dv{s}_{p} = vh_pv{s}_{p}; vh_pend{s}_{p} = 0; vh_s{s}_act = 1;{part_act} {set} end"
                );
                continue;
            }
            let _ = writeln!(
                ub,
                "    if (vh_s{s}_act{u}) {set}",
                s = s,
                u = unforced,
                set = set
            );
        }
        for n in 0..self.part_activity.len() {
            let _ = writeln!(ub, "    if (vh_pa{n}) vh_pa{n}_last = vh_now;");
        }
        // Implicit signals (§14.7.5.3 c).
        for &n in &imp_order {
            let _ = writeln!(ub, "    vh_imp{}(0);", n);
        }
        for s in self.need_lact.clone() {
            let _ = writeln!(ub, "    if (vh_s{s}_act) vh_s{s}_lact = vh_now;", s = s);
        }
        ub.push_str(&self.boundary_write(false, "    "));
        let mut updates = DeltaRuns::default();
        let mut offset = 0;
        for line in ub.split_inclusive('\n') {
            updates.push(guards.get(&offset).map(|g| format!("vh_live{g}")), line, 1);
            offset += line.len();
        }
        let updates = updates.finish();
        if boundary {
            let _ = write!(
                k,
                "  // The update phase of a simulation cycle (§14.7.3, §14.7.5.3 b, c).\n  function automatic void vh_update();\n{}  endfunction\n",
                updates.iter().map(|(text, _)| text.as_str()).collect::<String>()
            );
        }

        // ---- the resumption of processes (§14.7.5.3 e): the conditions.
        // Only gate a body when every wake condition is a whole-signal
        // event in the same group. Waits can also wake on a timeout.
        let wake_group = |pi: usize| -> Option<usize> {
            if !fp.contains(&pi) || self.delta_groups.is_empty() {
                return None;
            }
            let mut group = None;
            for c in self.sites[pi].iter().flat_map(|site| &site.conds) {
                let s = c.strip_prefix("vh_s")?.strip_suffix("_ev")?.parse::<usize>().ok()?;
                let g = *self.delta_groups.get(&s)?;
                if group.is_some_and(|old| old != g) {
                    return None;
                }
                group = Some(g);
            }
            group
        };
        // Adjacent processes often watch slices of the same bus, or a
        // repeating set of fields. Test their parent events once, retaining
        // all individual conditions and the original order inside the guard.
        let mut wake: Vec<_> = (0..nprocs)
            .map(|pi| wake_group(pi).map(|g| format!("vh_live{g}")))
            .collect();
        let mut start = 0;
        while start < nprocs {
            let mut signals = BTreeSet::new();
            let mut end = start;
            while end < nprocs && end - start < 32 {
                let [site] = self.sites[end].as_slice() else { break };
                let Some(s) = site.source else { break };
                if signals.len() == 4 && !signals.contains(&s) {
                    break;
                }
                signals.insert(s);
                end += 1;
            }
            if end - start > 2 * signals.len() {
                let guard = signals.iter().map(|s| format!("vh_s{s}_ev"))
                    .collect::<Vec<_>>().join(" || ");
                wake[start..end].fill(Some(guard));
            }
            start = end.max(start + 1);
        }
        let mut conds: Vec<Option<String>> = Vec::new();
        for pi in 0..nprocs {
            let mut c = Vec::new();
            if !fp.contains(&pi) {
                c.push(format!(
                    "(vh_tmo[{p}] >= 0 && vh_tmo[{p}] <= vh_now)",
                    p = pi
                ));
            }
            for (si, site) in self.sites[pi].iter().enumerate() {
                if site.conds.is_empty() {
                    continue;
                }
                if fp.contains(&pi) {
                    c.push(format!("({})", site.conds.join(" || ")));
                } else {
                    c.push(format!(
                        "(vh_site[{}] == {} && ({}))",
                        pi,
                        si,
                        site.conds.join(" || ")
                    ));
                }
            }
            conds.push(if c.is_empty() { None } else { Some(c.join(" || ")) });
        }
        if boundary {
            // The eager path's function form: a process with a sensitivity
            // list runs here; one that waits is handed to the kernel (its
            // index is returned; -1 when none is left).
            let _ = writeln!(
                k,
                "  function automatic int vh_resume(int from);"
            );
            let mut resume = DeltaRuns::default();
            for (pi, c) in conds.iter().enumerate() {
                let Some(c) = c else { continue };
                let mut t = String::new();
                if post.contains(&pi) {
                    let _ = writeln!(
                        t,
                        "    if (from <= {p} && !vh_go[{p}] && !vh_pres[{p}] && ({c})) begin vh_tmoh[{p}] = (vh_tmo[{p}] >= 0 && vh_tmo[{p}] <= vh_now); vh_tmo[{p}] = -64'sd1; vh_pres[{p}] = 1; end",
                        p = pi,
                        c = c
                    );
                } else if fp.contains(&pi) {
                    let _ = writeln!(t, "    if (from <= {p} && ({c})) vh_run{p}();", p = pi, c = c);
                } else {
                    let _ = writeln!(
                        t,
                        "    if (from <= {p} && !vh_go[{p}] && ({c})) begin vh_tmoh[{p}] = (vh_tmo[{p}] >= 0 && vh_tmo[{p}] <= vh_now); vh_tmo[{p}] = -64'sd1; return {p}; end",
                        p = pi,
                        c = c
                    );
                }
                resume.push(wake[pi].clone(), &t, 1);
            }
            for (text, _) in resume.finish() {
                k.push_str(&text);
            }
            let _ = writeln!(k, "    return -1;\n  endfunction");
            k.push_str(&self.eager_sv(delta_only));
        }

        // ---- the cycle blocks: the update phase, the resumption scan from
        // vh_from, the next cycle's time; split into a chain of always
        // blocks of bounded size (a block too large for the simulator's
        // register file is interpreted). Each block triggers the next; the
        // last acknowledges the kernel.
        const MAX_LINES: usize = 2500;
        #[derive(PartialEq, Clone, Copy)]
        enum Seg {
            Update,
            Scan,
            Next,
        }
        let mut segs: Vec<(Seg, String, usize)> = Vec::new();
        for (text, cost) in updates {
            segs.push((Seg::Update, text, cost));
        }
        let mut scan = DeltaRuns::default();
        let bodies: std::collections::BTreeMap<usize, (usize, String)> = self
            .fproc_bodies
            .iter()
            .map(|(gp, cost, b)| (*gp, (*cost, b.clone())))
            .collect();
        // Process temporaries stay in their automatic helper's frame.
        let mut cyc = String::new();
        let _ = writeln!(cyc, "  longint vh_cyc_n;");
        for (pi, c) in conds.iter().enumerate() {
            let Some(c) = c.clone() else { continue };
            let mut t = String::new();
            if post.contains(&pi) {
                let _ = writeln!(
                    t,
                    "    if (vh_r < 0 && vh_from <= {p} && !vh_go[{p}] && !vh_pres[{p}] && ({c})) begin vh_tmoh[{p}] = (vh_tmo[{p}] >= 0 && vh_tmo[{p}] <= vh_now); vh_tmo[{p}] = -64'sd1; vh_pres[{p}] = 1; end",
                    p = pi,
                    c = c
                );
            } else if fp.contains(&pi) {
                let body = bodies.get(&pi).map(|b| b.1.clone()).unwrap_or_default();
                let _ = writeln!(
                    t,
                    "    if (vh_r < 0 && vh_from <= {p} && ({c})) begin",
                    p = pi,
                    c = c
                );
                for line in body.lines() {
                    let _ = writeln!(t, "  {}", line);
                }
                let _ = writeln!(t, "    end");
            } else {
                let _ = writeln!(
                    t,
                    "    if (vh_r < 0 && vh_from <= {p} && !vh_go[{p}] && ({c})) begin vh_tmoh[{p}] = (vh_tmo[{p}] >= 0 && vh_tmo[{p}] <= vh_now); vh_tmo[{p}] = -64'sd1; vh_r = {p}; end",
                    p = pi,
                    c = c
                );
            }
            let cost = if fp.contains(&pi) && !post.contains(&pi) {
                bodies.get(&pi).map_or(0, |body| body.0) + 2
            } else {
                t.lines().count()
            };
            scan.push(wake[pi].clone(), &t, cost);
        }
        for (text, cost) in scan.finish() {
            segs.push((Seg::Scan, text, cost));
        }
        segs.push((Seg::Next, "      vh_cyc_n = -64'sd1;\n".into(), 1));
        for line in nx.lines() {
            // `vh_n` only (not `vh_now`).
            segs.push((
                Seg::Next,
                format!(
                    "  {}\n",
                    line.replace("vh_now", "\u{1}").replace("vh_n", "vh_cyc_n").replace('\u{1}', "vh_now")
                ),
                1,
            ));
        }
        segs.push((Seg::Next, "      vh_nxt = vh_cyc_n;\n".into(), 1));
        // Pack the segments into blocks.
        let mut blocks: Vec<Vec<(Seg, String)>> = vec![Vec::new()];
        let mut lines = 0usize;
        for (kind, text, n) in segs {
            if lines + n > MAX_LINES && !blocks.last().unwrap().is_empty() {
                blocks.push(Vec::new());
                lines = 0;
            }
            lines += n;
            blocks.last_mut().unwrap().push((kind, text));
        }
        let nb = blocks.len();
        let mut trig = String::new();
        for i in 1..nb {
            let _ = write!(trig, " vh_tk{},", i);
        }
        if nb > 1 {
            let _ = writeln!(cyc, "  bit{};", trig.trim_end_matches(','));
        }
        for (i, block) in blocks.iter().enumerate() {
            let t = if i == 0 { "vh_tick".to_string() } else { format!("vh_tk{}", i) };
            let _ = writeln!(cyc, "  always @({}) begin : vh_cycle{}", t, i);
            let mut cur: Option<Seg> = None;
            for (kind, text) in block {
                if cur != Some(*kind) {
                    if let Some(k) = cur
                        && k != Seg::Scan
                    {
                        let _ = writeln!(cyc, "    end");
                    }
                    match kind {
                        Seg::Update => {
                            let _ = writeln!(cyc, "    if (vh_from == 0) begin");
                        }
                        Seg::Next => {
                            let _ = writeln!(cyc, "    if (vh_r < 0) begin");
                        }
                        Seg::Scan => {
                            // The first scan segment of the cycle resets the
                            // process found.
                            if i == 0 || blocks[..i].iter().all(|b| b.iter().all(|(k, _)| *k != Seg::Scan)) {
                                let _ = writeln!(cyc, "    vh_r = -1;");
                            }
                        }
                    }
                    cur = Some(*kind);
                }
                cyc.push_str(text);
            }
            if let Some(k) = cur
                && k != Seg::Scan
            {
                let _ = writeln!(cyc, "    end");
            }
            if i + 1 < nb {
                let _ = writeln!(cyc, "    vh_tk{} = !vh_tk{};", i + 1, i + 1);
            } else {
                let _ = writeln!(cyc, "    vh_tock = !vh_tock;");
            }
            let _ = writeln!(cyc, "  end");
        }
        k.push_str(&cyc);

        // ---- the kernel thread.
        // A clocked process that waits marks its resumption.
        let ct: Vec<String> = self
            .clocked
            .iter()
            .filter(|p| !fp.contains(p))
            .map(|p| format!("vh_r == {}", p))
            .collect();
        let mark = if boundary && !ct.is_empty() {
            format!(" if ({}) vh_clkd = 1;", ct.join(" || "))
        } else {
            String::new()
        };
        // One pass of the cycle block, handing control to the processes
        // that wait, until the scan finds none. Schedule the request as
        // an NBA so the cycle process can re-arm before a second request
        // at the same simulation time, with the acknowledgement armed too.
        let scan = |ind: &str| {
            format!(
                "{i}vh_now = $time;\n{i}forever begin\n{i}  vh_tick <= !vh_tick; @(vh_tock);\n{i}  if (vh_r < 0) break;\n{i} {mark} vh_go[vh_r] = 1; wait (vh_go[vh_r] == 0); vh_from = vh_r + 1;\n{i}end\n",
                i = ind,
                mark = mark
            )
        };
        let _ = writeln!(k, "  initial begin : vh_kernel");
        let _ = writeln!(k, "    bit vh_any;");
        let init_offset = k.len();
        let _ = writeln!(k, "    vh_now = $time;");
        k.push_str(&self.boundary_sample_init());
        // Initial effective values (§14.7.5.2), in update order. This
        // declaration-free block can retain its shared syntax when the
        // enclosing kernel's local declaration requires scope rewriting.
        let _ = writeln!(k, "    begin");
        for &step in &order {
            let s = match step {
                UpdStep::In(n) => {
                    let _ = writeln!(k, "    vh_lnk{}(1);", n);
                    continue;
                }
                UpdStep::Sig(s) => s,
            };
            for (n, l) in self.links.iter().enumerate() {
                if !l.inn && l.target.sig == s {
                    let _ = writeln!(k, "    vh_lnk{}();", n);
                }
            }
            if upd_sigs.contains(&s) {
                let _ = writeln!(k, "    vh_upd{}(1);", s);
            } else if let [(p, dr)] = self.sig_drivers(s).as_slice()
                && (*p >= PSEUDO || dr.init.is_some())
            {
                let _ = writeln!(
                    k,
                    "    vh_s{s} = vh_dv{s}_{p}; vh_s{s}_last = vh_s{s};",
                    s = s,
                    p = p
                );
            }
        }
        // Implicit signals: their initial values (after those they read).
        for &n in &imp_order {
            let _ = writeln!(k, "    vh_imp{}(1);", n);
        }
        let _ = writeln!(k, "    end");
        k.push_str(&self.boundary_write(true, "    "));
        let _ = writeln!(
            k,
            "    // Initialization (§14.7.5.2): every process runs until it suspends,\n    // the postponed ones last."
        );
        for p in &post {
            let _ = writeln!(k, "    vh_post[{}] = 1;", p);
        }
        // Keep large startup lists in bounded, declaration-free blocks.
        // Sequential blocks introduce no scheduler yield; normal processes
        // still suspend before postponed processes start (§14.7.5.2).
        const INITIALIZATION_BATCH: usize = 1024;
        for pass in [false, true] {
            let mut in_batch = 0;
            for p in 0..nprocs {
                if post.contains(&p) != pass {
                    continue;
                }
                if in_batch == 0 {
                    let _ = writeln!(k, "    begin");
                }
                if fp.contains(&p) {
                    let _ = writeln!(k, "    vh_run{}();", p);
                } else {
                    let _ = writeln!(k, "    vh_go[{p}] = 1; wait (vh_go[{p}] == 0);", p = p);
                }
                in_batch += 1;
                if in_batch == INITIALIZATION_BATCH {
                    let _ = writeln!(k, "    end");
                    in_batch = 0;
                }
            }
            if in_batch != 0 {
                let _ = writeln!(k, "    end");
            }
        }
        let _ = writeln!(k, "    vh_nxt = vh_next();");
        if boundary {
            // The cycles at time 0 synchronously (the function path), so SV
            // code running at time 0 sees the settled design, as it did
            // the VHDL elaboration.
            let _ = writeln!(
                k,
                "    while (vh_nxt == $time && !vh_stop) begin\n      vh_now = $time;\n      vh_update();\n      vh_r = vh_resume(0);\n      while (vh_r >= 0) begin{mark} vh_go[vh_r] = 1; wait (vh_go[vh_r] == 0); vh_r = vh_resume(vh_r + 1); end\n      vh_nxt = vh_next();\n    end",
                mark = mark
            );
            let _ = writeln!(k, "    vh_started = 1;");
        }
        let _ = writeln!(k, "    forever begin");
        if boundary {
            // A cycle the eager evaluation left: its processes that wait,
            // then the rest of the scan.
            let _ = writeln!(
                k,
                "      if (vh_hand >= 0) begin\n        vh_busy = 1; vh_r = vh_hand; vh_hand = -1;\n       {mark} vh_go[vh_r] = 1; wait (vh_go[vh_r] == 0); vh_from = vh_r + 1;\n{scan}        vh_busy = 0;\n      end",
                mark = mark,
                scan = scan("        ")
            );
            // A clocked process ran: the next cycle waits for SV's NBA region,
            // as an SV flip-flop's update does.
            let _ = writeln!(
                k,
                "      if (vh_clkd) begin\n        vh_busy = 1; vh_clkd = 0;\n        vh_nbt <= !vh_nbt; @(vh_nbt);\n        vh_busy = 0;\n      end"
            );
            // A change on the SV side: a cycle now.
            let _ = writeln!(k, "      if (vh_extn != vh_exts) vh_nxt = $time;");
        }
        if let (Some(first), Some(last)) = (post.first(), post.last()) {
            // §14.7.5.3 h: at the last cycle of a time step the resumed
            // postponed processes run; they must not cause a delta cycle.
            let _ = writeln!(
                k,
                "      if (vh_nxt != $time) begin\n        vh_any = 0;\n        for (int p = {first}; p <= {last}; p++) if (vh_pres[p]) begin vh_pres[p] = 0; vh_go[p] = 1; wait (vh_go[p] == 0); vh_any = 1; end\n        if (vh_any) begin\n          vh_nxt = vh_next();\n          if (vh_nxt == $time) begin vh_fatal(\"postponed process causes a delta cycle\"); break; end\n        end\n      end"
            );
        }
        if boundary {
            // Quiet VHDL waits for SV (the simulation ends with SV's).
            let w = "vh_extn != vh_exts || vh_kick != vh_ksn";
            let _ = writeln!(
                k,
                "      if (vh_stop) break;\n      if (vh_nxt < 0) begin wait ({w}); vh_ksn = vh_kick; continue; end\n      if (vh_nxt > $time) begin\n        fork\n          #(vh_nxt - $time);\n          wait ({w});\n        join_any\n        disable fork;\n        if ({w}) begin vh_ksn = vh_kick; continue; end\n      end\n      vh_busy = 1;",
                w = w
            );
        } else {
            let _ = writeln!(k, "      if (vh_nxt < 0 || vh_stop) break;");
            let _ = writeln!(k, "      if (vh_nxt > $time) #(vh_nxt - $time);");
        }
        let _ = writeln!(k, "      vh_from = 0;");
        k.push_str(&scan("      "));
        if boundary {
            let _ = writeln!(k, "      vh_busy = 0;");
        }
        let _ = writeln!(k, "    end");
        let _ = writeln!(k, "    $finish;");
        let _ = writeln!(k, "  end");
        (k, init_offset)
    }

    /// The SV parameters of a subprogram parameter: a signal parameter
    /// of mode `in` also passes its attributes (§4.2.2.3).
    pub(super) fn param_decls(&mut self, p: ObjId, loc: &Loc) -> Vec<String> {
        let o = self.d.objects[p].clone();
        let r = self.obj_repr(p, loc);
        let name = self.obj_name(p);
        match o.kind {
            ObjKind::Param(ObjClass::Signal, Mode::In) => {
                let mut params = vec![
                    format!("input {} {}", r.sv(), name),
                    format!("input bit {}_ev", name),
                    format!("input bit {}_act", name),
                    format!("input {} {}_last", r.sv(), name),
                ];
                if self.d.uses_last_event {
                    params.push(format!("input longint {}_lev", name));
                }
                params
            }
            ObjKind::Param(ObjClass::Signal, _) => {
                self.err(
                    loc,
                    "signal parameters of mode out/inout are not supported yet",
                );
                vec![format!("input {} {}", r.sv(), name)]
            }
            // A composite `out` parameter has the actual's bounds (§4.2.2.2):
            // passed in as well.
            ObjKind::Param(_, Mode::Out) if matches!(r, Repr::Arr(..) | Repr::Rec(_)) => {
                vec![format!("inout {} {}", r.sv(), name)]
            }
            // A file parameter: the handle, which FILE_OPEN/FILE_CLOSE change.
            ObjKind::Param(ObjClass::File, _) => vec![format!("inout int {}", name)],
            ObjKind::Param(_, Mode::Out) => vec![format!("output {} {}", r.sv(), name)],
            ObjKind::Param(_, Mode::InOut) => vec![format!("inout {} {}", r.sv(), name)],
            _ => vec![format!("input {} {}", r.sv(), name)],
        }
    }

    /// The SV arguments of an actual: for a signal parameter, also the
    /// signal's attributes.
    pub(super) fn arg_values(&mut self, p: ObjId, a: &HExpr) -> Vec<String> {
        let pt = self.d.objects[p].ty;
        let pr = self.repr(pt, &a.loc);
        let ar = self.erepr(a);
        let mut v = self.ex_as(a, &pr);
        // An actual of a constrained array formal takes the formal's bounds
        // (§4.2.2.1, §14.6: the value is converted to the formal's subtype).
        if matches!(self.d.objects[p].kind, ObjKind::Param(_, Mode::In))
            && self.ndims(pt) == 1
            && self.static_bounds(pt).is_some()
            && let Repr::Arr(name, _) = pr.clone()
            && let Some((l, r, dn)) = self.dim_bounds(pt, 0)
        {
            let (f, line, _) = self.file_line(&a.loc);
            v = format!(
                "{}_rb({}, {}, {}, {}, {}, {})",
                name,
                v,
                l,
                r,
                dn,
                sv_string(&f),
                line
            );
        }
        if !matches!(
            self.d.objects[p].kind,
            ObjKind::Param(ObjClass::Signal, Mode::In)
        ) {
            return vec![v];
        }
        // The callee may test the signal's 'event (rising_edge of
        // std_logic_1164).
        self.mark_clocked();
        let mut out = vec![v];
        let bsv = self.shape(a).map(|b| self.bounds_sv(b));
        for n in ["event", "active", "last_value", "last_event"] {
            if n == "last_event" && !self.d.uses_last_event {
                continue;
            }
            if n == "active" && !self.needs_signal_activity(p) {
                out.push("0".into());
                continue;
            }
            match self.sig_attr(a, n) {
                Some(x) => out.push(if n == "last_value" {
                    self.coerce(x, &ar, &pr, bsv.clone(), &a.loc)
                } else {
                    x
                }),
                None => {
                    self.err(&a.loc, "a signal parameter needs a signal actual");
                    out.push("0".into());
                }
            }
        }
        out
    }
}

/// Attributes denoting implicit signals (§16.2.4).
pub(super) fn is_implicit(name: &str) -> bool {
    matches!(name, "stable" | "quiet" | "delayed" | "transaction")
}

/// An SV condition on `k` for a driver's coverage.

/// Static path steps as path steps with offsets in SV.
pub(super) fn dsels(path: &[Sel]) -> Vec<DSel> {
    path.iter()
        .map(|s| match s {
            Sel::Field(i) => DSel::Field(*i),
            Sel::Elem(k) => DSel::Elem(k.to_string(), Some(*k)),
            Sel::Slice(k, n) => DSel::Slice(k.to_string(), n.to_string(), Some((*k, *n))),
        })
        .collect()
}

/// The SV condition that number `v` is covered.
pub(super) fn cov_cond_var(c: &Cov, v: &str) -> String {
    match c {
        Cov::All => "1".into(),
        Cov::Set(set) => {
            // Runs of consecutive elements.
            let mut parts = Vec::new();
            let mut it = set.iter().copied().peekable();
            while let Some(a) = it.next() {
                let mut b = a;
                while it.peek() == Some(&(b + 1)) {
                    b = it.next().unwrap();
                }
                if a == b {
                    parts.push(format!("{} == {}", v, a));
                } else {
                    parts.push(format!("({v} >= {} && {v} <= {})", a, b, v = v));
                }
            }
            if parts.is_empty() {
                "0".into()
            } else {
                parts.join(" || ")
            }
        }
    }
}

#[cfg(test)]
mod driver_lookup_tests {
    use super::*;

    /// §14.7.2: select only one signal's drivers, in process order,
    /// including the synthetic drivers used for port associations.
    #[test]
    fn signal_driver_lookup_keeps_boundaries_order_and_metadata() {
        use crate::vhdl::{cst, sema, VhdlStd};
        let parsed = cst::parse_std(
            cst::SourceFile::new(
                "drivers.vhd".into(),
                b"entity t is end; architecture a of t is begin end;".to_vec(),
            ),
            VhdlStd::V2008,
        );
        assert!(parsed.errors.is_empty());
        let analysed = sema::analyze(
            vec![("work".into(), parsed)], None, &sema::Mixed::default(), VhdlStd::V2008,
        ).expect("analyse");
        let mut lowerer = Lw::new(&analysed.design, None);
        for (signal, process) in [(2, 0), (1, PSEUDO), (0, 99), (1, 9),
                                  (usize::MAX, 0), (1, usize::MAX), (1, 2)] {
            lowerer.drivers.insert((signal, process), Driver {
                cov: Cov::All,
                slots: process == 9,
                init: (process == 9).then_some((7, 11)),
            });
        }
        let drivers = lowerer.sig_drivers(1);
        assert_eq!(drivers.iter().map(|(process, _)| *process).collect::<Vec<_>>(),
                   [2, 9, PSEUDO, usize::MAX]);
        assert!(drivers[1].1.slots);
        assert_eq!(drivers[1].1.init, Some((7, 11)));
        assert_eq!(lowerer.sig_drivers(0)[0].0, 99);
        assert_eq!(lowerer.sig_drivers(2)[0].0, 0);
        assert!(lowerer.sig_drivers(3).is_empty());
        assert_eq!(lowerer.sig_drivers(usize::MAX)[0].0, 0);
    }
}
