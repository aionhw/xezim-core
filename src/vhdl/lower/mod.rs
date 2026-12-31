//! Lowering an analysed VHDL design to SystemVerilog source text, parsed by
//! the SV parser and joined to the design before elaboration.
//!
//! The design is flattened into one module named after the top entity:
//! signals (effective value, event/active flags, last value and last event
//! time), pending values or transaction queues per driver (signal × process),
//! processes as
//! `initial` blocks, subprograms as automatic functions/tasks, and a
//! generated kernel `initial` block implementing the VHDL simulation cycle
//! (IEEE 1076-2008 §14.7.5): it updates signals from due transactions,
//! computes events, and resumes the processes waiting on them one at a
//! time, in elaboration order, waiting until each suspends again. VHDL
//! delta cycles therefore never depend on the SV scheduler's ordering.

mod elab;
mod files;
mod intrinsics;
mod leaves;
mod mixed;
mod moving;
mod nested;
mod packed;
mod reflect;
mod runtime;
mod spec;
mod textio;

use std::collections::{BTreeMap, BTreeSet, HashMap};

use elab::{Driver, GLOBAL, InstInfo, Sig, SigRef, Site};
use packed::{Bounds, bounds_len};
use spec::PSpec;
use std::fmt::Write as _;

use super::ast::{Dir, Mode, ObjClass};
use super::sema::hir::*;
use super::sema::{Analysed, Design};

pub use runtime::real_image;

/// How a VHDL type is represented in SystemVerilog.
#[derive(Clone, Debug, PartialEq)]
enum Repr {
    /// Enumeration with ≤ 256 literals.
    U8,
    U32,
    I32,
    I64,
    Real,
    /// One-dimensional array: struct name and element representation.
    Arr(String, Box<Repr>),
    Rec(String),
    /// A one-dimensional array with static bounds of an enumeration
    /// element, or of a record whose fields pack that way: a packed vector
    /// of `n` elements of `w` bits each (an enumeration's position, or the
    /// sum of a record's field widths), the left element the most
    /// significant. Its bounds are those of its subtype, known where it
    /// is used.
    Pk(u32, i64),
}

/// The widest packed vector (bits); larger arrays keep the struct.
///
/// `std_logic` is 4 bits, so 2048 packed only a 512-element vector. A
/// 2048-element `std_logic_vector` (8192 bits) then stayed a dynamic
/// array, and every assignment went through an interpreted driver queue.
/// 16384 bits covers a 4096-element vector. The SV mirror budget stays
/// 2048 cells (`MAX_MIRROR_CELLS`); this cap is only the packed form.
const MAX_PK_BITS: i64 = 16384;

impl Repr {
    fn sv(&self) -> String {
        match self {
            Repr::U8 => "byte unsigned".into(),
            Repr::U32 => "int unsigned".into(),
            Repr::I32 => "int".into(),
            Repr::I64 => "longint".into(),
            Repr::Real => "real".into(),
            Repr::Arr(n, _) => n.clone(),
            Repr::Rec(n) => n.clone(),
            Repr::Pk(w, n) => format!("bit [{}:0]", *w as i64 * n - 1),
        }
    }
    fn key(&self) -> String {
        match self {
            Repr::U8 => "u8".into(),
            Repr::U32 => "u32".into(),
            Repr::I32 => "i32".into(),
            Repr::I64 => "i64".into(),
            Repr::Real => "r".into(),
            Repr::Arr(n, _) => n.clone(),
            Repr::Rec(n) => n.clone(),
            Repr::Pk(w, n) => format!("pk{}_{}", w, n),
        }
    }
    /// A representation whose values are SV integral values.
    fn is_scalar(&self) -> bool {
        !matches!(self, Repr::Arr(..) | Repr::Rec(_))
    }
}

pub struct Lowered {
    pub sv: String,
    /// The module of the VHDL top level, if any.
    pub top: Option<String>,
}

struct Lw<'a> {
    d: &'a Design,
    /// Type definitions (records, array structs and their helpers), in
    /// creation order: a type's parts are defined before it.
    type_defs: String,
    arr_types: BTreeSet<String>,
    /// Heaps of designated types (by representation key), after the types.
    heaps: BTreeSet<String>,
    heap_defs: String,
    /// TEXTIO support code, when used.
    textio: bool,
    /// The design has file objects (support code in files.rs).
    files: bool,
    /// Protected types whose objects are made (`prot_new`), and their
    /// variables and constructors.
    prots: BTreeSet<TypeId>,
    prot_defs: String,
    /// In a method of a protected type: the SV name of its object.
    cur_self: Option<String>,
    /// Array types of BIT/BOOLEAN elements (logical operators).
    logic_arrs: BTreeSet<String>,
    rec_types: BTreeMap<TypeId, String>,
    lits: HashMap<String, String>,
    lit_items: String,
    dflt: HashMap<TypeId, String>,
    errors: Vec<String>,
    /// Signals of the flattened design.
    sigs: Vec<Sig>,
    /// The signal (part) each signal object of an instance names.
    sig_map: HashMap<(usize, ObjId), SigRef>,
    /// Instances, depth-first (0: the top).
    insts: Vec<InstInfo>,
    /// Objects declared by each architecture's scope (`elab::owner_inst`).
    arch_objs: Vec<std::collections::HashSet<ObjId>>,
    /// The instance being lowered.
    inst: usize,
    /// Processes in elaboration order: instance, architecture, index.
    procs: Vec<(usize, usize, usize)>,
    /// Drivers by (signal, process).
    drivers: BTreeMap<(usize, usize), Driver>,
    /// Drivers with a waveform that needs the general transaction machinery.
    queued_drivers: BTreeSet<(usize, usize)>,
    /// Processes using signal procedures keep the general driver form.
    signal_procs: BTreeSet<usize>,
    /// Frozen after driver discovery: whole scalar drivers whose every
    /// assignment is one implicit-zero, non-null inertial transaction.
    pending_drivers: BTreeSet<(usize, usize)>,
    /// Whole zero-delay signals grouped by activity for the next delta.
    delta_groups: BTreeMap<usize, usize>,
    /// The same zero-delay proof for per-leaf drivers: keep their pending
    /// masks, lists and words, but no future transaction queues.
    pending_slot_drivers: BTreeSet<(usize, usize)>,
    /// Activity groups indexed by the owner of each pending leaf list.
    slot_groups: BTreeMap<(usize, usize), usize>,
    /// Pending drivers whose independent record fields are copied only on activity.
    record_update_drivers: BTreeSet<(usize, usize)>,
    /// Part drivers with any target not proved to be one valid static scalar.
    non_singleton_slots: BTreeSet<(usize, usize)>,
    /// Frozen subset of pending slots: every write selects the same scalar.
    singleton_slot_drivers: BTreeMap<(usize, usize), leaves::PendingLeaf>,
    /// Signals driven only by pending-only part drivers of disjoint leaves,
    /// and the process that names their one pending list. Due values are
    /// written to the signal itself, so no driver keeps a copy of it.
    shared_slots: BTreeMap<usize, usize>,
    /// Port associations through conversions or partial formals.
    links: Vec<elab::Link>,
    /// Per process: its wait sites.
    sites: Vec<Vec<Site>>,
    /// Package objects (named without an instance).
    pkg_objs: BTreeSet<ObjId>,
    /// Lowering signal names as their last values (`'last_value`).
    read_last: bool,
    /// Subprograms by (subprogram, instance): one per instance when it is
    /// declared in an architecture.
    subs_done: BTreeSet<(SubId, usize)>,
    subs_todo: Vec<(SubId, usize)>,
    /// The objects of enclosing subprograms each nested subprogram takes
    /// as extra formals (`nested.rs`), computed on first use, and the
    /// subprograms that are not specialised because of them.
    captures: Option<BTreeMap<SubId, Vec<ObjId>>>,
    capture_fixed: BTreeSet<SubId>,
    sub_items: String,
    /// Process being lowered (for waits and drivers).
    cur_proc: Option<usize>,
    /// Implicit signals, and their signals by attribute name and prefix.
    imps: Vec<elab::Imp>,
    imp_keys: HashMap<String, usize>,
    /// Functions computing an expression the kernel evaluates outside any
    /// statement (`elab::standalone`), by instance, location and use.
    standalone_fns: HashMap<String, String>,
    /// Implicit signals read while lowering (dependencies of an implicit
    /// signal's own update).
    imp_refs: Vec<usize>,
    /// Signals whose time of last activity is kept (`'last_active`).
    need_lact: BTreeSet<usize>,
    /// Activity of statically selected scalar subelements (§16.2.4).
    part_activity: Vec<elab::PartActivity>,
    /// Signal formals whose activity is observed, including through calls.
    signal_activity_params: Option<BTreeSet<ObjId>>,
    /// `'driving`/`'driving_value` uses: signal, process, location (the
    /// process must have a driver of the signal).
    drv_checks: Vec<(usize, usize, Loc)>,
    /// Lowering `'driving_value`: this signal reads this process's driver.
    read_drv: Option<(usize, usize)>,
    /// Signals forced or released (`elab::force`).
    forced: BTreeSet<usize>,
    /// Base types of static record arrays stored as one packed vector.
    /// Empty until `select_record_packs`: a type is here only when every
    /// signal of it has one driver and only zero-delay field assigns, so
    /// the packed form cannot be told from the per-element form.
    record_pack_ok: BTreeSet<TypeId>,
    /// Of those, the types a record field holds: stored as one vector but
    /// driven by field (`leaves::Step::PRec`), one leaf per element and
    /// field, so several processes may drive different elements.
    record_pack_split: BTreeSet<TypeId>,
    /// Procedures lowered per calling process and signal actuals.
    specs: Vec<elab::Spec>,
    spec_keys: HashMap<String, usize>,
    spec_todo: Vec<usize>,
    tmp: usize,
    /// Enclosing loops: (label id, exit flag, next flag) for exits of outer
    /// loops.
    loops: Vec<usize>,
    /// Static integer iteration ranges in the enclosing sequential loops.
    loop_ranges: Vec<(ObjId, String, i64, i64)>,
    loop_flags: BTreeSet<usize>,
    /// Statements to run before the statement being lowered (aggregate
    /// temporaries): (name, type, statement).
    pre_stmts: Vec<(String, String, String)>,
    /// Temporaries of the current scope: (name, type).
    temps: Vec<(String, String)>,
    /// A root instantiated from SV: the module's name (it has ports).
    boundary: Option<String>,
    /// The boundary is the VHDL top's, exposed to a VPI testbench: a port
    /// that cannot cross is left out with a warning, and an input keeps
    /// its default until SV drives it.
    exposed: bool,
    /// SV values driving VHDL signals, VHDL signals written to SV.
    fins: Vec<mixed::ForeignIn>,
    fouts: Vec<mixed::ForeignOut>,
    /// The signals of `inout` ports connected to SystemVerilog, with the
    /// driver that carries the net's value.
    inouts: BTreeMap<usize, usize>,
    /// SV module instances (VHDL components bound to SV modules) and their
    /// wires; a counter naming their nets.
    sv_items: String,
    /// The wires SV modules' outputs drive (declared before the boundary
    /// that samples them).
    sv_wires: String,
    sv_nets: usize,
    /// Processes with a sensitivity list, run by the kernel's cycle block
    /// (and lowered as functions in a mixed design, for the eager path).
    fprocs: BTreeSet<usize>,
    /// Process id, inline line estimate, and reusable body call.
    fproc_bodies: Vec<(usize, usize, String)>,
    /// The process being lowered assigns a record or struct-array
    /// variable: it runs as a called function (the simulator's compiled
    /// `always` blocks do not copy structs between module variables).
    proc_slow: bool,
    /// The leaf transactions being emitted are a zero-delay inertial
    /// assignment (the pending fast path applies, leaves.rs).
    leaf_zero: bool,
    /// Module-level loop variables of the leaf code (a loop declaring its
    /// own variable is interpreted).
    leaf_vars: BTreeSet<String>,
    /// Processes that test a signal's 'event (rising_edge, falling_edge):
    /// clocked logic, whose updates SV sees after its NBA region.
    clocked: BTreeSet<usize>,
    /// Transaction functions shared by the drivers of values of one
    /// representation (by key), and their definitions.
    tx_keys: BTreeSet<String>,
    tx_defs: String,
    /// Conversion helpers between packed and struct arrays (packed.rs).
    pk_fns: BTreeSet<String>,
    /// The representation of the value returned by the subprogram being
    /// lowered.
    cur_ret: Option<Repr>,
    /// Specialised copies of subprograms (spec.rs), by key; those still
    /// to lower; the one being lowered or shaped, and the nesting of
    /// specialisations made while shaping.
    pspecs: Vec<PSpec>,
    pspec_keys: HashMap<String, usize>,
    pspec_todo: Vec<usize>,
    spec_env: Option<usize>,
    spec_depth: usize,
    /// Per subprogram: the integer formals its bounds depend on.
    shaping: HashMap<SubId, BTreeSet<ObjId>>,
    opts: super::VhdlOptions,
}

/// Lower the analysed design.
/// Lower the analysed design: the VHDL top level, and a module for each
/// entity instantiated from SystemVerilog (named by `roots`).
pub fn lower(
    an: &Analysed,
    roots: &[String],
    opts: super::VhdlOptions,
) -> Result<Lowered, Vec<String>> {
    let d = &an.design;
    let mut sv = String::new();
    let mut errors = Vec::new();
    let mut top = None;
    let mut units: Vec<(usize, Option<String>, bool)> = Vec::new();
    if let Some(t) = an.top {
        // A VPI testbench drives the top entity's ports, the same boundary
        // an entity instantiated from SystemVerilog already has.
        let exposed = opts.expose_ports && !d.archs[t].ports.is_empty();
        let boundary = exposed.then(|| sv_ident(&d.archs[t].entity));
        units.push((t, boundary, exposed));
        top = Some(sv_ident(&d.archs[t].entity));
    }
    for (a, name) in an.roots.iter().zip(roots) {
        units.push((*a, Some(name.clone()), false));
    }
    for (a, boundary, exposed) in units {
        let mut lw = Lw::new(d, boundary);
        lw.opts = opts;
        lw.exposed = exposed;
        // STRING (messages) first.
        lw.arr_type(&Repr::U8);
        let m = lw.module(a);
        if lw.errors.is_empty() {
            sv.push_str(&m);
        } else {
            lw.errors.dedup();
            errors.extend(lw.errors);
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(Lowered { sv, top })
}

impl<'a> Lw<'a> {
    fn new(d: &'a Design, boundary: Option<String>) -> Self {
        Lw {
            d,
            exposed: false,
            type_defs: String::new(),
            arr_types: BTreeSet::new(),
            heaps: BTreeSet::new(),
            heap_defs: String::new(),
            textio: false,
            files: false,
            prots: BTreeSet::new(),
            prot_defs: String::new(),
            cur_self: None,
            logic_arrs: BTreeSet::new(),
            rec_types: BTreeMap::new(),
            lits: HashMap::new(),
            lit_items: String::new(),
            dflt: HashMap::new(),
            errors: Vec::new(),
            sigs: Vec::new(),
            sig_map: HashMap::new(),
            insts: Vec::new(),
            arch_objs: Vec::new(),
            inst: 0,
            procs: Vec::new(),
            drivers: BTreeMap::new(),
            queued_drivers: BTreeSet::new(),
            signal_procs: BTreeSet::new(),
            pending_drivers: BTreeSet::new(),
            delta_groups: BTreeMap::new(),
            pending_slot_drivers: BTreeSet::new(),
            slot_groups: BTreeMap::new(),
            record_update_drivers: BTreeSet::new(),
            non_singleton_slots: BTreeSet::new(),
            singleton_slot_drivers: BTreeMap::new(),
            shared_slots: BTreeMap::new(),
            links: Vec::new(),
            sites: Vec::new(),
            pkg_objs: BTreeSet::new(),
            read_last: false,
            subs_done: BTreeSet::new(),
            subs_todo: Vec::new(),
            captures: None,
            capture_fixed: BTreeSet::new(),
            sub_items: String::new(),
            cur_proc: None,
            imps: Vec::new(),
            imp_keys: HashMap::new(),
            standalone_fns: HashMap::new(),
            imp_refs: Vec::new(),
            need_lact: BTreeSet::new(),
            part_activity: Vec::new(),
            signal_activity_params: None,
            drv_checks: Vec::new(),
            read_drv: None,
            forced: BTreeSet::new(),
            record_pack_ok: BTreeSet::new(),
            record_pack_split: BTreeSet::new(),
            specs: Vec::new(),
            spec_keys: HashMap::new(),
            spec_todo: Vec::new(),
            tmp: 0,
            loops: Vec::new(),
            loop_ranges: Vec::new(),
            loop_flags: BTreeSet::new(),
            pre_stmts: Vec::new(),
            temps: Vec::new(),
            boundary,
            fins: Vec::new(),
            fouts: Vec::new(),
            inouts: BTreeMap::new(),
            sv_items: String::new(),
            sv_wires: String::new(),
            sv_nets: 0,
            fprocs: BTreeSet::new(),
            fproc_bodies: Vec::new(),
            proc_slow: false,
            leaf_zero: false,
            leaf_vars: BTreeSet::new(),
            clocked: BTreeSet::new(),
            tx_keys: BTreeSet::new(),
            tx_defs: String::new(),
            pk_fns: BTreeSet::new(),
            cur_ret: None,
            pspecs: Vec::new(),
            pspec_keys: HashMap::new(),
            pspec_todo: Vec::new(),
            spec_env: None,
            spec_depth: 0,
            shaping: HashMap::new(),
            opts: super::VhdlOptions::default(),
        }
    }
}

/// The SV name of a VHDL object on the language boundary (a port or a
/// mirrored signal): escaped when it is an SV keyword.
fn port_ident(s: &str) -> String {
    let id = sv_ident(s);
    if crate::sv_parser::lexer::token::keyword(&id).is_some() {
        format!("\\{} ", id)
    } else {
        id
    }
}

pub(super) fn sv_ident(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

pub(super) fn sv_string(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 32 || (c as u32) > 126 => {
                let _ = write!(out, "\\{:03o}", c as u32 & 0xff);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

impl<'a> Lw<'a> {
    fn err(&mut self, loc: &Loc, msg: impl Into<String>) {
        let (f, l, c) = self.d.file_line(loc);
        self.errors
            .push(format!("{}:{}:{}: error: VHDL: {}", f, l, c, msg.into()));
    }

    fn warn(&self, loc: &Loc, msg: impl Into<String>) {
        let (f, l, c) = self.d.file_line(loc);
        crate::log_eprintln(&format!("{}:{}:{}: warning: VHDL: {}", f, l, c, msg.into()));
    }

    fn file_line(&self, loc: &Loc) -> (String, usize, usize) {
        // Paths as given on the command line (GHDL prints them so).
        let f = &self.d.files[loc.file];
        let (l, c) = f.line_col(loc.span.start);
        (f.path.clone(), l, c)
    }

    fn base(&self, t: TypeId) -> TypeId {
        self.d.base(t)
    }

    // ---- types ------------------------------------------------------------------------

    fn repr(&mut self, t: TypeId, loc: &Loc) -> Repr {
        let b = self.base(t);
        match &self.d.types[b].kind {
            TypeKind::Enum(lits) => {
                if lits.len() <= 256 {
                    Repr::U8
                } else {
                    Repr::U32
                }
            }
            TypeKind::Integer => {
                let r = self.d.scalar_range(b);
                let fits = r.is_some_and(|r| {
                    let (a, z) = (r.left.as_i64().unwrap_or(0), r.right.as_i64().unwrap_or(0));
                    a >= i32::MIN as i64
                        && z <= i32::MAX as i64
                        && z >= i32::MIN as i64
                        && a <= i32::MAX as i64
                });
                if fits { Repr::I32 } else { Repr::I64 }
            }
            TypeKind::UniversalInteger | TypeKind::Physical(_) => Repr::I64,
            TypeKind::Real | TypeKind::UniversalReal => Repr::Real,
            TypeKind::Array { .. } => match self.pk_of_env(t) {
                Some(pk) => pk,
                None => self.fat_repr(t, loc),
            },
            // An access value: a handle into the designated type's heap (0:
            // null, §5.4).
            TypeKind::Access(_) => Repr::I64,
            // A file object: its handle (files.rs).
            TypeKind::File(_) => Repr::I32,
            // An object of a protected type: a handle (see `prot_new`).
            TypeKind::Protected => Repr::I64,
            TypeKind::Record(fields) => {
                if let Some(n) = self.rec_types.get(&b) {
                    return Repr::Rec(n.clone());
                }
                let name = format!("vh_rec{}", b);
                self.rec_types.insert(b, name.clone());
                let mut s = String::from("  typedef struct {");
                let mut eqs = Vec::new();
                for (i, (_, ft)) in fields.clone().iter().enumerate() {
                    let r = self.repr(*ft, loc);
                    let _ = write!(s, " {} f{};", r.sv(), i);
                    eqs.push(self.eq_expr(&r, &format!("a.f{}", i), &format!("b.f{}", i)));
                }
                s.push_str(&format!(" }} {};\n", name));
                // Record equality, element by element (§9.2.3).
                let _ = writeln!(
                    s,
                    "  function automatic bit {n}_eq({n} a, {n} b);\n    return {};\n  endfunction",
                    if eqs.is_empty() {
                        "1".to_string()
                    } else {
                        eqs.join(" && ")
                    },
                    n = name
                );
                self.type_defs.push_str(&s);
                Repr::Rec(name)
            }
            _ => {
                self.err(
                    loc,
                    format!(
                        "type '{}' is not supported in simulation yet",
                        self.d.types[b].name
                    ),
                );
                Repr::I32
            }
        }
    }

    /// The struct representation of an array type, whatever its bounds
    /// (of a scalar type: its representation).
    fn fat_repr(&mut self, t: TypeId, loc: &Loc) -> Repr {
        let b = self.base(t);
        match &self.d.types[b].kind {
            TypeKind::Array { index, elem } => {
                // A multi-dimensional array is an array (first dimension)
                // of arrays of the remaining dimensions.
                let er = self.repr(*elem, loc);
                let logic = self.d.is_bit_or_bool(*elem);
                let mut r = er;
                for k in (0..index.len()).rev() {
                    let name = self.arr_type(&r);
                    if k == index.len() - 1 && logic {
                        self.logic_arrs.insert(name.clone());
                    }
                    r = Repr::Arr(name, Box::new(r));
                }
                r
            }
            _ => self.repr(t, loc),
        }
    }

    /// The heap of an access type's designated type (its key).
    fn heap(&mut self, acc: TypeId, loc: &Loc) -> String {
        let des = self.d.designated(acc).unwrap_or(acc);
        let r = self.repr(des, loc);
        let key = r.key();
        if self.heaps.insert(key.clone()) {
            let _ = write!(
                self.heap_defs,
                "  {t} vh_heap_{k}[longint];\n  longint vh_heap_{k}_n;\n  function automatic longint vh_new_{k}({t} v);\n    vh_heap_{k}_n++;\n    vh_heap_{k}[vh_heap_{k}_n] = v;\n    return vh_heap_{k}_n;\n  endfunction\n",
                t = r.sv(),
                k = key
            );
        }
        key
    }

    /// The array struct for elements represented as `er`, defined with its
    /// helpers on first use.
    fn arr_type(&mut self, er: &Repr) -> String {
        let name = format!("vh_a_{}", er.key());
        if self.arr_types.insert(name.clone()) {
            let eq = self.eq_expr(er, "x.d[i]", "y.d[i]");
            let scalar = er.is_scalar();
            let t = runtime::ARRAY_TEMPLATE
                .replace("EQ(x.d[i], y.d[i])", &eq)
                .replace(
                    "LT(x.d[i], y.d[i])",
                    if scalar { "x.d[i] < y.d[i]" } else { "0" },
                )
                .replace(
                    "GT(x.d[i], y.d[i])",
                    if scalar { "x.d[i] > y.d[i]" } else { "0" },
                )
                .replace("ARR", &name)
                .replace("ELEM", &er.sv());
            self.type_defs.push_str(&t);
        }
        name
    }

    /// The (left, dir, right) of a constrained array subtype, if static.
    fn static_bounds(&self, t: TypeId) -> Option<(i64, Dir, i64)> {
        let r = self.d.array_index_ranges(t)?;
        let sr = r.first()?.clone()?;
        Some((sr.left.as_i64()?, sr.dir, sr.right.as_i64()?))
    }

    /// The number of dimensions of an array type (0: not an array).
    fn ndims(&self, t: TypeId) -> usize {
        match &self.d.types[self.base(t)].kind {
            TypeKind::Array { index, .. } => index.len(),
            _ => 0,
        }
    }

    /// The static range of dimension `k` of a constrained array subtype.
    fn static_dim(&self, t: TypeId, k: usize) -> Option<StaticRange> {
        self.d.array_index_ranges(t)?.get(k)?.clone()
    }

    /// The bounds (left, right, dn) of dimension `k` of a constrained array
    /// subtype as SV expressions: static, or computed where the subtype is
    /// elaborated (§14.4.2.1).
    fn dim_bounds(&mut self, t: TypeId, k: usize) -> Option<(String, String, String)> {
        let cons = self.d.array_constraint(t)?;
        let hr = cons.get(k)?.clone()?;
        if let Some(sr) = &hr.static_val {
            return Some((
                self.scalar_lit(&sr.left, &Repr::I64),
                self.scalar_lit(&sr.right, &Repr::I64),
                ((sr.dir == Dir::Downto) as u8).to_string(),
            ));
        }
        Some(self.range_parts(&hr))
    }

    /// The array struct of each dimension (outermost first) of an array
    /// type, and the element representation.
    fn arr_levels(&mut self, t: TypeId, loc: &Loc) -> (Vec<String>, Repr) {
        let mut r = self.repr(t, loc);
        let mut levels = Vec::new();
        for _ in 0..self.ndims(t) {
            match r {
                Repr::Arr(n, e) => {
                    levels.push(n);
                    r = *e;
                }
                _ => break,
            }
        }
        (levels, r)
    }

    /// The left bound and direction of dimension `k`'s index subtype.
    fn index_left_dir_k(&self, arr: TypeId, k: usize) -> (i64, bool) {
        if let TypeKind::Array { index, .. } = &self.d.types[self.base(arr)].kind
            && let Some(it) = index.get(k)
            && let Some(sr) = self.d.scalar_range(*it)
        {
            return (sr.left.as_i64().unwrap_or(0), sr.dir == Dir::Downto);
        }
        (0, false)
    }

    /// An SV expression usable as a function argument: an assignment
    /// pattern goes through a temporary.
    fn as_arg(&mut self, x: String, sv_ty: &str) -> String {
        if !x.starts_with("'{") {
            return x;
        }
        self.tmp += 1;
        let n = format!("vh_e{}", self.tmp);
        self.pre_stmts
            .push((n.clone(), sv_ty.to_string(), format!("{} = {};", n, x)));
        n
    }

    /// The index subtype's left bound and direction (for concatenation
    /// results whose left operand is an element, §9.2.5).
    fn index_left_dir(&self, arr: TypeId) -> (i64, bool) {
        if let TypeKind::Array { index, .. } = &self.d.types[self.base(arr)].kind
            && let Some(sr) = self.d.scalar_range(index[0])
        {
            return (sr.left.as_i64().unwrap_or(0), sr.dir == Dir::Downto);
        }
        (0, false)
    }

    // ---- values ----------------------------------------------------------------------

    fn scalar_lit(&self, v: &Value, r: &Repr) -> String {
        match (v, r) {
            (Value::Real(f), _) => {
                if f.is_finite() {
                    format!("{:e}", f).replace("e", "e")
                } else if *f > 0.0 {
                    "1.0e308".into()
                } else {
                    "-1.0e308".into()
                }
            }
            (Value::Int(i) | Value::Phys(i), Repr::Real) => format!("{}.0", i),
            (Value::Int(i) | Value::Phys(i), _) => {
                if *i == i64::MIN {
                    "(-64'sd9223372036854775807 - 64'sd1)".into()
                } else if *i < 0 {
                    format!("(-64'sd{})", -(*i as i128))
                } else {
                    format!("64'sd{}", i)
                }
            }
            (Value::Enum(e), _) => format!("{}", e),
            _ => "0".into(),
        }
    }

    /// A static value of type `t` as SV text.
    fn value(&mut self, v: &Value, t: TypeId, loc: &Loc) -> String {
        let r = self.repr(t, loc);
        match (v, &r) {
            (Value::Array(av), Repr::Pk(w, n)) => {
                if av.elems.len() as i64 != *n {
                    let f = self.pk_fail_fn(*w, *n);
                    let (file, line, _) = self.file_line(loc);
                    return format!("{}({}, {})", f, sv_string(&file), line);
                }
                Self::pk_value(*w, av).unwrap_or_else(|| "0".into())
            }
            (Value::Array(av), Repr::Arr(..)) => self.value_arr(av, t, 0, loc),
            (Value::Record(vals), Repr::Rec(_)) => {
                let TypeKind::Record(fields) = self.d.types[self.base(t)].kind.clone() else {
                    return "'{default:0}".into();
                };
                let parts: Vec<String> = vals
                    .iter()
                    .zip(&fields)
                    .map(|(v, (_, ft))| self.value(v, *ft, loc))
                    .collect();
                self.rec_literal(t, &fields, &parts, loc)
            }
            _ => self.scalar_lit(v, &r),
        }
    }

    /// A static array value for dimension `k` of array type `t` (rows of a
    /// multi-dimensional array take the type's bounds of their dimension).
    fn value_arr(&mut self, av: &ArrayValue, t: TypeId, k: usize, loc: &Loc) -> String {
        let (levels, er) = self.arr_levels(t, loc);
        let n = levels.len();
        let (left, dir) = match self.static_dim(t, k) {
            Some(sr) if k > 0 => (sr.left.as_i64().unwrap_or(av.left), sr.dir),
            _ => (av.left, av.dir),
        };
        let name = levels[k].clone();
        let key = format!("{}:{}:{:?}:{:?}", name, left, dir, av.elems);
        if let Some(f) = self.lits.get(&key) {
            return format!("{}()", f);
        }
        let f = format!("vh_lit{}", self.lits.len());
        self.lits.insert(key, f.clone());
        let elem_sv = if k + 1 < n {
            levels[k + 1].clone()
        } else {
            er.sv()
        };
        let elem_t = self.d.element_subtype(t).unwrap_or(t);
        // Declarations first (IEEE 1800 §9.3.1), then the statements.
        let mut decls = String::new();
        let mut body = String::new();
        let _ = writeln!(decls, "  function automatic {} {}();\n    {} t[];", name, f, elem_sv);
        let _ = writeln!(body, "    t = new[{}];", av.elems.len());
        for (i, e) in av.elems.iter().enumerate() {
            let mark = self.pre_stmts.len();
            let ev = match e {
                Value::Array(sub) if k + 1 < n => self.value_arr(sub, t, k + 1, loc),
                _ => self.value(e, elem_t, loc),
            };
            // A record element is built in this function, not in the caller.
            for (name, ty, st) in self.pre_stmts.split_off(mark) {
                let _ = writeln!(decls, "    {} {};", ty, name);
                for line in st.lines() {
                    let _ = writeln!(body, "    {}", line);
                }
            }
            let _ = writeln!(body, "    t[{}] = {};", i, ev);
        }
        let mut body = decls + &body;
        let cnt = av.elems.len() as i64;
        let right = match dir {
            Dir::To => left + cnt - 1,
            Dir::Downto => left - cnt + 1,
        };
        let right = if cnt == 0 { av.right } else { right };
        let _ = writeln!(
            body,
            "    return {}_mk({}, {}, {}, t);\n  endfunction",
            name,
            self.scalar_lit(&Value::Int(left), &Repr::I64),
            self.scalar_lit(&Value::Int(right), &Repr::I64),
            (dir == Dir::Downto) as u8
        );
        self.lit_items.push_str(&body);
        format!("{}()", f)
    }

    /// Whether `t` stores a dynamic array, directly or in a record field
    /// (as the struct stores it: the field types as declared).
    fn contains_dyn_arr(&mut self, t: TypeId, loc: &Loc) -> bool {
        match self.repr(t, loc) {
            Repr::Arr(..) => true,
            Repr::Rec(_) => self
                .field_storage(t)
                .into_iter()
                .any(|ft| self.contains_dyn_arr(ft, loc)),
            _ => false,
        }
    }

    /// A record value. Packed records stay an assignment pattern. A record
    /// that holds a dynamic array is assigned field by field: when the
    /// module is instantiated from SystemVerilog, a pattern drops those
    /// members (the array arrives with the wrong bounds).
    fn rec_literal(
        &mut self,
        t: TypeId,
        fields: &[(String, TypeId)],
        parts: &[String],
        loc: &Loc,
    ) -> String {
        let dyn_arr = fields
            .iter()
            .any(|(_, ft)| self.contains_dyn_arr(*ft, loc));
        if !dyn_arr {
            return format!("'{{{}}}", parts.join(", "));
        }
        let sv = self.repr(t, loc).sv();
        self.rec_fields(sv, parts)
    }

    fn rec_fields(&mut self, sv_ty: String, parts: &[String]) -> String {
        self.tmp += 1;
        let agg = format!("vh_rd{}", self.tmp);
        let mut body = String::new();
        for (i, p) in parts.iter().enumerate() {
            let _ = writeln!(body, "{agg}.f{i} = {p};");
        }
        self.pre_stmts.push((agg.clone(), sv_ty, body));
        agg
    }

    /// The default (initial) value of type `t` (§14.4.2.5: T'LEFT, element
    /// by element).
    fn default_value(&mut self, t: TypeId, loc: &Loc) -> String {
        if matches!(self.d.types[self.base(t)].kind, TypeKind::Protected) {
            return self.prot_new(self.base(t), loc);
        }
        let r = self.repr(t, loc);
        match &r {
            Repr::Pk(w, n) => self.pk_default(t, *w, *n),
            Repr::Arr(name, _) => {
                let n = self.ndims(t);
                if !(0..n).all(|k| self.static_dim(t, k).is_some()) {
                    // Bounds computed where the object is elaborated.
                    return self.default_arr(t, 0, loc);
                }
                if let Some(f) = self.dflt.get(&t) {
                    return format!("{}()", f);
                }
                let f = format!("vh_dflt{}", t);
                self.dflt.insert(t, f.clone());
                let saved = std::mem::take(&mut self.pre_stmts);
                let v = self.default_arr(t, 0, loc);
                let mut decls = String::new();
                let mut stmts = String::new();
                for (tn, tt, st) in std::mem::replace(&mut self.pre_stmts, saved) {
                    let _ = writeln!(decls, "    {} {};", tt, tn);
                    let _ = writeln!(stmts, "    {}", st);
                }
                let _ = write!(
                    self.lit_items,
                    "  function automatic {} {}();\n{}{}    return {};\n  endfunction\n",
                    name, f, decls, stmts, v
                );
                format!("{}()", f)
            }
            Repr::Rec(_) => {
                // Each field's default in its (constrained) subtype, stored
                // as the struct member.
                let fields = self.d.record_fields(t);
                let storage = self.field_storage(t);
                if fields.is_empty() {
                    return "'{default:0}".into();
                }
                let mut parts = Vec::new();
                for ((_, ft), st) in fields.iter().zip(&storage) {
                    let v = self.default_value(*ft, loc);
                    let (fr, sr) = (self.repr(*ft, loc), self.repr(*st, loc));
                    let bsv = self.static_bounds(*ft).map(|b| self.bounds_sv(b));
                    parts.push(self.coerce(v, &fr, &sr, bsv, loc));
                }
                self.rec_literal(t, &fields, &parts, loc)
            }
            _ => {
                let sr = self.d.scalar_range(t);
                match sr {
                    Some(sr) => self.scalar_lit(&sr.left, &r),
                    None => "0".into(),
                }
            }
        }
    }

    /// The default value of a packed array of type `t`: T'LEFT of the
    /// element, n times (§14.4.2.5).
    fn pk_default(&self, t: TypeId, w: u32, n: i64) -> String {
        let et = self.d.element_subtype(t).unwrap_or(t);
        if let Some(bits) = self.record_default_bits(et) {
            let all = bits.repeat(n as usize);
            if all.bytes().all(|b| b == b'0') {
                return format!("{}'b0", w as i64 * n);
            }
            return format!("{}'b{}", all.len(), all);
        }
        let code = self
            .d
            .scalar_range(et)
            .and_then(|sr| sr.left.as_i64())
            .unwrap_or(0) as u32;
        Self::pk_lit(w, &vec![code; n as usize])
    }

    /// The default value of dimension `k` onwards of array type `t`.
    fn default_arr(&mut self, t: TypeId, k: usize, loc: &Loc) -> String {
        let (levels, er) = self.arr_levels(t, loc);
        let n = levels.len();
        let (e, e_sv) = if k + 1 < n {
            (self.default_arr(t, k + 1, loc), levels[k + 1].clone())
        } else {
            // In its (constrained) subtype, stored as the array stores it.
            let elem_t = self.d.element_subtype(t).unwrap_or(t);
            let v = self.default_value(elem_t, loc);
            let fr = self.repr(elem_t, loc);
            let bsv = self.static_bounds(elem_t).map(|b| self.bounds_sv(b));
            (self.coerce(v, &fr, &er, bsv, loc), er.sv())
        };
        let e = self.as_arg(e, &e_sv);
        let (l, r, dn) = self
            .dim_bounds(t, k)
            .unwrap_or_else(|| ("64'sd0".into(), "(-64'sd1)".into(), "0".into()));
        format!("{}_fill({}, {}, {}, {})", levels[k], l, r, dn, e)
    }

    // ---- names -----------------------------------------------------------------------

    fn obj_name(&mut self, o: ObjId) -> String {
        // An external name (§8.7): the object it denotes.
        if self.d.externals.contains_key(&o) && self.d.objects[o].kind == ObjKind::Constant {
            let Some((i, x)) = self.resolve_external(self.inst, o) else {
                let loc = self.d.objects[o].loc.clone();
                self.err(
                    &loc,
                    format!("no object at external path '{}'", self.d.objects[o].name),
                );
                return "0".into();
            };
            let saved = std::mem::replace(&mut self.inst, i);
            let n = self.obj_name(x);
            self.inst = saved;
            return n;
        }
        // A variable of a protected type's body: the current object's.
        if self.d.prot_vars.contains_key(&o) {
            let me = self.cur_self.clone().unwrap_or_else(|| "0".into());
            return format!("vh_pv{}[{}]", o, me);
        }
        let info = &self.d.objects[o];
        match info.kind {
            ObjKind::Signal | ObjKind::Port(_) => self.sig_read(o),
            // A signal parameter of a procedure lowered per call: the
            // actual signal.
            ObjKind::Param(ObjClass::Signal, _) if self.lookup_sig(self.inst, o).is_some() => {
                self.sig_read(o)
            }
            ObjKind::Param(..) => format!("p{}_{}", o, sv_ident(&info.name)),
            _ if self.inst == GLOBAL || self.pkg_objs.contains(&o) => {
                format!("vh_o{}_{}", o, sv_ident(&info.name))
            }
            _ => match self.owner_inst(self.inst, o) {
                0 => format!("vh_o{}_{}", o, sv_ident(&info.name)),
                i => format!("vh_o{}_{}_i{}", o, sv_ident(&info.name), i),
            },
        }
    }

    /// Whether a subprogram is declared in a package (lowered once) rather
    /// than in an architecture or process (lowered per instance).
    fn in_package(&self, s: SubId) -> bool {
        let path = &self.d.subprograms[s].path;
        let mut it = path.split('.');
        match (it.next(), it.next()) {
            (Some(l), Some(p)) => self
                .d
                .packages
                .contains_key(&(l.to_string(), p.to_string())),
            _ => false,
        }
    }

    fn sub_name(&self, s: SubId) -> String {
        let n = &self.d.subprograms[s].name;
        let clean: String = n
            .chars()
            .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        if self.inst == 0 || self.in_package(s) {
            format!("vh_f{}_{}", s, clean)
        } else {
            format!("vh_f{}_{}_i{}", s, clean, self.inst)
        }
    }

    // ---- expressions -----------------------------------------------------------------

    fn ex(&mut self, h: &HExpr) -> String {
        match &h.kind {
            HExprKind::Lit(v) => {
                if let (Value::Array(av), Repr::Pk(w, _)) = (v, self.erepr(h)) {
                    return Self::pk_value(w, av).unwrap_or_else(|| "0".into());
                }
                self.value(v, h.ty, &h.loc)
            }
            HExprKind::Obj(o) => {
                if let Some(v) = &self.d.objects[*o].static_val
                    && matches!(self.d.objects[*o].kind, ObjKind::Generic)
                {
                    return self.value(&v.clone(), h.ty, &h.loc);
                }
                self.obj_name(*o)
            }
            HExprKind::Qualified(x) => self.ex(x),
            // VHDL-2019 §9.1: `c1 ? v1 : (c2 ? v2 : last)`, only the
            // selected value evaluated; each value in the result's
            // representation.
            HExprKind::Cond(arms, last) => {
                let to = self.erepr(h);
                let mut out = String::new();
                let mut open = 0;
                for (c, v) in arms {
                    match self.static_cond(c) {
                        Some(false) => continue,
                        Some(true) => {
                            out.push_str(&self.ex_as(v, &to));
                            out.push_str(&")".repeat(open));
                            return out;
                        }
                        None => {
                            let cv = self.ex(c);
                            let vv = self.ex_as(v, &to);
                            let _ = write!(out, "(({}) ? ({}) : ", cv, vv);
                            open += 1;
                        }
                    }
                }
                out.push_str(&self.ex_as(last, &to));
                out.push_str(&")".repeat(open));
                out
            }
            HExprKind::Convert(x) => self.convert(x, h.ty, &h.loc),
            HExprKind::Call(s, args) => self.call(*s, args, h),
            HExprKind::Index(b, idx) => {
                if idx.len() == 1
                    && let Some(s) = self.packed_field_elem_expr(b, &idx[0])
                {
                    return s;
                }
                // An element of a slice of a packed value: one select of
                // the slice's base (a select of a select is not SV).
                let (b, extra) = self.pk_slice_base(b);
                let mut cur = self.ex(b);
                let mut cr = self.erepr(b);
                let shape0 = match &extra {
                    Some((_, sb)) => Some(*sb),
                    None => self.shape(b),
                };
                let (f, l, _) = self.file_line(&h.loc);
                // A call result is evaluated once, through `_at`.
                let mut call = !Self::selectable(&cur);
                for (k, ix) in idx.iter().enumerate() {
                    let i = self.ex(ix);
                    match cr.clone() {
                        Repr::Pk(w, n) => {
                            let bnd = if k == 0 { shape0 } else { None }
                                .unwrap_or((n - 1, Dir::Downto, 0));
                            let off = self.pk_off(&i, bnd, &h.loc);
                            let off = Self::add_off(extra.as_ref().map(|e| e.0).unwrap_or(0), &off);
                            let base = self.as_selectable(cur, &Repr::Pk(w, n));
                            cur = Self::pk_sel(&base, w, n, &off);
                            cr = Repr::U8;
                        }
                        Repr::Arr(name, er) => {
                            // The object's own bounds when static, as a
                            // write takes them: a port's formal bounds,
                            // whatever the actual's (§6.5.6.3).
                            let sb = if k == 0 {
                                shape0
                            } else {
                                self.static_dim(b.ty, k).and_then(|sr| {
                                    Some((sr.left.as_i64()?, sr.dir, sr.right.as_i64()?))
                                })
                            };
                            // Past the first dimension, bounds known only at
                            // run time are read from the element reached so
                            // far: inline, that prefix would be written out
                            // for the element and for each bound, four times
                            // per dimension. It is evaluated once instead.
                            if k > 0 && sb.is_none() {
                                call = true;
                            }
                            cur = if call {
                                format!("{}_at({}, {}, {}, {})", name, cur, i, sv_string(&f), l)
                            } else if let Some(sb) = sb {
                                let off = self.pk_off(&i, sb, &h.loc);
                                format!("{}.d[{}]", cur, off)
                            } else {
                                format!(
                                    "{c}.d[vh_ix({i}, {c}.l, {c}.r, {c}.dn, {f}, {l})]",
                                    c = cur,
                                    i = i,
                                    f = sv_string(&f),
                                    l = l
                                )
                            };
                            cr = *er;
                        }
                        _ => break,
                    }
                }
                cur
            }
            HExprKind::Slice(b, r) => {
                let base = self.ex(b);
                let br = self.erepr(b);
                let (f, l, _) = self.file_line(&h.loc);
                if let Repr::Pk(w, n) = br {
                    let bb = self.shape(b).unwrap_or((n - 1, Dir::Downto, 0));
                    if let Some(sb) = self.range_bounds(r) {
                        let len = bounds_len(sb);
                        if len == 0 {
                            // A null slice: an empty struct.
                            let name = self.arr_name(h.ty, &h.loc);
                            return format!(
                                "{}_new({}, {}, 0)",
                                name,
                                self.scalar_lit(&Value::Int(sb.0), &Repr::I64),
                                (sb.1 == Dir::Downto) as u8
                            );
                        }
                        let off = match bb.1 {
                            Dir::To => sb.0 - bb.0,
                            Dir::Downto => bb.0 - sb.0,
                        };
                        if sb.1 == bb.1 && off >= 0 && off + len <= n {
                            let base = self.as_selectable(base, &br);
                            return Self::pk_part(&base, w, n, off, len);
                        }
                        // Outside the array or against its direction: the
                        // bound check failure.
                        let fail = self.pk_fail_fn(w, len);
                        return format!("{}({}, {})", fail, sv_string(&f), l);
                    }
                }
                // Bounds known at run time: a slice of the struct.
                let fat = self.fat_repr(b.ty, &h.loc);
                let Repr::Arr(name, _) = fat.clone() else {
                    return "0".into();
                };
                if let Repr::Pk(w, n) = br
                    && let Some(bb) = self.shape(b)
                    && let TypeKind::Array { elem, .. } = &self.d.types[self.base(b.ty)].kind
                    && self.pack_elem(*elem).is_some()
                {
                    // Only the elements of the slice leave the vector.
                    let func = self.pk_slice_fn(&name, w, n);
                    let (bl, _, bdn) = self.bounds_sv(bb);
                    let (left, right, dn) = self.range_parts(r);
                    return format!(
                        "{func}({base}, {bl}, {bdn}, {left}, {right}, {dn}, {}, {l})",
                        sv_string(&f)
                    );
                }
                let bsv = self.shape(b).map(|x| self.bounds_sv(x));
                let base = self.coerce(base, &br, &fat, bsv, &h.loc);
                let (left, right, dn) = self.range_parts(r);
                format!(
                    "{}_slice({}, {}, {}, {}, {}, {})",
                    name,
                    base,
                    left,
                    right,
                    dn,
                    sv_string(&f),
                    l
                )
            }
            HExprKind::Field(b, i) => {
                if let Some(s) = self.packed_field_expr(b, *i) {
                    return s;
                }
                format!("{}.f{}", self.ex(b), i)
            }
            HExprKind::ArrayAgg(items) => self.array_agg(items, h),
            HExprKind::RecordAgg(vals) => {
                // Built field by field into a temporary (a pattern of
                // struct-valued members is not copied reliably by the
                // simulator).
                let storage = self.field_storage(h.ty);
                let mut parts = Vec::new();
                for (v, st) in vals.iter().zip(&storage) {
                    let fr = self.repr(*st, &h.loc);
                    parts.push(self.ex_as(v, &fr));
                }
                let t = self.repr(h.ty, &h.loc).sv();
                self.tmp += 1;
                let agg = format!("vh_rag{}", self.tmp);
                let mut body = String::new();
                for (i, p) in parts.iter().enumerate() {
                    let _ = writeln!(body, "{}.f{} = {};", agg, i, p);
                }
                self.pre_stmts.push((agg.clone(), t, body));
                agg
            }
            HExprKind::Attr(name, prefix, param) => self.attr(name, prefix, param.as_deref(), h),
            HExprKind::Deref(p) => {
                let key = self.heap(p.ty, &h.loc);
                let pv = self.ex(p);
                let (f, l, _) = self.file_line(&h.loc);
                format!("vh_heap_{}[vh_nn({}, {}, {})]", key, pv, sv_string(&f), l)
            }
            HExprKind::New(v) => {
                let key = self.heap(h.ty, &h.loc);
                let des = self.d.designated(h.ty).unwrap_or(h.ty);
                let x = match v {
                    Some(v) => {
                        let target = HExpr {
                            kind: HExprKind::Lit(Value::Null),
                            ty: des,
                            loc: v.loc.clone(),
                        };
                        self.store_value_init(&target, v)
                    }
                    None => self.default_value(des, &h.loc),
                };
                let r = self.repr(des, &h.loc);
                let x = self.as_arg(x, &r.sv());
                format!("vh_new_{}({})", key, x)
            }
            HExprKind::NewOf(st) => {
                let key = self.heap(h.ty, &h.loc);
                let x = self.default_value(*st, &h.loc);
                let r = self.repr(*st, &h.loc);
                let x = self.as_arg(x, &r.sv());
                format!("vh_new_{}({})", key, x)
            }
        }
    }

    fn range_parts(&mut self, r: &HRange) -> (String, String, String) {
        if let Some(b) = self.range_bounds(r) {
            return self.bounds_sv(b);
        }
        if let Some((o, dim, rev)) = &r.of_obj {
            let _ = dim;
            let fat = self.fat_repr(o.ty, &o.loc);
            let b = self.ex_as(o, &fat);
            return if *rev {
                (format!("{}.r", b), format!("{}.l", b), format!("!{}.dn", b))
            } else {
                (format!("{}.l", b), format!("{}.r", b), format!("{}.dn", b))
            };
        }
        let l = self.ex(&r.left);
        let rr = self.ex(&r.right);
        (l, rr, ((r.dir == Dir::Downto) as u8).to_string())
    }

    fn convert(&mut self, x: &HExpr, to: TypeId, loc: &Loc) -> String {
        let (fb, tb) = (self.base(x.ty), self.base(to));
        // Closely related arrays (§9.3.6): to a constrained subtype, its
        // bounds (lengths must match); else the operand's.
        if self.ndims(tb) == 1 {
            let tr = if self.constrained_dim0(to) {
                self.repr(to, loc)
            } else {
                self.erepr(x)
            };
            match tr {
                Repr::Pk(..) => return self.ex_as(x, &tr),
                Repr::Arr(ref name, _) => {
                    let v = self.ex_as(x, &tr);
                    if let Some((l, r, dn)) = self.dim_bounds(to, 0) {
                        let (f, line, _) = self.file_line(loc);
                        return format!(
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
                    return v;
                }
                _ => {}
            }
        }
        let v = self.ex(x);
        if self.d.is_real(tb) && !self.d.is_real(fb) {
            return format!("real'({})", v);
        }
        if self.d.is_integer(tb) && self.d.is_real(fb) {
            return self.checked_int(format!("vh_rtoi({})", v), to, loc);
        }
        if self.d.is_integer(tb) && self.d.is_integer(fb) {
            return self.checked_int(v, to, loc);
        }
        v
    }

    /// Check an integer value against the (static) range of `t`.
    fn checked_int(&mut self, v: String, t: TypeId, loc: &Loc) -> String {
        match self.d.scalar_range(t) {
            Some(sr) => {
                let (lo, hi) = match sr.dir {
                    Dir::To => (
                        sr.left.as_i64().unwrap_or(0),
                        sr.right.as_i64().unwrap_or(0),
                    ),
                    Dir::Downto => (
                        sr.right.as_i64().unwrap_or(0),
                        sr.left.as_i64().unwrap_or(0),
                    ),
                };
                if lo == i64::MIN && hi == i64::MAX {
                    return v;
                }
                let (f, l, _) = self.file_line(loc);
                format!(
                    "vh_chk({}, {}, {}, {}, {})",
                    v,
                    self.scalar_lit(&Value::Int(lo), &Repr::I64),
                    self.scalar_lit(&Value::Int(hi), &Repr::I64),
                    sv_string(&f),
                    l
                )
            }
            None => v,
        }
    }

    fn call(&mut self, s: SubId, args: &[HExpr], h: &HExpr) -> String {
        let info = &self.d.subprograms[s];
        match info.builtin.clone() {
            Some(Builtin::Op(op)) => self.builtin_op(&op, s, args, h),
            Some(Builtin::MinMax(max)) => {
                if args.len() == 2 {
                    let (a, b) = (self.ex(&args[0]), self.ex(&args[1]));
                    format!(
                        "(({}) {} ({}) ? ({}) : ({}))",
                        a,
                        if max { ">" } else { "<" },
                        b,
                        a,
                        b
                    )
                } else {
                    self.err(&h.loc, "MINIMUM/MAXIMUM of an array is not supported yet");
                    "0".into()
                }
            }
            Some(Builtin::ToString) => self.image(&args[0], args[0].ty, false),
            Some(Builtin::BitString(w)) => {
                let x = self.ex_fat(&args[0]);
                format!("vh_bvstr({}, {})", x, w)
            }
            Some(Builtin::RisingEdge) | Some(Builtin::FallingEdge) => {
                let a = &args[0];
                let one = matches!(info.builtin, Some(Builtin::RisingEdge));
                self.mark_clocked();
                let Some(ev) = self.sig_attr(a, "event") else {
                    self.err(&h.loc, "rising_edge/falling_edge needs a signal");
                    return "0".into();
                };
                let v = self.ex(a);
                format!("({} && {} == {})", ev, v, one as u8)
            }
            Some(Builtin::Now) => "vh_now".into(),
            Some(Builtin::EndFile) => self.endfile(&args[0]),
            Some(Builtin::Native(n)) if n == "textio.justify" => {
                self.textio = true;
                let a: Vec<String> = args.iter().map(|x| self.ex(x)).collect();
                format!("vh_tio_justify({}, {}, {})", a[0], a[1], a[2])
            }
            Some(Builtin::Native(n)) if n.starts_with("env.") => {
                self.env_func(&n["env.".len()..], args, h)
            }
            Some(Builtin::Native(n)) if n.starts_with("reflection.") => {
                self.rf_method(&n["reflection.".len()..], args, h)
            }
            // VHDL-2019 §5.5.2 file operations.
            Some(Builtin::Native(n)) if n.starts_with("file.") => {
                self.files = true;
                let f = self.ex(&args[0]);
                match &n["file.".len()..] {
                    "state" => format!("vh_fstate({})", f),
                    "mode" => format!("vh_fmodeof({})", f),
                    "position" => format!("vh_fpos({})", f),
                    "size" => format!("vh_fsize({})", f),
                    _ => format!("vh_fcanseek({})", f),
                }
            }
            Some(Builtin::Native(n)) => {
                self.err(&h.loc, format!("'{}' is not supported yet", n));
                "0".into()
            }
            Some(_) => {
                self.err(&h.loc, format!("'{}' is not supported yet", info.name));
                "0".into()
            }
            None => {
                if let Some(x) = self.intrinsic(s, args, h) {
                    return x;
                }
                if let Some(k) = self.try_specialise(s, args) {
                    let a = self.pspec_args(k, args);
                    return format!("{}({})", self.pspecs[k].name, a.join(", "));
                }
                self.need_sub(s);
                let params = self.d.subprograms[s].params.clone();
                let mut a = Vec::new();
                for (p, x) in params.iter().zip(args) {
                    a.extend(self.arg_values(*p, x));
                }
                a.extend(self.capture_args(s));
                format!("{}({})", self.sub_name(s), a.join(", "))
            }
        }
    }

    /// A STD.ENV function without a VHDL body (VHDL-2019 §16.5): the tool's
    /// identity, the call's source location, the environment, time, the
    /// file system (through `$__vh_os`) and the assertion state.
    fn env_func(&mut self, name: &str, args: &[HExpr], h: &HExpr) -> String {
        let string = self.ndims(h.ty) == 1;
        let line = matches!(self.d.types[self.base(h.ty)].kind, TypeKind::Access(_));
        // A string result, or a LINE (an allocated string; null for "").
        let text = |lw: &mut Self, v: String| -> String {
            if line {
                let k = lw.heap(h.ty, &h.loc);
                format!("((vh_sv({v}) == \"\") ? 64'sd0 : vh_new_{k}({v}))", v = v, k = k)
            } else {
                v
            }
        };
        let arg = |lw: &mut Self, i: usize| -> String {
            let a = lw.ex_fat(&args[i]);
            format!("vh_sv({})", a)
        };
        let lit = |v: &str| format!("vh_str({})", sv_string(v));
        match name {
            "vhdl_version" => lit(match self.d.revision {
                crate::vhdl::VhdlStd::V2008 => "2008",
                crate::vhdl::VhdlStd::V2019 => "2019",
            }),
            "tool_type" => lit(crate::vhdl::TOOL_TYPE),
            "tool_vendor" => lit(crate::vhdl::TOOL_VENDOR),
            "tool_name" => lit(crate::vhdl::TOOL_NAME),
            "tool_edition" => lit(crate::vhdl::TOOL_EDITION),
            "tool_version" => lit(crate::vhdl::TOOL_VERSION),
            "resolution_limit" => "64'sd1".into(),
            "file_name" | "file_path" | "file_line" => {
                let path = self.d.files[h.loc.file].path.clone();
                let p = std::path::Path::new(&path);
                let v = match name {
                    "file_name" => p
                        .file_name()
                        .map(|n| n.to_string_lossy().into_owned())
                        .unwrap_or_default(),
                    "file_path" => {
                        let dir = match p.parent() {
                            Some(d) if !d.as_os_str().is_empty() => d.to_path_buf(),
                            _ => std::path::PathBuf::from("."),
                        };
                        std::fs::canonicalize(&dir)
                            .unwrap_or(dir)
                            .to_string_lossy()
                            .into_owned()
                    }
                    _ => {
                        let (_, l, _) = self.file_line(&h.loc);
                        if !string && !line {
                            return format!("{}", l);
                        }
                        l.to_string()
                    }
                };
                let v = lit(&v);
                text(self, v)
            }
            "getenv" => {
                let a = arg(self, 0);
                let v = format!("vh_str($__vh_os(\"getenv\", {}))", a);
                text(self, v)
            }
            "epoch" => "vh_os_real(\"epoch\", \"\")".into(),
            "xezim_tz_offset" => {
                let t = self.ex(&args[0]);
                format!("vh_os_real(\"tzoffset\", $sformatf(\"%0f\", {}))", t)
            }
            "dir_itemexists" | "dir_itemisdir" | "dir_itemisfile" => {
                let a = arg(self, 0);
                let op = &name["dir_item".len()..];
                format!("vh_os_int({}, {})", sv_string(op), a)
            }
            "dir_workingdir" if args.is_empty() => "vh_str($__vh_os(\"cwd\", \"\"))".into(),
            "dir_workingdir" => {
                let a = arg(self, 0);
                format!("vh_os_status(\"chdir\", {}, \"ok,notfound,notdir,denied,error\")", a)
            }
            "dir_createdir" => {
                let a = arg(self, 0);
                let parents = args.get(1).map(|p| self.ex(p)).unwrap_or_else(|| "0".into());
                format!(
                    "vh_os_status(({}) ? \"mkdirs\" : \"mkdir\", {}, \"ok,exists,denied,error\")",
                    parents, a
                )
            }
            "dir_deletedir" => {
                let a = arg(self, 0);
                let rec = args.get(1).map(|p| self.ex(p)).unwrap_or_else(|| "0".into());
                format!(
                    "vh_os_status(({}) ? \"rmdirs\" : \"rmdir\", {}, \"ok,notdir,notempty,denied,error\")",
                    rec, a
                )
            }
            "dir_deletefile" => {
                let a = arg(self, 0);
                format!("vh_os_status(\"rm\", {}, \"ok,notfound,denied,error\")", a)
            }
            // Assertion violations: with a level, of that severity; without,
            // of any (failed: of severity error or failure).
            "isvhdlassertfailed" if args.is_empty() => "((vh_acnt[2] + vh_acnt[3]) > 0)".into(),
            "isvhdlassertfailed" => format!("(vh_acnt[{}] > 0)", self.ex(&args[0])),
            "getvhdlassertcount" if args.is_empty() => {
                "(vh_acnt[0] + vh_acnt[1] + vh_acnt[2] + vh_acnt[3])".into()
            }
            "getvhdlassertcount" => format!("vh_acnt[{}]", self.ex(&args[0])),
            "getvhdlassertenable" => format!("(!vh_adis[{}])", self.ex(&args[0])),
            "getvhdlreadseverity" => "vh_rdsev".into(),
            // No PSL: nothing failed or was covered.
            "pslassertfailed" | "psliscovered" | "pslisassertcovered" => "0".into(),
            "getpslcoverassert" => "1".into(),
            _ => {
                self.err(&h.loc, format!("'std.env.{}' is not supported yet", name));
                "0".into()
            }
        }
    }

    /// A STD.ENV procedure without a VHDL body (VHDL-2019 §16.5); `None`
    /// when it is not supported.
    fn env_proc(&mut self, name: &str, args: &[HExpr], ind: usize, loc: &Loc) -> Option<String> {
        let pad = " ".repeat(ind);
        let arg = |lw: &mut Self, i: usize| -> String {
            let a = lw.ex_fat(&args[i]);
            format!("vh_sv({})", a)
        };
        Some(match name {
            "clearvhdlassert" => format!("{}for (int i = 0; i < 4; i++) vh_acnt[i] = 0;\n", pad),
            "setvhdlassertenable" if args.len() == 1 => {
                let e = self.ex(&args[0]);
                format!("{}for (int i = 0; i < 4; i++) vh_adis[i] = !({});\n", pad, e)
            }
            "setvhdlassertenable" => {
                let (l, e) = (self.ex(&args[0]), self.ex(&args[1]));
                format!("{}vh_adis[{}] = !({});\n", pad, l, e)
            }
            "setvhdlreadseverity" => {
                let l = self.ex(&args[0]);
                format!("{}vh_rdsev = {};\n", pad, l)
            }
            "setpslcoverassert" | "clearpslstate" => String::new(),
            // DIR_OPEN(Dir, Path, Status): the directory's canonical name and
            // its items (sorted, with "." and ".."). DIR_CLOSE leaves Dir.
            "dir_open" => {
                let f = self.dir_open_fn(args[0].ty, loc);
                let a = arg(self, 1);
                let d = self.ex(&args[0]);
                let v = format!("{}({}, {})", f, a, d);
                self.assign_to(&args[2], v, ind)
            }
            "dir_close" => String::new(),
            "dir_workingdir" => {
                let a = arg(self, 0);
                let v = format!("vh_os_status(\"chdir\", {}, \"ok,notfound,notdir,denied,error\")", a);
                self.assign_to(&args[1], v, ind)
            }
            "dir_createdir" => {
                let a = arg(self, 0);
                let (parents, st) = if args.len() == 3 {
                    (self.ex(&args[1]), &args[2])
                } else {
                    ("0".to_string(), &args[1])
                };
                let v = format!(
                    "vh_os_status(({}) ? \"mkdirs\" : \"mkdir\", {}, \"ok,exists,denied,error\")",
                    parents, a
                );
                self.assign_to(st, v, ind)
            }
            "dir_deletedir" => {
                let a = arg(self, 0);
                let (rec, st) = if args.len() == 3 {
                    (self.ex(&args[1]), &args[2])
                } else {
                    ("0".to_string(), &args[1])
                };
                let v = format!(
                    "vh_os_status(({}) ? \"rmdirs\" : \"rmdir\", {}, \"ok,notdir,notempty,denied,error\")",
                    rec, a
                );
                self.assign_to(st, v, ind)
            }
            "dir_deletefile" => {
                let a = arg(self, 0);
                let v = format!("vh_os_status(\"rm\", {}, \"ok,notfound,denied,error\")", a);
                self.assign_to(&args[1], v, ind)
            }
            _ => return None,
        })
    }

    /// The SV function of DIR_OPEN for record type `t` (DIRECTORY): fills
    /// it and returns the DIR_OPEN_STATUS position.
    fn dir_open_fn(&mut self, t: TypeId, loc: &Loc) -> String {
        let f = "vh_diropen".to_string();
        if self.lits.contains_key(&f) {
            return f;
        }
        self.lits.insert(f.clone(), f.clone());
        let storage = self.field_storage(t);
        let (Some(line_t), Some(items_t)) = (storage.first().copied(), storage.get(1).copied()) else {
            self.err(loc, "DIR_OPEN of this type is not supported");
            return f;
        };
        let k0 = self.heap(line_t, loc);
        let k1 = self.heap(items_t, loc);
        let lv = self.d.designated(items_t).unwrap_or(items_t);
        let arr = self.arr_name(lv, loc);
        let elem = match &self.d.types[self.base(lv)].kind {
            TypeKind::Array { elem, .. } => *elem,
            _ => line_t,
        };
        let er = self.repr(elem, loc).sv();
        let rec = self.repr(t, loc).sv();
        let _ = write!(
            self.lit_items,
            "  function automatic int {f}(string path, output {rec} d);\n    string names, cur, q[$];\n    {er} t[];\n    if ($__vh_os(\"exists\", path) != \"1\") return 1;\n    if ($__vh_os(\"isdir\", path) != \"1\") return 2;\n    names = $__vh_os(\"list\", path);\n    cur = \"\";\n    for (int i = 0; i <= names.len(); i++) begin\n      if (i == names.len() || names.getc(i) == 10) begin\n        if (cur != \"\") q.push_back(cur);\n        cur = \"\";\n      end else cur = {{cur, string'(byte'(names.getc(i)))}};\n    end\n    t = new[q.size()];\n    foreach (q[i]) t[i] = vh_new_{k0}(vh_str(q[i]));\n    d.f0 = vh_new_{k0}(vh_str($__vh_os(\"canonical\", path)));\n    d.f1 = vh_new_{k1}({arr}_from(0, 0, t));\n    return 0;\n  endfunction\n",
            f = f,
            rec = rec,
            er = er,
            k0 = k0,
            k1 = k1,
            arr = arr
        );
        f
    }

    fn need_sub(&mut self, s: SubId) {
        let k = (s, if self.in_package(s) { 0 } else { self.inst });
        if !self.subs_done.contains(&k) && !self.subs_todo.contains(&k) {
            self.subs_todo.push(k);
        }
    }

    fn arr_name(&mut self, t: TypeId, loc: &Loc) -> String {
        match self.repr(t, loc) {
            Repr::Arr(n, _) => n,
            _ => "vh_a_u8".into(),
        }
    }

    fn builtin_op(&mut self, op: &str, s: SubId, args: &[HExpr], h: &HExpr) -> String {
        let params = self.d.subprograms[s].params.clone();
        let pt: Vec<TypeId> = params.iter().map(|p| self.d.objects[*p].ty).collect();
        let ty = h.ty;
        let loc = h.loc.clone();
        let is_arr =
            |lw: &Self, t: TypeId| matches!(lw.d.types[lw.base(t)].kind, TypeKind::Array { .. });
        if args.len() == 1 {
            return match op {
                "not" if is_arr(self, pt[0]) => match self.erepr(h) {
                    Repr::Pk(1, n) => {
                        let x = self.ex_as(&args[0], &Repr::Pk(1, n));
                        format!("(~({}))", x)
                    }
                    _ => {
                        let x = self.ex_fat(&args[0]);
                        format!("{}_not({})", self.arr_name(pt[0], &loc), x)
                    }
                },
                _ => {
                    let x = self.ex(&args[0]);
                    match op {
                        "-" => self.arith(format!("-({})", x), ty, &loc),
                        "+" => x.clone(),
                        "abs" => {
                            self.arith(format!("((({x}) < 0) ? -({x}) : ({x}))", x = x), ty, &loc)
                        }
                        "not" => format!("(({}) == 0)", x),
                        "??" => format!("(({}) == 1)", x),
                        _ => {
                            self.err(&loc, format!("operator \"{}\" is not supported yet", op));
                            "0".into()
                        }
                    }
                }
            };
        }
        if op.starts_with('?') {
            let (x, y) = if is_arr(self, pt[0]) {
                (self.ex_fat(&args[0]), self.ex_fat(&args[1]))
            } else {
                (self.ex(&args[0]), self.ex(&args[1]))
            };
            return self.matching_op(op, pt[0], &x, &y, &loc);
        }
        let real = self.d.is_real(self.base(pt[0])) || self.d.is_real(self.base(pt[1]));
        match op {
            "=" | "/=" => {
                let eq = self.eq_args(&args[0], &args[1]);
                if op == "=" { eq } else { format!("!{}", eq) }
            }
            "<" | "<=" | ">" | ">=" if is_arr(self, pt[0]) => {
                // Packed values of one length compare as numbers: the left
                // element is the most significant (§9.2.3).
                let (r0, r1) = (self.erepr(&args[0]), self.erepr(&args[1]));
                let (x, y) = match (&r0, &r1) {
                    (Repr::Pk(w, n), Repr::Pk(w2, n2)) if w == w2 && n == n2 => {
                        let (x, y) = (self.ex(&args[0]), self.ex(&args[1]));
                        return format!("(({}) {} ({}))", x, op, y);
                    }
                    _ => (self.ex_fat(&args[0]), self.ex_fat(&args[1])),
                };
                let n = self.arr_name(pt[0], &loc);
                match op {
                    "<" => format!("{}_lt({}, {})", n, x, y),
                    ">" => format!("{}_lt({}, {})", n, y, x),
                    "<=" => format!("!{}_lt({}, {})", n, y, x),
                    _ => format!("!{}_lt({}, {})", n, x, y),
                }
            }
            "<" | "<=" | ">" | ">=" => {
                let (x, y) = (self.ex(&args[0]), self.ex(&args[1]));
                format!("(({}) {} ({}))", x, op, y)
            }
            "and" | "or" | "nand" | "nor" | "xor" | "xnor"
                if is_arr(self, pt[0]) && is_arr(self, pt[1]) =>
            {
                if let Repr::Pk(1, n) = self.erepr(h) {
                    let r = Repr::Pk(1, n);
                    let (x, y) = (self.ex_as(&args[0], &r), self.ex_as(&args[1], &r));
                    return match op {
                        "and" => format!("(({}) & ({}))", x, y),
                        "or" => format!("(({}) | ({}))", x, y),
                        "xor" => format!("(({}) ^ ({}))", x, y),
                        "nand" => format!("(~(({}) & ({})))", x, y),
                        "nor" => format!("(~(({}) | ({})))", x, y),
                        _ => format!("(~(({}) ^ ({})))", x, y),
                    };
                }
                let code = ["and", "or", "nand", "nor", "xor", "xnor"]
                    .iter()
                    .position(|o| *o == op)
                    .unwrap();
                let (f, l, _) = self.file_line(&loc);
                let (x, y) = (self.ex_fat(&args[0]), self.ex_fat(&args[1]));
                format!(
                    "{}_lop({}, {}, {}, {}, {})",
                    self.arr_name(pt[0], &loc),
                    x,
                    y,
                    code,
                    sv_string(&f),
                    l
                )
            }
            "and" | "or" | "nand" | "nor" | "xor" | "xnor" => {
                // BIT/BOOLEAN `and`, `or`, `nand`, `nor` evaluate the right
                // operand only when needed (§9.2.2).
                let mut x = self.ex(&args[0]);
                let mark = self.pre_stmts.len();
                let y = self.ex(&args[1]);
                if self.pre_stmts.len() > mark && !matches!(op, "xor" | "xnor") {
                    // So are the temporaries of the right operand.
                    let right = self.pre_stmts.split_off(mark);
                    self.tmp += 1;
                    let left = format!("vh_l{}", self.tmp);
                    let store = format!("{} = ({}) != 0;", left, x);
                    self.pre_stmts.push((left.clone(), "bit".into(), store));
                    let not = if matches!(op, "or" | "nor") { "!" } else { "" };
                    for (n, ty, st) in right {
                        let st = format!("if ({}{}) begin\n{}\nend", not, left, st.trim_end());
                        self.pre_stmts.push((n, ty, st));
                    }
                    x = left;
                }
                match op {
                    "and" => format!("(({}) && ({}))", x, y),
                    "or" => format!("(({}) || ({}))", x, y),
                    "xor" => format!("(({}) ^ ({}))", x, y),
                    "nand" => format!("!(({}) && ({}))", x, y),
                    "nor" => format!("!(({}) || ({}))", x, y),
                    _ => format!("!(({}) ^ ({}))", x, y),
                }
            }
            "&" => {
                let arrs = (is_arr(self, pt[0]), is_arr(self, pt[1]));
                if let Repr::Pk(w, n) = self.erepr(h) {
                    let len = |lw: &mut Self, x: &HExpr| lw.shape(x).map(bounds_len).unwrap_or(0);
                    return match arrs {
                        (true, true) => {
                            let (na, nb) = (len(self, &args[0]), len(self, &args[1]));
                            if na == 0 {
                                return self.ex_as(&args[1], &Repr::Pk(w, n));
                            }
                            if nb == 0 {
                                return self.ex_as(&args[0], &Repr::Pk(w, n));
                            }
                            let x = self.ex_as(&args[0], &Repr::Pk(w, na));
                            let y = self.ex_as(&args[1], &Repr::Pk(w, nb));
                            format!("{{{}, {}}}", x, y)
                        }
                        (true, false) => {
                            let na = len(self, &args[0]);
                            let e = self.ex(&args[1]);
                            if na == 0 {
                                let f = self.pk_cat_fn("e", w, 1);
                                return format!("{}({})", f, e);
                            }
                            let x = self.ex_as(&args[0], &Repr::Pk(w, na));
                            let f = self.pk_cat_fn("ae", w, na);
                            format!("{}({}, {})", f, x, e)
                        }
                        (false, true) => {
                            let nb = len(self, &args[1]);
                            let e = self.ex(&args[0]);
                            if nb == 0 {
                                let f = self.pk_cat_fn("e", w, 1);
                                return format!("{}({})", f, e);
                            }
                            let y = self.ex_as(&args[1], &Repr::Pk(w, nb));
                            let f = self.pk_cat_fn("ea", w, nb);
                            format!("{}({}, {})", f, e, y)
                        }
                        (false, false) => {
                            let (e, g) = (self.ex(&args[0]), self.ex(&args[1]));
                            let f = self.pk_cat_fn("ee", w, 1);
                            format!("{}({}, {})", f, e, g)
                        }
                    };
                }
                let n = self.arr_name(ty, &loc);
                let (il, idn) = self.index_left_dir(ty);
                let il = self.scalar_lit(&Value::Int(il), &Repr::I64);
                let x = if arrs.0 { self.ex_fat(&args[0]) } else { self.ex(&args[0]) };
                let y = if arrs.1 { self.ex_fat(&args[1]) } else { self.ex(&args[1]) };
                match arrs {
                    (true, true) => format!("{}_cat({}, {})", n, x, y),
                    (true, false) => format!("{}_cat_ae({}, {}, {}, {})", n, x, y, il, idn as u8),
                    (false, true) => format!("{}_cat_ea({}, {}, {}, {})", n, x, y, il, idn as u8),
                    (false, false) => format!("{}_cat_ee({}, {}, {}, {})", n, x, y, il, idn as u8),
                }
            }
            _ => {
                let (x, y) = (self.ex(&args[0]), self.ex(&args[1]));
                let (x, y) = (&x, &y);
                match op {
                    "+" | "-" | "*" if !real && self.integer_interval(h).is_some() => {
                        format!("(longint'({x}) {op} longint'({y}))")
                    }
                    "+" | "-" if real => format!("(({}) {} ({}))", x, op, y),
                    "+" | "-" => self.arith(
                        format!("(longint'({}) {} longint'({}))", x, op, y),
                        ty,
                        &loc,
                    ),
                    "*" if real && self.d.is_physical(ty) => {
                        // physical × real (either order): rounded (§9.2.7).
                        let (p, r) = if self.d.is_physical(pt[0]) {
                            (x, y)
                        } else {
                            (y, x)
                        };
                        format!("vh_rtoi(real'({}) * ({}))", p, r)
                    }
                    "/" if real && self.d.is_physical(ty) => {
                        format!("vh_rtoi(real'({}) / ({}))", x, y)
                    }
                    "*" | "/" if real => format!("(({}) {} ({}))", x, op, y),
                    "*" => self.arith(format!("(longint'({}) * longint'({}))", x, y), ty, &loc),
                    "/" => self.arith(format!("vh_div({}, {})", x, y), ty, &loc),
                    "mod" => self.arith(format!("vh_mod({}, {})", x, y), ty, &loc),
                    "rem" => self.arith(format!("vh_rem({}, {})", x, y), ty, &loc),
                    "**" if real => format!("vh_powr({}, {})", x, y),
                    "**" => self.arith(format!("vh_pow({}, {})", x, y), ty, &loc),
                    _ => {
                        self.err(&loc, format!("operator \"{}\" is not supported yet", op));
                        "0".into()
                    }
                }
            }
        }
    }

    /// `a = b` (§9.2.3) by the operands' representations: packed values of
    /// one length compare natively, of different lengths are unequal.
    fn eq_args(&mut self, a: &HExpr, b: &HExpr) -> String {
        let (ra, rb) = (self.erepr(a), self.erepr(b));
        match (&ra, &rb) {
            (Repr::Pk(_, n), Repr::Pk(_, n2)) => {
                if n != n2 {
                    return "0".into();
                }
                let (x, y) = (self.ex(a), self.ex(b));
                format!("({} == {})", x, y)
            }
            (Repr::Pk(..) | Repr::Arr(..), Repr::Pk(..) | Repr::Arr(..)) => {
                let fat = self.fat_repr(a.ty, &a.loc);
                let (x, y) = (self.ex_as(a, &fat), self.ex_as(b, &fat));
                self.eq_expr(&fat, &x, &y)
            }
            _ => {
                let (x, y) = (self.ex(a), self.ex(b));
                self.eq_expr(&ra, &x, &y)
            }
        }
    }

    /// The matching relational operators (§9.2.3) on BIT, STD_ULOGIC and
    /// their one-dimensional arrays (`?=`, `?/=` only).
    fn matching_op(&mut self, op: &str, t: TypeId, x: &str, y: &str, loc: &Loc) -> String {
        let ul = self.d.std.std_ulogic;
        let is_arr = self.ndims(t) == 1;
        let et = if is_arr {
            self.d.element_subtype(t).unwrap_or(t)
        } else {
            t
        };
        let std_ul = ul.is_some_and(|u| self.base(et) == u);
        let (f, l, _) = self.file_line(loc);
        if is_arr {
            let n = self.arr_name(t, loc);
            let eq = if std_ul {
                format!("vh_ul_meq_arr({}, {}, {}, {})", x, y, sv_string(&f), l)
            } else {
                format!("vh_bit_meq_arr({}, {}, {}, {})", x, y, sv_string(&f), l)
            };
            let _ = n;
            return match (op, std_ul) {
                ("?=", _) => eq,
                (_, true) => format!("vh_ul_not({})", eq),
                _ => format!("!{}", eq),
            };
        }
        if std_ul {
            return match op {
                "?=" => format!("vh_ul_meq({}, {})", x, y),
                "?/=" => format!("vh_ul_not(vh_ul_meq({}, {}))", x, y),
                "?<" => format!("vh_ul_mlt({}, {})", x, y),
                "?<=" => format!("vh_ul_not(vh_ul_mlt({}, {}))", y, x),
                "?>" => format!("vh_ul_mlt({}, {})", y, x),
                _ => format!("vh_ul_not(vh_ul_mlt({}, {}))", x, y),
            };
        }
        let cmp = match op {
            "?=" => "==",
            "?/=" => "!=",
            "?<" => "<",
            "?<=" => "<=",
            "?>" => ">",
            _ => ">=",
        };
        format!("(({}) {} ({}))", x, cmp, y)
    }

    /// Bound built-in integer expressions in a wider type. Stop at an
    /// unknown operand or at any intermediate overflow: the normal lowering
    /// must still diagnose it even if a later operation cancels it.
    fn integer_interval(&self, expr: &HExpr) -> Option<(i64, i64)> {
        match &expr.kind {
            HExprKind::Lit(Value::Int(v)) => Some((*v, *v)),
            HExprKind::Obj(o) => self.loop_ranges.iter().rev()
                .find(|(id, _, _, _)| id == o).map(|(_, _, l, h)| (*l, *h)),
            HExprKind::Call(id, args) => {
                let Some(Builtin::Op(op)) = &self.d.subprograms[*id].builtin else { return None };
                let [x, y] = args.as_slice() else { return None };
                let base = self.base(expr.ty);
                if !matches!(self.d.types[base].kind, TypeKind::Integer)
                    || !matches!(op.as_str(), "+" | "-" | "*")
                {
                    return None;
                }
                let (a, b) = self.integer_interval(x)?;
                let (c, d) = self.integer_interval(y)?;
                let (lo, hi) = match op.as_str() {
                    "+" => (a.checked_add(c)?, b.checked_add(d)?),
                    "-" => (a.checked_sub(d)?, b.checked_sub(c)?),
                    _ => {
                        let ends = [a.checked_mul(c)?, a.checked_mul(d)?, b.checked_mul(c)?, b.checked_mul(d)?];
                        (*ends.iter().min()?, *ends.iter().max()?)
                    }
                };
                let r = self.d.scalar_range(base)?;
                let (l, h) = (r.left.as_i64()?, r.right.as_i64()?);
                (lo >= l.min(h) && hi <= l.max(h)).then_some((lo, hi))
            }
            _ => None,
        }
    }

    /// Integer arithmetic checked against the result type's base range
    /// (overflow, §5.2.3.1).
    fn arith(&mut self, v: String, ty: TypeId, _loc: &Loc) -> String {
        let b = self.base(ty);
        if !matches!(self.d.types[b].kind, TypeKind::Integer) {
            return v;
        }
        match self.d.scalar_range(b) {
            Some(sr) => {
                let (lo, hi) = (
                    sr.left.as_i64().unwrap_or(0),
                    sr.right.as_i64().unwrap_or(0),
                );
                if lo == i64::MIN && hi == i64::MAX {
                    return v;
                }
                format!(
                    "vh_ovf({}, {}, {})",
                    v,
                    self.scalar_lit(&Value::Int(lo), &Repr::I64),
                    self.scalar_lit(&Value::Int(hi), &Repr::I64)
                )
            }
            None => v,
        }
    }

    /// `t'image(x)` (or TO_STRING): a STRING value (§16.2.2).
    /// The text of a scalar value: as 'IMAGE (`quote`), or as TO_STRING,
    /// which gives a character literal without its quotes (§5.7).
    fn image(&mut self, x: &HExpr, t: TypeId, quote: bool) -> String {
        let v = if self.ndims(t) == 1 {
            self.ex_fat(x)
        } else {
            self.ex(x)
        };
        self.image_sv(v, t, quote, &x.loc)
    }

    /// The image (a `vh_a_u8`) of SV value `v` of type `t` (an array as
    /// its struct): `'IMAGE` (`quote`) or `TO_STRING`.
    fn image_sv(&mut self, v: String, t: TypeId, quote: bool, loc: &Loc) -> String {
        let b = self.base(t);
        match self.d.types[b].kind.clone() {
            TypeKind::Integer | TypeKind::UniversalInteger => {
                format!("vh_str($sformatf(\"%0d\", {}))", v)
            }
            TypeKind::Real | TypeKind::UniversalReal => format!("vh_str($__vh_real_image({}))", v),
            TypeKind::Physical(units) => {
                format!("vh_str($sformatf(\"%0d {}\", {}))", units[0].0, v)
            }
            TypeKind::Enum(lits) => {
                let unquote = !quote && lits.iter().any(|l| l.starts_with('\''));
                let f = format!("vh_img{}{}", if unquote { "s" } else { "" }, b);
                if !self.lits.contains_key(&f) {
                    let mut s = format!(
                        "  function automatic string {}(int unsigned p);\n    case (p)\n",
                        f
                    );
                    for (i, l) in lits.iter().enumerate() {
                        let l = match l.strip_prefix('\'').and_then(|x| x.strip_suffix('\'')) {
                            Some(c) if unquote => c,
                            _ => l.as_str(),
                        };
                        let _ = writeln!(s, "      {}: return {};", i, sv_string(l));
                    }
                    s.push_str("      default: return \"\";\n    endcase\n  endfunction\n");
                    self.lit_items.push_str(&s);
                    self.lits.insert(f.clone(), f.clone());
                }
                format!("vh_str({}({}))", f, v)
            }
            TypeKind::Array { elem, index } => {
                // TO_STRING of an array of a character enumeration type
                // (§5.7): its elements' characters.
                let eb = self.base(elem);
                if eb == self.d.std.character && !quote {
                    return v;
                }
                let chars = matches!(&self.d.types[eb].kind,
                    TypeKind::Enum(l) if l.iter().all(|x| x.starts_with('\'')));
                if index.len() != 1 || !chars {
                    // VHDL-2019 §16.2.2: the image of a composite value, an
                    // aggregate of its elements' images.
                    if index.len() != 1 {
                        let f = self.composite_image_nd(t, loc);
                        return format!("{}({})", f, v);
                    }
                    let f = self.composite_image(t, loc);
                    return format!("{}({})", f, v);
                }
                let TypeKind::Enum(lits) = self.d.types[eb].kind.clone() else {
                    unreachable!()
                };
                let name = self.arr_name(t, loc);
                let f = format!("vh_tostr{}", eb);
                if !self.lits.contains_key(&f) {
                    let mut s = format!(
                        "  function automatic vh_a_u8 {}({} a);\n    byte unsigned t[];\n    t = new[a.d.size()];\n    foreach (t[i])\n      case (a.d[i])\n",
                        f, name
                    );
                    for (i, l) in lits.iter().enumerate() {
                        let c = l.as_bytes().get(1).copied().unwrap_or(b'?');
                        let _ = writeln!(s, "        {}: t[i] = {};", i, c);
                    }
                    s.push_str("        default: t[i] = 0;\n      endcase\n    return vh_a_u8_from(1, 0, t);\n  endfunction\n");
                    self.lit_items.push_str(&s);
                    self.lits.insert(f.clone(), f.clone());
                }
                // 'IMAGE of an array of character literals: a string literal
                // (VHDL-2019 §16.2.2), quoted.
                if quote {
                    format!("vh_str({{\"\\\"\", vh_sv({}({})), \"\\\"\"}})", f, v)
                } else {
                    format!("{}({})", f, v)
                }
            }
            TypeKind::Record(_) => {
                let f = self.composite_image(t, loc);
                format!("{}({})", f, v)
            }
            _ => {
                self.err(loc, "'image of this type is not supported yet");
                "vh_str(\"\")".into()
            }
        }
    }

    /// The SV function giving the value of type `t` a string denotes
    /// (`'VALUE`, §16.2.2): `f(string s, string file, int line)`, an array
    /// as its struct; text that is no such value fails as GHDL does.
    fn value_fn(&mut self, t: TypeId, loc: &Loc) -> String {
        let f = format!("vh_val{}", t);
        if self.lits.contains_key(&f) {
            return f;
        }
        self.lits.insert(f.clone(), f.clone());
        let b = self.base(t);
        let range = self.d.scalar_range(t);
        let lo_hi = |r: &Option<StaticRange>| -> Option<(String, String)> {
            let r = r.as_ref()?;
            let (a, z) = (r.left.as_i64().or(r.left.as_enum())?, r.right.as_i64().or(r.right.as_enum())?);
            let (a, z) = if r.dir == Dir::To { (a, z) } else { (z, a) };
            Some((format!("64'sd{}", a).replace("64'sd-", "-64'sd"), format!("64'sd{}", z).replace("64'sd-", "-64'sd")))
        };
        let ret = if self.ndims(t) == 1 {
            self.fat_repr(t, loc).sv()
        } else {
            self.repr(t, loc).sv()
        };
        let head = format!(
            "  function automatic {} {}(string s, string file, int line);\n",
            ret, f
        );
        let body = match self.d.types[b].kind.clone() {
            TypeKind::Integer | TypeKind::UniversalInteger => match lo_hi(&range) {
                Some((lo, hi)) => format!(
                    "    return vh_chk(vh_vint(s, file, line), {}, {}, file, line);\n",
                    lo, hi
                ),
                None => "    return vh_vint(s, file, line);\n".into(),
            },
            TypeKind::Real | TypeKind::UniversalReal => match &range {
                Some(r) => {
                    let (a, z) = (r.left.as_real().unwrap_or(0.0), r.right.as_real().unwrap_or(0.0));
                    let (a, z) = if r.dir == Dir::To { (a, z) } else { (z, a) };
                    format!(
                        "    return vh_chk_r(vh_vreal(s, file, line), {:?}, {:?}, file, line);\n",
                        a, z
                    )
                }
                None => "    return vh_vreal(s, file, line);\n".into(),
            },
            TypeKind::Enum(lits) => {
                let mut out = String::from("    string x;\n    int p;\n    x = vh_vtrim(s);\n    p = -1;\n");
                out.push_str("    if (x.len() == 3 && x.getc(0) == 39 && x.getc(2) == 39) begin\n      case (x.getc(1))\n");
                for (i, l) in lits.iter().enumerate() {
                    if let Some(c) = l.strip_prefix('\'').and_then(|x| x.strip_suffix('\'')) {
                        let _ = writeln!(out, "        {}: p = {};", c.as_bytes()[0], i);
                    }
                }
                out.push_str("        default: p = -1;\n      endcase\n    end else begin\n      x = x.tolower();\n");
                for (i, l) in lits.iter().enumerate() {
                    if !l.starts_with('\'') {
                        let _ = writeln!(out, "      if (x == {}) p = {};", sv_string(l), i);
                    }
                }
                out.push_str("    end\n    if (p < 0) begin\n      vh_vbad(file, line);\n      return 0;\n    end\n");
                match lo_hi(&range) {
                    Some((lo, hi)) => {
                        let _ = writeln!(out, "    return vh_chk(p, {}, {}, file, line);", lo, hi);
                    }
                    None => out.push_str("    return p;\n"),
                }
                out
            }
            TypeKind::Physical(units) => {
                // `<abstract literal> <unit>` or a unit alone.
                let mut out = String::from(
                    "    string x, u, n;\n    int k;\n    longint m;\n    real v;\n    x = vh_vtrim(s);\n    k = x.len() - 1;\n    while (k >= 0 && x.getc(k) != 32 && x.getc(k) != 9) k--;\n    u = vh_vtrim(x.substr(k + 1, x.len() - 1));\n    u = u.tolower();\n    n = k < 0 ? \"1\" : x.substr(0, k - 1);\n    m = 0;\n",
                );
                for (name, mult) in &units {
                    let _ = writeln!(out, "    if (u == {}) m = 64'sd{};", sv_string(name), mult);
                }
                out.push_str("    if (m == 0) begin\n      vh_vbad(file, line);\n      return 0;\n    end\n");
                out.push_str("    v = vh_vreal(n, file, line);\n");
                match lo_hi(&range) {
                    Some((lo, hi)) => {
                        let _ = writeln!(
                            out,
                            "    return vh_chk(longint'(v * m), {}, {}, file, line);",
                            lo, hi
                        );
                    }
                    None => out.push_str("    return longint'(v * m);\n"),
                }
                out
            }
            TypeKind::Record(_) => {
                let storage = self.field_storage(t);
                let mut out = format!("    string p[$];\n    {} r;\n", ret);
                let _ = writeln!(
                    out,
                    "    if (!vh_vsplit(s, p) || p.size() != {}) begin\n      vh_vbad(file, line);\n      return r;\n    end",
                    storage.len()
                );
                for (i, st) in storage.iter().enumerate() {
                    let ef = self.value_fn(*st, loc);
                    let mut v = format!("{}(p[{}], file, line)", ef, i);
                    if self.ndims(*st) == 1 {
                        let fat = self.fat_repr(*st, loc);
                        let er = self.repr(*st, loc);
                        v = self.coerce(v, &fat, &er, None, loc);
                    }
                    let _ = writeln!(out, "    r.f{} = {};", i, v);
                }
                out.push_str("    return r;\n");
                out
            }
            TypeKind::Array { index, elem } if index.len() == 1 => {
                let er = self.repr(elem, loc);
                let name = self.arr_name(t, loc);
                let eb = self.base(elem);
                let chars = matches!(&self.d.types[eb].kind,
                    TypeKind::Enum(l) if l.iter().all(|x| x.starts_with('\'')));
                let ef = self.value_fn(elem, loc);
                let mut ev = format!("{}(p[i], file, line)", ef);
                if self.ndims(elem) == 1 {
                    let fat = self.fat_repr(elem, loc);
                    ev = self.coerce(ev, &fat, &er, None, loc);
                }
                let (left, dn, len) = match self.static_bounds(t) {
                    Some((l, d, r)) => (
                        l,
                        d == Dir::Downto,
                        Some(if d == Dir::To { r - l + 1 } else { l - r + 1 }.max(0)),
                    ),
                    None => {
                        let ir = self.d.scalar_range(index[0]);
                        let l = ir
                            .as_ref()
                            .and_then(|r| r.left.as_i64().or(r.left.as_enum()))
                            .unwrap_or(0);
                        (l, ir.is_some_and(|r| r.dir == Dir::Downto), None)
                    }
                };
                let mut out = format!("    string p[$];\n    string x;\n    {} t[];\n    x = vh_vtrim(s);\n", er.sv());
                if chars {
                    // A string literal of the element characters.
                    out.push_str("    if (x.len() >= 2 && x.getc(0) == 34 && x.getc(x.len() - 1) == 34) begin\n      p.delete();\n      for (int i = 1; i < x.len() - 1; i++) p.push_back({\"'\", string'(byte'(x.getc(i))), \"'\"});\n    end else ");
                } else {
                    out.push_str("    ");
                }
                let _ = writeln!(
                    out,
                    "if (!vh_vsplit(x, p)) begin\n      vh_vbad(file, line);\n      return {}_from(64'sd0, 0, t);\n    end",
                    name
                );
                if let Some(n) = len {
                    let _ = writeln!(
                        out,
                        "    if (p.size() != {}) begin\n      vh_vbad(file, line);\n      return {}_from(64'sd0, 0, t);\n    end",
                        n, name
                    );
                }
                let _ = write!(
                    out,
                    "    t = new[p.size()];\n    foreach (p[i]) t[i] = {};\n    return {}_from({}, {}, t);\n",
                    ev,
                    name,
                    format!("64'sd{}", left).replace("64'sd-", "-64'sd"),
                    dn as u8
                );
                out
            }
            TypeKind::Array { index, elem } => {
                // A multi-dimensional array (VHDL-2019): the aggregate of
                // the rows' aggregates, a level function per dimension.
                let ranges = self.d.array_index_ranges(t);
                let mut levels = Vec::new();
                let mut r = self.fat_repr(t, loc);
                while let Repr::Arr(name, inner) = r {
                    levels.push((name, (*inner).clone()));
                    r = *inner;
                }
                let ef = self.value_fn(elem, loc);
                let n = levels.len();
                for (k, (name, er)) in levels.iter().enumerate() {
                    let fk = format!("{}_{}", f, k);
                    let ev = if k + 1 < n {
                        format!("{}_{}(p[i], file, line)", f, k + 1)
                    } else {
                        format!("{}(p[i], file, line)", ef)
                    };
                    let constrained = ranges.as_ref().and_then(|v| v.get(k).cloned().flatten());
                    let sr = constrained.clone().or_else(|| self.d.scalar_range(index[k]));
                    let (left, dn) = match &sr {
                        Some(sr) => (sr.left.as_i64().unwrap_or(0), sr.dir == Dir::Downto),
                        None => (0, false),
                    };
                    let check = match &constrained {
                        Some(c) => {
                            let (l, rr) = (c.left.as_i64().unwrap_or(0), c.right.as_i64().unwrap_or(0));
                            let len = if c.dir == Dir::To { rr - l + 1 } else { l - rr + 1 }.max(0);
                            format!(" || p.size() != {}", len)
                        }
                        None => String::new(),
                    };
                    // The last dimension of character literals: also a string
                    // literal.
                    let eb = self.base(elem);
                    let chars = k + 1 == n
                        && matches!(&self.d.types[eb].kind,
                            TypeKind::Enum(l) if l.iter().all(|x| x.starts_with('\'')));
                    let split = if chars {
                        "x = vh_vtrim(s);\n    if (x.len() >= 2 && x.getc(0) == 34 && x.getc(x.len() - 1) == 34) begin\n      p.delete();\n      for (int i = 1; i < x.len() - 1; i++) p.push_back({\"'\", string'(byte'(x.getc(i))), \"'\"});\n    end else if (!vh_vsplit(x, p)) p.delete();\n    if (p.size() == 0"
                            .to_string()
                    } else {
                        "x = s;\n    if (!vh_vsplit(x, p)".to_string()
                    };
                    let _ = writeln!(
                        self.lit_items,
                        "  function automatic {name} {fk}(string s, string file, int line);\n    string p[$];\n    string x;\n    {et} t[];\n    {split}{check}) begin\n      vh_vbad(file, line);\n      return {name}_from(64'sd0, 0, t);\n    end\n    t = new[p.size()];\n    foreach (p[i]) t[i] = {ev};\n    return {name}_from({left}, {dn}, t);\n  endfunction",
                        name = name,
                        fk = fk,
                        et = er.sv(),
                        split = split,
                        check = check,
                        ev = ev,
                        left = format!("64'sd{}", left).replace("64'sd-", "-64'sd"),
                        dn = dn as u8
                    );
                }
                format!("    return {}_0(s, file, line);\n", f)
            }
            _ => {
                self.err(loc, "'value of this type is not supported yet");
                "    return 0;\n".into()
            }
        };
        let _ = writeln!(self.lit_items, "{}{}  endfunction", head, body);
        f
    }

    /// The SV function giving the image of a multi-dimensional array value
    /// (VHDL-2019 §16.2.2): an aggregate of the aggregates of each
    /// dimension, the last dimension's elements by their images (a string
    /// literal for character literals): `((1,2),(3,4))`, `("01","10")`.
    fn composite_image_nd(&mut self, t: TypeId, loc: &Loc) -> String {
        let b = self.base(t);
        let f0 = format!("vh_cimg{}_0", b);
        if self.lits.contains_key(&f0) {
            return f0;
        }
        self.lits.insert(f0.clone(), f0.clone());
        let TypeKind::Array { elem, .. } = self.d.types[b].kind.clone() else {
            return f0;
        };
        // The struct of each level (a multi-dimensional array is an array
        // of arrays of the remaining dimensions).
        let mut levels = Vec::new();
        let mut r = self.fat_repr(t, loc);
        while let Repr::Arr(name, inner) = r {
            levels.push(name);
            r = *inner;
        }
        let eb = self.base(elem);
        let chars = matches!(&self.d.types[eb].kind,
            TypeKind::Enum(l) if l.iter().all(|x| x.starts_with('\'')));
        let n = levels.len();
        for (k, name) in levels.iter().enumerate() {
            let f = format!("vh_cimg{}_{}", b, k);
            let body = if k + 1 < n {
                format!(
                    "    string s;\n    s = \"(\";\n    foreach (a.d[i]) begin\n      if (i > 0) s = {{s, \",\"}};\n      s = {{s, vh_sv(vh_cimg{b}_{k1}(a.d[i]))}};\n    end\n    return vh_str({{s, \")\"}});\n",
                    b = b,
                    k1 = k + 1
                )
            } else if chars {
                let e = self.image_sv("a.d[i]".into(), elem, false, loc);
                format!(
                    "    string s;\n    s = \"\\\"\";\n    foreach (a.d[i]) s = {{s, vh_sv({})}};\n    return vh_str({{s, \"\\\"\"}});\n",
                    e
                )
            } else {
                let e = self.image_sv("a.d[i]".into(), elem, true, loc);
                format!(
                    "    string s;\n    s = \"(\";\n    foreach (a.d[i]) begin\n      if (i > 0) s = {{s, \",\"}};\n      s = {{s, vh_sv({})}};\n    end\n    return vh_str({{s, \")\"}});\n",
                    e
                )
            };
            let _ = write!(
                self.lit_items,
                "  function automatic vh_a_u8 {}({} a);\n{}  endfunction\n",
                f, name, body
            );
        }
        f0
    }

    /// The SV function giving the image of a value of record or
    /// one-dimensional array type `t` (VHDL-2019 §16.2.2): `(e1,e2,...)` of
    /// its elements' images, defined on first use.
    fn composite_image(&mut self, t: TypeId, loc: &Loc) -> String {
        let b = self.base(t);
        let f = format!("vh_cimg{}", b);
        if self.lits.contains_key(&f) {
            return f;
        }
        self.lits.insert(f.clone(), f.clone());
        // Each element: its SV value (an array as its struct) and type.
        let elem_img = |lw: &mut Self, v: String, et: TypeId| {
            let er = lw.repr(et, loc);
            let v = if lw.ndims(et) == 1 {
                let fat = lw.fat_repr(et, loc);
                let bnd = lw.static_bounds(et).map(|b| lw.bounds_sv(b));
                lw.coerce(v, &er, &fat, bnd, loc)
            } else {
                v
            };
            let img = lw.image_sv(v, et, true, loc);
            format!("vh_sv({})", img)
        };
        let body = match self.d.types[b].kind.clone() {
            TypeKind::Record(_) => {
                let storage = self.field_storage(t);
                let mut parts = Vec::new();
                for (i, st) in storage.iter().enumerate() {
                    parts.push(elem_img(self, format!("a.f{}", i), *st));
                }
                let ty = self.repr(t, loc).sv();
                format!(
                    "  function automatic vh_a_u8 {f}({ty} a);\n    return vh_str({{\"(\", {parts}\")\"}});\n  endfunction\n",
                    f = f,
                    ty = ty,
                    parts = parts
                        .iter()
                        .map(|p| format!("{}, ", p))
                        .collect::<Vec<_>>()
                        .join("\",\", ")
                )
            }
            TypeKind::Array { elem, .. } => {
                let e = elem_img(self, "a.d[i]".into(), elem);
                let ty = self.arr_name(t, loc);
                format!(
                    "  function automatic vh_a_u8 {f}({ty} a);\n    string s;\n    s = \"(\";\n    foreach (a.d[i]) begin\n      if (i > 0) s = {{s, \",\"}};\n      s = {{s, {e}}};\n    end\n    return vh_str({{s, \")\"}});\n  endfunction\n",
                    f = f,
                    ty = ty,
                    e = e
                )
            }
            _ => return f,
        };
        self.lit_items.push_str(&body);
        f
    }

    fn attr(
        &mut self,
        name: &str,
        prefix: &AttrPrefix,
        param: Option<&HExpr>,
        h: &HExpr,
    ) -> String {
        match prefix {
            AttrPrefix::Type(t) => match name {
                "image" => self.image(param.unwrap(), *t, true),
                // VHDL-2019 STD.REFLECTION mirrors.
                "reflect" => format!("{}()", self.rf_subtype(*t, &h.loc)),
                "pos" => format!("longint'({})", self.ex(param.unwrap())),
                "val" => {
                    let v = self.ex(param.unwrap());
                    self.checked_int(v, *t, &h.loc)
                }
                "succ" | "pred" | "leftof" | "rightof" => {
                    let v = self.ex(param.unwrap());
                    let asc = self
                        .d
                        .scalar_range(*t)
                        .map(|r| r.dir == Dir::To)
                        .unwrap_or(true);
                    let up = match name {
                        "succ" => true,
                        "pred" => false,
                        "rightof" => asc,
                        _ => !asc,
                    };
                    let e = format!("(longint'({}) {} 1)", v, if up { "+" } else { "-" });
                    self.checked_int(e, *t, &h.loc)
                }
                // §16.2.2: the value a string denotes (VHDL-2019: also of a
                // composite type, its aggregate).
                "value" => {
                    let x = param.unwrap();
                    let sv = self.ex_fat(x);
                    let (f, line, _) = self.file_line(&h.loc);
                    let func = self.value_fn(h.ty, &h.loc);
                    let call = format!("{}(vh_sv({}), {}, {})", func, sv, sv_string(&f), line);
                    if self.ndims(h.ty) == 1 {
                        let fat = self.fat_repr(h.ty, &h.loc);
                        let to = self.erepr(h);
                        self.coerce(call, &fat, &to, None, &h.loc)
                    } else {
                        call
                    }
                }
                _ => {
                    self.err(
                        &h.loc,
                        format!("attribute '{} is not supported here yet", name),
                    );
                    "0".into()
                }
            },
            AttrPrefix::Expr(x) => {
                if matches!(
                    name,
                    "event" | "active" | "last_value" | "last_event" | "last_active"
                ) && self.d.is_signal_expr(x)
                    && let Some(v) = {
                        if name == "event" {
                            self.mark_clocked();
                        }
                        self.sig_attr(x, name)
                    }
                {
                    // §16.2.4: before the first event the result stays TIME'HIGH.
                    if name == "last_event" {
                        return format!("(({v} < 0) ? 64'sd9223372036854775807 : (vh_now - {v}))");
                    }
                    return v;
                }
                if elab::is_implicit(name) && self.d.is_signal_expr(x) {
                    let Some(r) = self.implicit_sig(name, x, param, h.ty, &h.loc) else {
                        return "0".into();
                    };
                    self.imp_refs.push(r);
                    return if self.read_last {
                        format!("vh_s{}_last", r)
                    } else {
                        format!("vh_s{}", r)
                    };
                }
                if matches!(name, "driving" | "driving_value") && self.d.is_signal_expr(x) {
                    return self.driving(name, x, &h.loc);
                }
                // Static bounds of the array (always those of a packed value).
                if matches!(name, "left" | "right" | "high" | "low" | "length" | "ascending")
                    && param.is_none()
                    && self.ndims(x.ty) >= 1
                    && let Some((l, dir, r)) = self.shape(x)
                {
                    let asc = dir == Dir::To;
                    let i = |v: i64| self.scalar_lit(&Value::Int(v), &Repr::I64);
                    return match name {
                        "left" => i(l),
                        "right" => i(r),
                        "high" => i(if asc { r } else { l }),
                        "low" => i(if asc { l } else { r }),
                        "length" => i(bounds_len((l, dir, r))),
                        _ => (asc as u8).to_string(),
                    };
                }
                let fat = self.fat_repr(x.ty, &x.loc);
                let b = self.ex_as(x, &fat);
                match name {
                    "left" => format!("{}.l", b),
                    "right" => format!("{}.r", b),
                    "high" => format!("({b}.dn ? {b}.l : {b}.r)", b = b),
                    "low" => format!("({b}.dn ? {b}.r : {b}.l)", b = b),
                    "length" => format!("longint'({}.d.size())", b),
                    "ascending" => format!("!{}.dn", b),
                    "image" => self.image(x, x.ty, true),
                    "reflect" => self.rf_reflect_value(x),
                    _ => {
                        self.err(&h.loc, format!("attribute '{} is not supported yet", name));
                        "0".into()
                    }
                }
            }
        }
    }

    /// An array aggregate (§9.3.3): positional elements, then named
    /// choices and `others`. Built by statements run before the statement
    /// using it, into temporaries declared in the enclosing scope.
    fn array_agg(&mut self, items: &[(Vec<HChoice>, HExpr)], h: &HExpr) -> String {
        if let Repr::Pk(w, n) = self.erepr(h) {
            return self.pk_agg(items, h, w, n);
        }
        self.array_agg_at(items, h.ty, 0, &h.loc)
    }

    /// An aggregate of a packed array (§9.3.3): its elements written into
    /// a temporary before the statement; `others` covers the elements no
    /// choice named.
    fn pk_agg(&mut self, items: &[(Vec<HChoice>, HExpr)], h: &HExpr, w: u32, n: i64) -> String {
        let loc = h.loc.clone();
        let b = self.shape(h).unwrap_or((n - 1, Dir::Downto, 0));
        let et = self.d.element_subtype(h.ty).unwrap_or(h.ty);
        let er = self.repr(et, &loc);
        self.tmp += 1;
        let agg = format!("vh_agg{}", self.tmp);
        let set = format!("{}_set", agg);
        let named = items.iter().any(|(c, _)| !c.is_empty());
        let mut body = String::new();
        if named {
            let _ = writeln!(body, "{} = 0;", set);
        }
        let mut pos = 0i64;
        let off_of = |k: &str| match b.1 {
            Dir::To => format!("({}) - ({})", k, b.0),
            Dir::Downto => format!("({}) - ({})", b.0, k),
        };
        // Stores through the helper (compiled in function bodies); the
        // `set` mask likewise by arithmetic.
        let setf = self.pk_set_fn(w, n);
        let mark = |off: &str| format!("{s} = {s} | ({n}'d1 << ({off}));", s = set, n = n, off = off);
        for (choices, v) in items {
            // A range choice may give an array the length of the choice
            // (§9.3.3.3). The element type is repeated only for a scalar.
            if self.d.agg_array_value(h.ty, v) {
                let dst = AggDst::Pk {
                    agg: agg.clone(),
                    setf: setf.clone(),
                    set: named.then(|| set.clone()),
                    w,
                    n,
                    b,
                };
                self.place_assoc(&mut body, &dst, choices, &mut pos, v);
                continue;
            }
            let x = self.ex_as(v, &er);
            let many = choices.len() > 1
                || choices
                    .iter()
                    .any(|c| matches!(c, HChoice::Range(_) | HChoice::Others));
            let x = if many { self.as_tmp(x, &er.sv()) } else { x };
            // `(others => x)` alone: every element is `x`, one replication
            // instead of a store per element.
            if items.len() == 1 && matches!(choices.as_slice(), [HChoice::Others]) && w >= 1 && n >= 1 {
                let _ = writeln!(body, "{a} = {{{n}{{{x}[{h}:0]}}}};", a = agg, n = n, x = x, h = w - 1);
                continue;
            }
            if choices.is_empty() {
                let _ = writeln!(body, "{a} = {f}({a}, {p}, {x});", a = agg, f = setf, p = pos, x = x);
                if named {
                    let _ = writeln!(body, "{}", mark(&pos.to_string()));
                }
                pos += 1;
                continue;
            }
            for c in choices {
                match c {
                    HChoice::Others => {
                        let _ = writeln!(
                            body,
                            "for (int k = 0; k < {n}; k++) if (!{s}[k]) {a} = {f}({a}, k, {x});",
                            n = n,
                            s = set,
                            a = agg,
                            f = setf,
                            x = x
                        );
                    }
                    HChoice::Expr(e) => {
                        let i = self.ex(e);
                        let off = self.pk_off(&i, b, &loc);
                        let _ = writeln!(body, "{a} = {f}({a}, {o}, {x}); {m}", a = agg, f = setf, o = off, x = x, m = mark(&off));
                    }
                    HChoice::Range(hr) => {
                        let (a, z, _) = self.range_parts(hr);
                        let o = off_of("k");
                        let _ = writeln!(
                            body,
                            "for (longint k = (({a}) < ({z}) ? ({a}) : ({z})); k <= (({a}) < ({z}) ? ({z}) : ({a})); k++) begin {g} = {f}({g}, {o}, {x}); {m} end",
                            a = a,
                            z = z,
                            g = agg,
                            f = setf,
                            o = o,
                            x = x,
                            m = mark(&o)
                        );
                    }
                }
            }
        }
        if named {
            self.temps.push((set, format!("bit [{}:0]", n - 1)));
        }
        self.pre_stmts
            .push((agg.clone(), Repr::Pk(w, n).sv(), body));
        agg
    }

    /// Array value `v` of an element association, evaluated once: a
    /// packed value is read in place, anything else as an array struct.
    fn agg_src(&mut self, v: &HExpr) -> AggSrc {
        if let Repr::Pk(w, n) = self.erepr(v) {
            let x = self.ex(v);
            let src = self.as_tmp(x, &Repr::Pk(w, n).sv());
            return AggSrc { src, pk: Some((w, n)) };
        }
        let fat = self.fat_repr(v.ty, &v.loc);
        let x = self.ex_as(v, &fat);
        let src = self.as_tmp(x, &fat.sv());
        AggSrc { src, pk: None }
    }

    /// Copy array value `v` into aggregate `dst` (§9.3.3.3): its leftmost
    /// element at the left index of range choice `hr`, or, positionally,
    /// at offset `*pos` (then moved past it). The lengths have to match and
    /// the choice has to lie in the aggregate's index range.
    fn place_array(&mut self, body: &mut String, dst: &AggDst, hr: Option<&HRange>, pos: &mut i64, v: &HExpr) {
        let (file, line, _) = self.file_line(&v.loc);
        let fatal = format!(
            "vh_fatal($sformatf(\"length mismatch in aggregate at %s:%0d\", {}, {}));",
            sv_string(&file),
            line
        );
        let vlen = match self.erepr(v) {
            Repr::Pk(_, n) => Some(n),
            _ => self.shape(v).map(bounds_len),
        };
        let src = self.agg_src(v);
        let Some(hr) = hr else {
            let Some(vlen) = vlen else {
                self.err(&v.loc, "a positional array association needs static bounds");
                return;
            };
            let end = *pos + vlen;
            match dst {
                AggDst::Pk { n, .. } if end > *n => {
                    let _ = writeln!(body, "{fatal}");
                    return;
                }
                AggDst::Pk { .. } => {}
                AggDst::Arr { tv, .. } => {
                    let _ = writeln!(body, "if ({end} > {tv}.size()) begin {fatal} end");
                }
            }
            let _ = writeln!(
                body,
                "for (longint vh_i = 0; vh_i < {vlen}; vh_i++) begin {} end",
                dst.store(&format!("{} + vh_i", *pos), &src.elem("vh_i"))
            );
            *pos = end;
            return;
        };
        let (b, n) = match dst {
            AggDst::Pk { b, n, .. } => (Some(*b), *n),
            AggDst::Arr { .. } => (None, 0),
        };
        if let (Some(cb), Some(ab), Some(vlen)) = (self.range_bounds(hr), b, vlen) {
            // All static: the offsets, checked here.
            let clen = bounds_len(cb);
            if clen != vlen {
                let _ = writeln!(body, "{fatal}");
                return;
            }
            if clen <= 0 {
                return;
            }
            let off = |idx: i64| match ab.1 {
                Dir::To => idx - ab.0,
                Dir::Downto => ab.0 - idx,
            };
            let (o0, o1) = (off(cb.0), off(cb.2));
            if o0.min(o1) < 0 || o0.max(o1) >= n {
                self.err(&v.loc, "choice is out of index range");
                return;
            }
            if let (AggDst::Pk { agg, set, w, .. }, Some((sw, _))) = (dst, src.pk)
                && sw == *w
                && o1 >= o0
            {
                // In the same direction: one store of the whole value.
                let put = self.pk_put_fn(*w, n, clen);
                let _ = writeln!(body, "{agg} = {put}({agg}, {o0}, {});", src.src);
                if let Some(set) = set {
                    let _ = writeln!(
                        body,
                        "{set} = {set} | ((({n}'d1 << {clen}) - {n}'d1) << {o0});"
                    );
                }
                return;
            }
            let step = if o1 >= o0 { "+" } else { "-" };
            let _ = writeln!(
                body,
                "for (longint vh_i = 0; vh_i < {clen}; vh_i++) begin {} end",
                dst.store(&format!("{o0} {step} vh_i"), &src.elem("vh_i"))
            );
            return;
        }
        // The choice's bounds are evaluated once; each index is checked.
        let (cl, cr, cdn) = match self.range_bounds(hr) {
            Some((l, d, r)) => (l.to_string(), r.to_string(), ((d == Dir::Downto) as u8).to_string()),
            None => {
                let (l, r, dn) = self.range_parts(hr);
                (
                    self.as_tmp(l, "longint"),
                    self.as_tmp(r, "longint"),
                    self.as_tmp(dn, "bit"),
                )
            }
        };
        let len = match vlen {
            Some(n) => n.to_string(),
            None => src.len(),
        };
        let (bl, br, bdn) = match (dst, b) {
            (AggDst::Arr { l, r, dn, .. }, _) => (l.clone(), r.clone(), dn.clone()),
            (_, Some(ab)) => self.bounds_sv(ab),
            (_, None) => unreachable!("a packed aggregate has static bounds"),
        };
        let _ = writeln!(body, "if (vh_len({cl}, {cr}, {cdn}) != {len}) begin {fatal} end");
        let o = format!(
            "vh_ix({cdn} ? {cl} - vh_i : {cl} + vh_i, {bl}, {br}, {bdn}, {}, {line})",
            sv_string(&file)
        );
        let _ = writeln!(
            body,
            "for (longint vh_i = 0; vh_i < {len}; vh_i++) begin {} end",
            dst.store(&o, &src.elem("vh_i"))
        );
    }

    /// An element association whose value is an array: positional, or
    /// one copy per range choice.
    fn place_assoc(&mut self, body: &mut String, dst: &AggDst, choices: &[HChoice], pos: &mut i64, v: &HExpr) {
        if choices.is_empty() {
            self.place_array(body, dst, None, pos, v);
            return;
        }
        if !choices.iter().all(|c| matches!(c, HChoice::Range(_))) {
            self.err(&v.loc, "an array value in an aggregate needs a range choice");
            return;
        }
        for c in choices {
            if let HChoice::Range(hr) = c {
                self.place_array(body, dst, Some(hr), pos, v);
            }
        }
    }

    /// The aggregate of dimension `k` of array type `t` (`k > 0`: a
    /// sub-aggregate of a multi-dimensional aggregate, §9.3.3.3).
    fn array_agg_at(
        &mut self,
        items: &[(Vec<HChoice>, HExpr)],
        t: TypeId,
        k: usize,
        loc: &Loc,
    ) -> String {
        let (levels, er) = self.arr_levels(t, loc);
        let n = levels.len();
        if k >= n {
            return "'{default:0}".into();
        }
        let name = levels[k].clone();
        let elem_sv = if k + 1 < n {
            levels[k + 1].clone()
        } else {
            er.sv()
        };
        let (f, line, _) = self.file_line(loc);
        self.tmp += 1;
        let agg = format!("vh_agg{}", self.tmp);
        let tv = format!("{}_t", agg);
        let setv = format!("{}_set", agg);
        let (lv, rv, dnv) = (
            format!("{}_l", agg),
            format!("{}_r", agg),
            format!("{}_dn", agg),
        );
        let positional = items.iter().all(|(c, _)| c.is_empty());
        let bounds = self.dim_bounds(t, k);
        let mut body = String::new();
        let mut decls = vec![
            (format!("{}[]", tv), elem_sv.clone()),
            (lv.clone(), "longint".to_string()),
            (rv.clone(), "longint".to_string()),
            (dnv.clone(), "bit".to_string()),
        ];
        // An element: a sub-aggregate of the next dimension, or a value.
        let elem = |lw: &mut Self, v: &HExpr| -> String {
            if k + 1 < n {
                if let HExprKind::ArrayAgg(sub) = &v.kind {
                    return lw.array_agg_at(sub, t, k + 1, &v.loc);
                }
                let row = Repr::Arr(levels[k + 1].clone(), Box::new(Repr::U8));
                let x = lw.ex_as(v, &row);
                if let Some((l, r, dn)) = lw.dim_bounds(t, k + 1) {
                    return format!(
                        "{}_rb({}, {}, {}, {}, {}, {})",
                        levels[k + 1],
                        x,
                        l,
                        r,
                        dn,
                        sv_string(&f),
                        line
                    );
                }
                return x;
            }
            lw.ex_as(v, &er)
        };
        if positional {
            // The context's bounds when constrained, else from the index
            // subtype's left bound and direction (§9.3.3.3).
            let (l, dn) = match &bounds {
                Some((l, _, dn)) => (l.clone(), dn.clone()),
                None => {
                    let (il, idn) = self.index_left_dir_k(t, k);
                    (
                        self.scalar_lit(&Value::Int(il), &Repr::I64),
                        (idn as u8).to_string(),
                    )
                }
            };
            if n == 1 && items.iter().any(|(_, v)| self.d.agg_array_value(t, v)) {
                // Arrays give their elements in order (§9.3.3.3): the
                // length is their sum, known at run time.
                let p = format!("{}_p", agg);
                decls.push((p.clone(), "longint".into()));
                let mut parts = Vec::new();
                for (_, v) in items {
                    if self.d.agg_array_value(t, v) {
                        parts.push(Err(self.agg_src(v)));
                    } else {
                        let x = elem(self, v);
                        parts.push(Ok(self.as_tmp(x, &elem_sv)));
                    }
                }
                let total: Vec<String> = parts
                    .iter()
                    .map(|x| match x {
                        Ok(_) => "1".to_string(),
                        Err(a) => a.len(),
                    })
                    .collect();
                let _ = writeln!(body, "{} = new[{}];\n{} = 0;", tv, total.join(" + "), p);
                for x in &parts {
                    match x {
                        Ok(x) => {
                            let _ = writeln!(body, "{tv}[{p}] = {x}; {p}++;");
                        }
                        Err(a) => {
                            let _ = writeln!(
                                body,
                                "for (longint vh_i = 0; vh_i < {}; vh_i++) begin {tv}[{p}] = {}; {p}++; end",
                                a.len(),
                                a.elem("vh_i")
                            );
                        }
                    }
                }
                let _ = writeln!(
                    body,
                    "{lv} = {l}; {dnv} = {dn}; {rv} = {dnv} ? {lv} - ({p} - 1) : {lv} + ({p} - 1);"
                );
            } else {
                let _ = writeln!(body, "{} = new[{}];", tv, items.len());
                for (i, (_, v)) in items.iter().enumerate() {
                    let x = elem(self, v);
                    let _ = writeln!(body, "{}[{}] = {};", tv, i, x);
                }
                let _ = writeln!(
                    body,
                    "{} = {}; {} = {}; {} = {} ? {} - {} : {} + {};",
                    lv,
                    l,
                    dnv,
                    dn,
                    rv,
                    dnv,
                    lv,
                    items.len() as i64 - 1,
                    lv,
                    items.len() as i64 - 1
                );
            }
        } else {
            // Named/others: the bounds come from the subtype; without one,
            // from the smallest and largest choices in the index subtype's
            // direction (§9.3.3.3).
            let has_others = items
                .iter()
                .any(|(c, _)| c.iter().any(|x| matches!(x, HChoice::Others)));
            let bounds = match bounds {
                Some(b) => Some(b),
                None if !has_others && items.iter().all(|(c, _)| !c.is_empty()) => {
                    let (lo, hi) = (format!("{}_lo", agg), format!("{}_hi", agg));
                    decls.push((lo.clone(), "longint".into()));
                    decls.push((hi.clone(), "longint".into()));
                    let mut first = true;
                    for (choices, _) in items {
                        for c in choices {
                            let (a, b) = match c {
                                HChoice::Expr(e) => {
                                    let x = self.ex(e);
                                    (x.clone(), x)
                                }
                                HChoice::Range(hr) => {
                                    let (a, b, dn) = self.range_parts(hr);
                                    (
                                        format!("(({dn}) ? ({b}) : ({a}))", dn = dn, a = a, b = b),
                                        format!("(({dn}) ? ({a}) : ({b}))", dn = dn, a = a, b = b),
                                    )
                                }
                                HChoice::Others => continue,
                            };
                            if first {
                                let _ = writeln!(body, "{} = {}; {} = {};", lo, a, hi, b);
                                first = false;
                            } else {
                                let _ = writeln!(
                                    body,
                                    "if ({a} < {lo}) {lo} = {a}; if ({b} > {hi}) {hi} = {b};",
                                    a = a,
                                    b = b,
                                    lo = lo,
                                    hi = hi
                                );
                            }
                        }
                    }
                    let (_, idn) = self.index_left_dir_k(t, k);
                    Some(if idn {
                        (hi, lo, "1".to_string())
                    } else {
                        (lo, hi, "0".to_string())
                    })
                }
                None => None,
            };
            let Some((l, r, dn)) = bounds else {
                self.err(
                    loc,
                    "an aggregate with choices needs a constrained type here",
                );
                return "'{default:0}".into();
            };
            decls.push((format!("{}[]", setv), "bit".into()));
            let _ = writeln!(body, "{} = {}; {} = {}; {} = {};", lv, l, rv, r, dnv, dn);
            let _ = writeln!(body, "{} = new[vh_len({}, {}, {})];", tv, lv, rv, dnv);
            let _ = writeln!(body, "{} = new[{}.size()];", setv, tv);
            let off = |i: &str| {
                format!(
                    "({dn} ? {l} - ({i}) : ({i}) - {l})",
                    dn = dnv,
                    l = lv,
                    i = i
                )
            };
            let mut pos = 0i64;
            for (choices, v) in items {
                // Same rule as a packed aggregate: the value may be an
                // array filling its choice or its positions.
                if n == 1 && self.d.agg_array_value(t, v) {
                    let dst = AggDst::Arr {
                        tv: tv.clone(),
                        setv: setv.clone(),
                        l: lv.clone(),
                        r: rv.clone(),
                        dn: dnv.clone(),
                    };
                    self.place_assoc(&mut body, &dst, choices, &mut pos, v);
                    continue;
                }
                let x = elem(self, v);
                if choices.is_empty() {
                    let _ = writeln!(body, "{}[{}] = {}; {}[{}] = 1;", tv, pos, x, setv, pos);
                    pos += 1;
                    continue;
                }
                for c in choices {
                    match c {
                        HChoice::Others => {
                            let _ = writeln!(
                                body,
                                "foreach ({t}[k]) if (!{s}[k]) {t}[k] = {x};",
                                t = tv,
                                s = setv,
                                x = x
                            );
                        }
                        HChoice::Expr(e) => {
                            let i = self.ex(e);
                            let o = off(&i);
                            let _ = writeln!(
                                body,
                                "{t}[{o}] = {x}; {s}[{o}] = 1;",
                                t = tv,
                                s = setv,
                                o = o,
                                x = x
                            );
                        }
                        HChoice::Range(hr) => {
                            let (a, b, _) = self.range_parts(hr);
                            let o = off("k");
                            let _ = writeln!(
                                body,
                                "for (longint k = (({a}) < ({b}) ? ({a}) : ({b})); k <= (({a}) < ({b}) ? ({b}) : ({a})); k++) begin {t}[{o}] = {x}; {s}[{o}] = 1; end",
                                a = a,
                                b = b,
                                t = tv,
                                s = setv,
                                o = o,
                                x = x
                            );
                        }
                    }
                }
            }
        }
        let _ = writeln!(
            body,
            "{} = {}_mk({}, {}, {}, {});",
            agg, name, lv, rv, dnv, tv
        );
        // Declarations go to the enclosing scope; the statements run first.
        for (n, ty) in decls {
            let (n, dims) = match n.strip_suffix("[]") {
                Some(b) => (b.to_string(), "[]"),
                None => (n, ""),
            };
            self.temps.push((format!("{}{}", n, dims), ty));
        }
        self.pre_stmts.push((agg.clone(), name, body));
        agg
    }
}

// ---- statements, subprograms, processes, kernel ----------------------------------

impl<'a> Lw<'a> {
    /// Lower a statement list, indented.
    fn stmts(&mut self, stmts: &[HStmt], ind: usize) -> String {
        let mut out = String::new();
        for s in stmts {
            let body = self.stmt(s, ind);
            for (name, ty, st) in std::mem::take(&mut self.pre_stmts) {
                self.temps.push((name, ty));
                for line in st.lines() {
                    let _ = writeln!(out, "{}{}", " ".repeat(ind), line);
                }
            }
            out.push_str(&body);
        }
        out
    }

    /// For an expression that is a slice with static bounds of a packed
    /// value: the slice's base and (the slice's offset in it, the slice's
    /// bounds), so an element of the slice selects the base once.
    fn pk_slice_base<'h>(&mut self, b: &'h HExpr) -> (&'h HExpr, Option<(i64, Bounds)>) {
        if let HExprKind::Slice(bb, r) = &b.kind
            && matches!(self.erepr(bb), Repr::Pk(..))
            && let Some(sb) = self.range_bounds(r)
            && let Some(bbnd) = self.shape(bb)
            && sb.1 == bbnd.1
        {
            let off = match bbnd.1 {
                Dir::To => sb.0 - bbnd.0,
                Dir::Downto => bbnd.0 - sb.0,
            };
            if off >= 0 {
                return (bb, Some((off, sb)));
            }
        }
        (b, None)
    }

    /// `extra + off` (SV), folded when `off` is a literal.
    fn add_off(extra: i64, off: &str) -> String {
        if extra == 0 {
            return off.to_string();
        }
        match off.parse::<i64>() {
            Ok(k) => (extra + k).to_string(),
            Err(_) => format!("({} + {})", extra, off),
        }
    }

    /// Whether an assignment target is, or is part of, a variable of a
    /// record or struct-array representation.
    fn struct_root(&mut self, t: &HExpr) -> bool {
        let mut cur = t;
        loop {
            match &cur.kind {
                HExprKind::Index(b, _) | HExprKind::Slice(b, _) | HExprKind::Field(b, _) => {
                    if matches!(self.erepr(cur), Repr::Rec(_) | Repr::Arr(..)) {
                        return true;
                    }
                    cur = b;
                }
                _ => return matches!(self.erepr(cur), Repr::Rec(_) | Repr::Arr(..)),
            }
        }
    }

    /// An lvalue: the target of a variable assignment.
    fn assign_to(&mut self, target: &HExpr, value: String, ind: usize) -> String {
        let pad = " ".repeat(ind);
        let loc = target.loc.clone();
        let (f, l, _) = self.file_line(&loc);
        if let Some(sel) = self.packed_record_lvalue(target) {
            return format!("{}{} = {};\n", pad, sel, value);
        }
        match &target.kind {
            HExprKind::Index(b, idx) => {
                let (b, extra) = self.pk_slice_base(b);
                let mut cur = self.ex(b);
                let mut cr = self.erepr(b);
                let shape0 = match &extra {
                    Some((_, sb)) => Some(*sb),
                    None => self.shape(b),
                };
                for (k, ix) in idx.iter().enumerate() {
                    let i = self.ex(ix);
                    match cr.clone() {
                        Repr::Pk(w, n) => {
                            let bnd = if k == 0 { shape0 } else { None }
                                .unwrap_or((n - 1, Dir::Downto, 0));
                            let off = self.pk_off(&i, bnd, &loc);
                            let off = Self::add_off(extra.as_ref().map(|e| e.0).unwrap_or(0), &off);
                            if self.cur_proc.is_none() {
                                // In a subprogram: by the store helper.
                                let f = self.pk_set_fn(w, n);
                                return format!(
                                    "{}{} = {}({}, {}, {});\n",
                                    pad, cur, f, cur, off, value
                                );
                            }
                            cur = Self::pk_sel(&cur, w, n, &off);
                            cr = Repr::U8;
                        }
                        Repr::Arr(_, er) => {
                            cur = format!(
                                "{c}.d[vh_ix({i}, {c}.l, {c}.r, {c}.dn, {f}, {l})]",
                                c = cur,
                                i = i,
                                f = sv_string(&f),
                                l = l
                            );
                            cr = *er;
                        }
                        _ => break,
                    }
                }
                format!("{}{} = {};\n", pad, cur, value)
            }
            HExprKind::Slice(b, r) => {
                let base = self.ex(b);
                let br = self.erepr(b);
                if let Repr::Pk(w, n) = br {
                    let bb = self.shape(b).unwrap_or((n - 1, Dir::Downto, 0));
                    if let Some(sb) = self.range_bounds(r) {
                        let len = bounds_len(sb);
                        if len == 0 {
                            return String::new();
                        }
                        let off = match bb.1 {
                            Dir::To => sb.0 - bb.0,
                            Dir::Downto => bb.0 - sb.0,
                        };
                        if sb.1 == bb.1 && off >= 0 && off + len <= n {
                            if self.cur_proc.is_none() {
                                let f = self.pk_put_fn(w, n, len);
                                return format!(
                                    "{}{} = {}({}, {}, {});\n",
                                    pad, base, f, base, off, value
                                );
                            }
                            let sel = Self::pk_part(&base, w, n, off, len);
                            return format!("{}{} = {};\n", pad, sel, value);
                        }
                        return format!(
                            "{}vh_fatal($sformatf(\"bound check failure at %s:%0d\", {}, {}));\n",
                            pad,
                            sv_string(&f),
                            l
                        );
                    }
                    // A slice with run-time bounds of a packed variable:
                    // through the struct (the value is a struct too).
                    let fat = self.fat_repr(b.ty, &loc);
                    let Repr::Arr(name, _) = fat.clone() else {
                        return String::new();
                    };
                    let bsv = self.bounds_sv(bb);
                    let bf = self.coerce(base.clone(), &br, &fat, Some(bsv.clone()), &loc);
                    let (left, _, _) = self.range_parts(r);
                    let put = format!(
                        "{name}_put({bf}, vh_ix({left}, {bl}, {brr}, {bdn}, {f}, {l}), {value}, {f}, {l})",
                        name = name,
                        bf = bf,
                        left = left,
                        bl = bsv.0,
                        brr = bsv.1,
                        bdn = bsv.2,
                        f = sv_string(&f),
                        l = l,
                        value = value
                    );
                    let back = self.coerce(put, &fat, &br, None, &loc);
                    return format!("{}{} = {};\n", pad, base, back);
                }
                let name = self.arr_name(b.ty, &loc);
                let (left, _right, _dn) = self.range_parts(r);
                format!(
                    "{pad}{base} = {name}_put({base}, vh_ix({left}, {base}.l, {base}.r, {base}.dn, {f}, {l}), {value}, {f}, {l});\n",
                    pad = pad,
                    base = base,
                    name = name,
                    left = left,
                    f = sv_string(&f),
                    l = l,
                    value = value
                )
            }
            _ => {
                let t = self.ex(target);
                format!("{}{} = {};\n", pad, t, value)
            }
        }
    }

    /// The value to store in an object of type `t` (array: length check
    /// and the target's bounds; scalar: range check).
    fn store_value(&mut self, target: &HExpr, v: &HExpr) -> String {
        let t = target.ty;
        let tr = self.erepr(target);
        match tr {
            Repr::Pk(..) => self.ex_as(v, &tr),
            Repr::Arr(ref name, _) => {
                let x = self.ex_as(v, &tr);
                if matches!(target.kind, HExprKind::Slice(..)) {
                    return x;
                }
                let tv = self.ex(target);
                let (f, l, _) = self.file_line(&v.loc);
                format!("{}_conv({}, {}, {}, {})", name, tv, x, sv_string(&f), l)
            }
            Repr::I32 | Repr::I64 if self.d.is_integer(t) => {
                let x = self.ex(v);
                self.checked_int(x, t, &v.loc)
            }
            Repr::Rec(_) => {
                let x = self.ex(v);
                self.rec_conv(t, x, &v.loc)
            }
            _ => self.ex(v),
        }
    }

    /// A record value converted to record subtype `t` (§14.7.3.1): each
    /// array element takes the bounds of its constrained element subtype.
    fn rec_conv(&mut self, t: TypeId, x: String, loc: &Loc) -> String {
        let fields = self.d.record_fields(t);
        let storage = self.field_storage(t);
        let mut body = String::new();
        let mut name = String::new();
        let (f, l, _) = self.file_line(loc);
        for (k, (_, ft)) in fields.iter().enumerate() {
            let Repr::Arr(an, _) = self.repr(storage[k], loc) else {
                continue;
            };
            if self.ndims(*ft) != 1 {
                continue;
            }
            let Some((bl, br, bdn)) = self.dim_bounds(*ft, 0) else {
                continue;
            };
            if name.is_empty() {
                self.tmp += 1;
                name = format!("vh_rcv{}", self.tmp);
                let _ = writeln!(body, "{} = {};", name, x);
            }
            let _ = writeln!(
                body,
                "{n}.f{k} = {an}_rb({n}.f{k}, {bl}, {br}, {bdn}, {f}, {l});",
                n = name,
                k = k,
                an = an,
                bl = bl,
                br = br,
                bdn = bdn,
                f = sv_string(&f),
                l = l
            );
        }
        if name.is_empty() {
            return x;
        }
        let ts = self.repr(t, loc).sv();
        self.pre_stmts.push((name.clone(), ts, body));
        name
    }

    fn stmt(&mut self, s: &HStmt, ind: usize) -> String {
        let pad = " ".repeat(ind);
        match &s.kind {
            HStmtKind::Null => String::new(),
            // A sequential block's object (VHDL-2019), initialised as a
            // subprogram's locals are, each time the block runs.
            HStmtKind::InitObj(l) => {
                let o = self.d.objects[*l].clone();
                if o.kind == ObjKind::Constant && o.static_val.is_some() {
                    return String::new();
                }
                let target = HExpr {
                    kind: HExprKind::Obj(*l),
                    ty: o.ty,
                    loc: o.loc.clone(),
                };
                if self.struct_root(&target) {
                    self.proc_slow = true;
                }
                let r = self.obj_repr(*l, &o.loc);
                let v = match (&o.init, &r) {
                    (Some(i), _) => self.store_value_init(&target, i),
                    (None, Repr::Pk(w, n)) => self.pk_default(o.ty, *w, *n),
                    (None, _) => self.default_value(o.ty, &o.loc),
                };
                self.assign_to(&target, v, ind)
            }
            HStmtKind::VarAssign { target, value } => {
                if let HExprKind::Slice(b, _) = &target.kind
                    && self.moving_slice(target).is_some()
                {
                    if self.struct_root(b) {
                        self.proc_slow = true;
                    }
                    if let Some(code) = self.assign_moving(target, value, ind) {
                        return code;
                    }
                }
                if self.struct_root(target) {
                    self.proc_slow = true;
                }
                let v = self.store_value(target, value);
                self.assign_to(target, v, ind)
            }
            HStmtKind::Force { target, value } => self.force(target, value.as_ref(), ind),
            HStmtKind::Assert {
                cond,
                report,
                severity,
            } => {
                let (f, l, c) = self.file_line(&s.loc);
                let is_assert = cond.is_some();
                let test = cond.as_ref().map(|c| self.condition(c, ind));
                let sev = match severity {
                    Some(x) => self.ex(x),
                    None => {
                        if is_assert {
                            "2".into()
                        } else {
                            "0".into()
                        }
                    }
                };
                let msg = match report {
                    Some(m) => format!("vh_sv({})", self.ex(m)),
                    None => "\"Assertion violation.\"".into(),
                };
                let call = format!(
                    "vh_report({}, {}, {}, {}, {}, {});",
                    sv_string(&f),
                    l,
                    c,
                    sev,
                    msg,
                    is_assert as u8
                );
                match test {
                    // The message and the severity are evaluated only when
                    // the condition is false (§10.3).
                    Some((pre, c)) => {
                        let body = self.flush_pre(ind + 2);
                        if body.is_empty() {
                            format!("{pre}{pad}if (!({c})) {call}\n")
                        } else {
                            format!("{pre}{pad}if (!({c})) begin\n{body}{pad}  {call}\n{pad}end\n")
                        }
                    }
                    None => format!("{}{}\n", pad, call),
                }
            }
            HStmtKind::If(branches, else_b) => {
                // A condition that folds (a specialisation's bounds) drops
                // its branch, or the branches after it.
                let mut out = String::new();
                let mut n = 0;
                let mut nested = 0;
                let mut taken = false;
                for (c, body) in branches {
                    let (pre, cv) = match self.static_cond(c) {
                        Some(false) => continue,
                        Some(true) => (String::new(), "1".to_string()),
                        None => self.condition(c, ind),
                    };
                    // §10.8: a condition is evaluated only when the ones
                    // before it are false. The temporaries of an `elsif` go
                    // into the `else`, with the test nested after them.
                    let mut lead = if n == 0 { "" } else { "end else " };
                    if n > 0 && !pre.is_empty() {
                        let _ = writeln!(out, "{}end else begin", pad);
                        nested += 1;
                        lead = "";
                    }
                    out.push_str(&pre);
                    let _ = writeln!(out, "{}{}if ({}) begin", pad, lead, cv);
                    out.push_str(&self.stmts(body, ind + 2));
                    n += 1;
                    if cv == "1" {
                        taken = true;
                        break;
                    }
                }
                if let Some(e) = else_b
                    && !taken
                {
                    if n == 0 {
                        return self.stmts(e, ind);
                    }
                    let _ = writeln!(out, "{}end else begin", pad);
                    out.push_str(&self.stmts(e, ind + 2));
                }
                if n > 0 {
                    for _ in 0..=nested {
                        let _ = writeln!(out, "{}end", pad);
                    }
                }
                out
            }
            HStmtKind::Case { expr, alts } => self.case(expr, alts, ind),
            HStmtKind::Loop {
                label,
                scheme,
                body,
            } => self.loop_(*label, scheme, body, ind, &s.loc),
            HStmtKind::Next(label, cond) | HStmtKind::Exit(label, cond) => {
                let is_exit = matches!(s.kind, HStmtKind::Exit(..));
                let inner = self.loops.last().copied();
                let act = if inner == Some(*label) {
                    if is_exit {
                        "break;".to_string()
                    } else {
                        "continue;".to_string()
                    }
                } else {
                    self.loop_flags.insert(*label);
                    format!(
                        "begin vh_{}{} = 1; break; end",
                        if is_exit { "x" } else { "n" },
                        label
                    )
                };
                match cond {
                    Some(c) => {
                        let cv = self.ex(c);
                        format!("{}if ({}) {}\n", pad, cv, act)
                    }
                    None => format!("{}{}\n", pad, act),
                }
            }
            HStmtKind::Return(v) => match v {
                Some(x) => {
                    let e = match self.cur_ret.clone() {
                        Some(r) => self.ex_as(x, &r),
                        None => self.ex(x),
                    };
                    format!("{}return {};\n", pad, e)
                }
                None => format!("{}return;\n", pad),
            },
            HStmtKind::Wait { on, until, timeout } => {
                self.wait(on, until.as_ref(), timeout.as_ref(), ind, &s.loc)
            }
            HStmtKind::SignalAssign {
                target,
                delay,
                waves,
            } => self.signal_assign(target, delay.as_ref(), waves, ind),
            HStmtKind::Call(sub, args) => self.proc_call(*sub, args, ind, &s.loc),
        }
    }

    fn case(&mut self, expr: &HExpr, alts: &[(Vec<HChoice>, Vec<HStmt>)], ind: usize) -> String {
        let pad = " ".repeat(ind);
        let mut out = String::new();
        let is_arr = matches!(
            self.d.types[self.base(expr.ty)].kind,
            TypeKind::Array { .. }
        );
        if is_arr {
            let xr = self.erepr(expr);
            let x = self.ex(expr);
            let name = self.arr_name(expr.ty, &expr.loc);
            let fat = self.fat_repr(expr.ty, &expr.loc);
            // §10.9: the expression is evaluated once, before any choice is
            // compared, so its temporaries come before the first test.
            let mut heads = Vec::new();
            for (choices, _) in alts {
                let mut conds = Vec::new();
                for c in choices {
                    conds.push(match c {
                        HChoice::Others => "1".to_string(),
                        HChoice::Expr(e) => match &xr {
                            Repr::Pk(..) => {
                                let l = self.ex_as(e, &xr);
                                format!("({} == {})", x, l)
                            }
                            _ => {
                                let l = self.ex_as(e, &fat);
                                format!("{}_eq({}, {})", name, x, l)
                            }
                        },
                        HChoice::Range(_) => "0".to_string(),
                    });
                }
                heads.push(conds.join(" || "));
            }
            out.push_str(&self.flush_pre(ind));
            for (k, ((_, body), head)) in alts.iter().zip(heads).enumerate() {
                let lead = if k == 0 { "" } else { "end else " };
                let _ = writeln!(out, "{}{}if ({}) begin", pad, lead, head);
                out.push_str(&self.stmts(body, ind + 2));
            }
            let _ = writeln!(out, "{}end", pad);
            return out;
        }
        let x = self.ex(expr);
        // As above (§10.9): the temporaries come before the `case`.
        let mut heads = Vec::new();
        for (choices, _) in alts {
            let mut labels = Vec::new();
            let mut others = false;
            for c in choices {
                match c {
                    HChoice::Others => others = true,
                    HChoice::Expr(e) => labels.push(self.ex(e)),
                    HChoice::Range(r) => {
                        let (a, b, _) = self.range_parts(r);
                        if r.dir == Dir::Downto {
                            labels.push(format!("[{}:{}]", b, a));
                        } else {
                            labels.push(format!("[{}:{}]", a, b));
                        }
                    }
                }
            }
            heads.push(if others {
                "default".to_string()
            } else {
                labels.join(", ")
            });
        }
        out.push_str(&self.flush_pre(ind));
        let _ = writeln!(out, "{}case ({}) inside", pad, x);
        for ((_, body), head) in alts.iter().zip(heads) {
            let _ = writeln!(out, "{}  {}: begin", pad, head);
            out.push_str(&self.stmts(body, ind + 4));
            let _ = writeln!(out, "{}  end", pad);
        }
        let _ = writeln!(out, "{}endcase", pad);
        out
    }

    fn loop_(
        &mut self,
        label: usize,
        scheme: &HLoop,
        body: &[HStmt],
        ind: usize,
        _loc: &Loc,
    ) -> String {
        let pad = " ".repeat(ind);
        let outer_ranges = self.loop_ranges.len();
        if let HLoop::For(o, r) = scheme
            && let Some(range) = &r.static_val
            && let (Value::Int(l), Value::Int(r)) = (&range.left, &range.right)
        {
            let name = self.obj_name(*o);
            self.loop_ranges.push((*o, name, *l.min(r), *l.max(r)));
        }
        self.loops.push(label);
        let inner = self.stmts(body, ind + 2);
        self.loop_ranges.truncate(outer_ranges);
        self.loops.pop();
        let mut out = String::new();
        // Flags of exit/next statements of this loop from inner loops.
        let flagged = self.loop_flags.contains(&label);
        if flagged {
            self.temps.push((format!("vh_x{}", label), "bit".into()));
            self.temps.push((format!("vh_n{}", label), "bit".into()));
            let _ = writeln!(out, "{}vh_x{} = 0;", pad, label);
        }
        let after_inner = |out: &mut String| {
            // An inner loop finished with a flag for an outer loop.
            let _ = out;
        };
        after_inner(&mut out);
        match scheme {
            HLoop::Plain => {
                let _ = writeln!(out, "{}forever begin", pad);
            }
            HLoop::While(c) => {
                let (pre, cv) = self.condition(c, ind + 2);
                if pre.is_empty() {
                    let _ = writeln!(out, "{}while ({}) begin", pad, cv);
                } else {
                    // §10.10: the condition is evaluated before each turn,
                    // and so are its temporaries.
                    let _ = writeln!(out, "{}forever begin", pad);
                    out.push_str(&pre);
                    let _ = writeln!(out, "{}  if (!({})) break;", pad, cv);
                }
            }
            HLoop::For(o, r) => {
                let (a, b, dn) = self.range_parts(r);
                let v = self.obj_name(*o);
                // Literal bounds have no evaluation side effects. Keep the
                // general form when either bound is determined at run time.
                if let Some(range) = &r.static_val {
                    if !self.temps.iter().any(|(m, _)| m == &v) {
                        self.temps.push((v.clone(), "longint".into()));
                    }
                    let (cmp, step) = if range.dir == Dir::Downto {
                        (">=", "-")
                    } else {
                        ("<=", "+")
                    };
                    let _ = writeln!(out, "{pad}for ({v} = {a}; {v} {cmp} {b}; {v} = {v} {step} 1) begin");
                } else {
                    // The parameter is a temporary of the scope, not declared by
                    // the loop: a loop declaring its variable is interpreted.
                    for (n, t) in [
                        (v.clone(), "longint"),
                        (format!("{}_dn", v), "bit"),
                        (format!("{}_end", v), "longint"),
                    ] {
                        if !self.temps.iter().any(|(m, _)| *m == n) {
                            self.temps.push((n, t.into()));
                        }
                    }
                    let _ = writeln!(out, "{}{}_dn = {};", pad, v, dn);
                    let _ = writeln!(out, "{}{}_end = {};", pad, v, b);
                    let _ = writeln!(
                        out,
                        "{pad}for ({v} = {a}; {v}_dn ? {v} >= {v}_end : {v} <= {v}_end; {v} = {v}_dn ? {v} - 1 : {v} + 1) begin",
                        pad = pad,
                        v = v,
                        a = a
                    );
                }
            }
        }
        if flagged {
            let _ = writeln!(out, "{}  vh_n{} = 0;", pad, label);
        }
        out.push_str(&inner);
        let _ = writeln!(out, "{}end", pad);
        // Propagate exits of outer loops through this one.
        let outer: Vec<usize> = self.loops.clone();
        for ol in outer {
            if self.loop_flags.contains(&ol) {
                let inner_most = self.loops.last() == Some(&ol);
                let _ = writeln!(out, "{}if (vh_x{ol}) break;", pad, ol = ol);
                let _ = writeln!(
                    out,
                    "{}if (vh_n{ol}) {};",
                    pad,
                    if inner_most { "continue" } else { "break" },
                    ol = ol
                );
            }
        }
        out
    }

    fn proc_call(&mut self, sub: SubId, args: &[HExpr], ind: usize, loc: &Loc) -> String {
        let pad = " ".repeat(ind);
        let info = self.d.subprograms[sub].clone();
        match info.builtin.clone() {
            Some(Builtin::Native(n)) => match n.as_str() {
                "env.finish" | "env.stop" => {
                    let word = if n == "env.finish" {
                        "finished"
                    } else {
                        "stopped"
                    };
                    format!(
                        "{}begin $display(\"simulation {} @%s\", vh_time_at($time)); vh_stop = 1; $finish; end\n",
                        pad, word
                    )
                }
                n if n.starts_with("textio.") => {
                    self.textio_call(&n["textio.".len()..], &info, args, ind, loc)
                }
                "file.truncate" => {
                    self.files = true;
                    let f = self.ex(&args[0]);
                    let (size, origin) = (self.ex(&args[1]), self.ex(&args[2]));
                    format!("{}vh_ftrunc({}, {}, {});\n", pad, f, size, origin)
                }
                "file.rewind" | "file.seek" => {
                    self.files = true;
                    let f = self.ex(&args[0]);
                    let (off, origin) = if n == "file.seek" {
                        (self.ex(&args[1]), self.ex(&args[2]))
                    } else {
                        ("0".to_string(), "0".to_string())
                    };
                    format!("{}vh_fseekto({}, {}, {});\n", pad, f, off, origin)
                }
                n if n.starts_with("env.") && n != "env.get_call_path" => {
                    if let Some(code) = self.env_proc(&n["env.".len()..], args, ind, loc) {
                        return code;
                    }
                    self.err(loc, format!("'{}' is not supported yet", n.replace("env.", "std.env.")));
                    String::new()
                }
                _ => {
                    self.err(
                        loc,
                        format!(
                            "'{}' is not supported yet",
                            n.replace("env.", "std.env.")
                                .replace("textio.", "std.textio.")
                        ),
                    );
                    String::new()
                }
            },
            Some(
                b @ (Builtin::FileOpen
                | Builtin::FileClose
                | Builtin::Read
                | Builtin::Write
                | Builtin::Flush),
            ) => self.file_call(&b, args, ind, loc),
            Some(Builtin::Deallocate) => {
                let key = self.heap(args[0].ty, loc);
                let p = self.ex(&args[0]);
                format!(
                    "{pad}begin if ({p} != 0) vh_heap_{k}.delete({p}); {p} = 0; end\n",
                    pad = pad,
                    p = p,
                    k = key
                )
            }
            Some(_) => {
                self.err(
                    loc,
                    format!("procedure '{}' is not supported yet", info.name),
                );
                String::new()
            }
            None if self.needs_spec(sub) => {
                if !self.captures(sub).is_empty() {
                    self.err(
                        loc,
                        format!(
                            "procedure '{}' waits or assigns signals and names objects of its enclosing subprogram: not supported yet",
                            info.name
                        ),
                    );
                    return String::new();
                }
                self.spec_call(sub, args, ind, loc)
            }
            None => {
                if let Some(k) = self.try_specialise(sub, args) {
                    return self.pspec_proc_call(k, args, ind, loc);
                }
                self.need_sub(sub);
                let mut a = Vec::new();
                let (mut before, mut after) = (String::new(), String::new());
                for (p, x) in info.params.iter().zip(args) {
                    let writes = matches!(
                        self.d.objects[*p].kind,
                        ObjKind::Param(ObjClass::Variable, Mode::Out | Mode::InOut)
                    );
                    let pr = self.repr(self.d.objects[*p].ty, loc);
                    let ar = self.erepr(x);
                    if writes && (matches!(x.kind, HExprKind::Slice(..)) || pr != ar) {
                        // A slice actual of an out/inout parameter, or one of
                        // another representation: through a temporary stored
                        // back into the actual after the call (§4.2.2.2).
                        self.tmp += 1;
                        let t = format!("vh_sa{}", self.tmp);
                        self.temps.push((t.clone(), pr.sv()));
                        let v = self.ex_as(x, &pr);
                        let _ = writeln!(before, "{}{} = {};", pad, t, v);
                        let bsv = self.shape(x).map(|b| self.bounds_sv(b));
                        let back = self.coerce(t.clone(), &pr, &ar, bsv, loc);
                        after.push_str(&self.assign_to(x, back, ind));
                        a.push(t);
                    } else {
                        a.extend(self.arg_values(*p, x));
                    }
                }
                a.extend(self.capture_args(sub));
                format!(
                    "{}{}{}({});\n{}",
                    before,
                    pad,
                    self.sub_name(sub),
                    a.join(", "),
                    after
                )
            }
        }
    }

    /// Whether a procedure (transitively) waits, and whether it
    /// (transitively) assigns signals.
    fn sub_effects(&self, s: SubId) -> (bool, bool) {
        fn walk(d: &Design, stmts: &[HStmt], seen: &mut BTreeSet<SubId>, fx: &mut (bool, bool)) {
            for s in stmts {
                match &s.kind {
                    HStmtKind::Wait { .. } => fx.0 = true,
                    HStmtKind::SignalAssign { .. } => fx.1 = true,
                    HStmtKind::If(b, e) => {
                        for (_, x) in b {
                            walk(d, x, seen, fx);
                        }
                        if let Some(x) = e {
                            walk(d, x, seen, fx);
                        }
                    }
                    HStmtKind::Case { alts, .. } => {
                        for (_, x) in alts {
                            walk(d, x, seen, fx);
                        }
                    }
                    HStmtKind::Loop { body, .. } => walk(d, body, seen, fx),
                    HStmtKind::Call(c, _) => {
                        if seen.insert(*c)
                            && let Some(b) = &d.subprograms[*c].body
                        {
                            walk(d, &b.stmts, seen, fx);
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut fx = (false, false);
        let mut seen = BTreeSet::from([s]);
        if let Some(b) = &self.d.subprograms[s].body {
            walk(self.d, &b.stmts, &mut seen, &mut fx);
        }
        fx
    }

    fn sub_waits(&self, s: SubId) -> bool {
        self.sub_effects(s).0
    }

    /// Whether a procedure is lowered per calling process (`elab::Spec`):
    /// it waits, assigns signals or has signal parameters.
    fn needs_spec(&self, s: SubId) -> bool {
        let info = &self.d.subprograms[s];
        if info.is_function || info.body.is_none() {
            return false;
        }
        let (w, a) = self.sub_effects(s);
        w || a
            || info
                .params
                .iter()
                .any(|p| matches!(self.d.objects[*p].kind, ObjKind::Param(ObjClass::Signal, _)))
    }

    fn subprogram(&mut self, s: SubId) {
        self.subprogram_with(s, None);
    }

    /// Lower subprogram `s`, as specialisation `spec` when given (its
    /// formals and locals with the specialisation's bounds).
    fn subprogram_with(&mut self, s: SubId, spec: Option<usize>) {
        let info = self.d.subprograms[s].clone();
        let Some(body) = info.body.clone() else {
            let loc = info.loc.clone().unwrap_or(Loc {
                file: 0,
                span: 0..0,
            });
            self.err(&loc, format!("subprogram '{}' has no body", info.name));
            return;
        };
        let loc = info.loc.clone().unwrap_or(Loc {
            file: 0,
            span: 0..0,
        });
        if self.sub_waits(s) {
            self.err(
                &loc,
                "procedures with wait statements are not supported yet",
            );
            return;
        }
        let saved_temps = std::mem::take(&mut self.temps);
        let saved_proc = self.cur_proc.take();
        let saved_env = std::mem::replace(&mut self.spec_env, spec);
        let ret_repr = match spec {
            Some(k) => self.pspecs[k].ret.clone(),
            None => info.ret.map(|rt| self.repr(rt, &loc)),
        };
        let saved_ret = std::mem::replace(&mut self.cur_ret, ret_repr.clone());
        // A method: its object is the first parameter.
        let me = if self.d.method_of.contains_key(&s) {
            Some(self.obj_name(info.params[0]))
        } else {
            None
        };
        let saved_self = std::mem::replace(&mut self.cur_self, me);
        let mut params = Vec::new();
        for p in &info.params {
            params.extend(self.param_decls(*p, &loc));
        }
        params.extend(self.capture_decls(s, &loc));
        let mut locals = String::new();
        let mut inits = String::new();
        for l in &body.locals {
            let o = self.d.objects[*l].clone();
            let r = self.obj_repr(*l, &o.loc);
            let _ = writeln!(locals, "    {} {};", r.sv(), self.obj_name(*l));
            // A sequential block's object: initialised when the block runs.
            if self.d.block_objs.contains(l) {
                continue;
            }
            let v = match (&o.init, &r) {
                (Some(i), _) => {
                    let target = HExpr {
                        kind: HExprKind::Obj(*l),
                        ty: o.ty,
                        loc: o.loc.clone(),
                    };
                    self.store_value_init(&target, i)
                }
                (None, Repr::Pk(w, n)) => self.pk_default(o.ty, *w, *n),
                (None, _) => self.default_value(o.ty, &o.loc),
            };
            let flushed = self.flush_pre(4);
            inits.push_str(&flushed);
            let _ = writeln!(inits, "    {} = {};", self.obj_name(*l), v);
            if matches!(o.kind, ObjKind::File) {
                let open = self.file_decl_open(*l, 4);
                inits.push_str(&open);
            }
        }
        if let Some(fast) = self.std_logic_read(&info) {
            inits.push_str(&fast);
        }
        let stmts = self.stmts(&body.stmts, 4);
        let mut temps = String::new();
        for (n, t) in std::mem::take(&mut self.temps) {
            let _ = writeln!(temps, "    {} {};", t, n);
        }
        let ret = match ret_repr {
            Some(r) => r.sv(),
            None => "void".into(),
        };
        let name = match spec {
            Some(k) => self.pspecs[k].name.clone(),
            None => self.sub_name(s),
        };
        let _ = write!(
            self.sub_items,
            "  function automatic {} {}({});\n{}{}{}{}  endfunction\n",
            ret,
            name,
            params.join(", "),
            locals,
            temps,
            inits,
            stmts
        );
        self.temps = saved_temps;
        self.cur_proc = saved_proc;
        self.cur_self = saved_self;
        self.cur_ret = saved_ret;
        self.spec_env = saved_env;
    }

    /// A new object of protected type `t` (§5.6.2): the next handle, with
    /// the body's variables at their initial values. Returns the call.
    fn prot_new(&mut self, t: TypeId, loc: &Loc) -> String {
        let f = format!("vh_pnew{}", t);
        if self.prots.contains(&t) {
            return format!("{}()", f);
        }
        self.prots.insert(t);
        let Some(info) = self.d.protected.get(&t).cloned() else {
            return "0".into();
        };
        if !info.has_body {
            self.err(
                loc,
                format!("protected type '{}' has no body", self.d.types[t].name),
            );
        }
        let saved_temps = std::mem::take(&mut self.temps);
        let saved_pre = std::mem::take(&mut self.pre_stmts);
        let saved_self = self.cur_self.replace("vh_pself".into());
        let mut decls = String::new();
        let mut inits = String::new();
        for v in &info.vars {
            let o = self.d.objects[*v].clone();
            let r = self.repr(o.ty, &o.loc);
            let _ = writeln!(decls, "  {} vh_pv{}[longint];", r.sv(), v);
            let val = match &o.init {
                Some(i) => {
                    let target = HExpr {
                        kind: HExprKind::Obj(*v),
                        ty: o.ty,
                        loc: o.loc.clone(),
                    };
                    self.store_value_init(&target, i)
                }
                None => self.default_value(o.ty, &o.loc),
            };
            let pre = self.flush_pre(4);
            inits.push_str(&pre);
            let _ = writeln!(inits, "    vh_pv{}[vh_pself] = {};", v, val);
        }
        let mut temps = String::new();
        for (n, ty) in std::mem::take(&mut self.temps) {
            let _ = writeln!(temps, "    {} {};", ty, n);
        }
        self.temps = saved_temps;
        self.pre_stmts = saved_pre;
        self.cur_self = saved_self;
        let _ = write!(
            self.prot_defs,
            "  longint vh_pt{t}_n;\n{decls}  function automatic longint {f}();\n    longint vh_pself;\n{temps}    vh_pt{t}_n++;\n    vh_pself = vh_pt{t}_n;\n{inits}    return vh_pself;\n  endfunction\n",
            t = t,
            decls = decls,
            f = f,
            temps = temps,
            inits = inits
        );
        format!("{}()", f)
    }

    fn store_value_init(&mut self, target: &HExpr, v: &HExpr) -> String {
        // An object's initial value: an array takes its declared bounds when
        // the subtype is constrained, else the value's own.
        let tr = self.erepr(target);
        if let Repr::Pk(..) = tr {
            return self.ex_as(v, &tr);
        }
        if let Repr::Arr(name, _) = tr.clone()
            && self.ndims(target.ty) == 1
            && let Some((bl, br, bdn)) = self.dim_bounds(target.ty, 0)
        {
            let x = self.ex_as(v, &tr);
            let (f, l, _) = self.file_line(&v.loc);
            return format!(
                "{}_rb({}, {}, {}, {}, {}, {})",
                name,
                x,
                bl,
                br,
                bdn,
                sv_string(&f),
                l
            );
        }
        if let Repr::Arr(name, _) = tr.clone()
            && self.static_bounds(target.ty).is_some()
        {
            let x = self.ex_as(v, &tr);
            let d = self.default_value(target.ty, &target.loc);
            let (f, l, _) = self.file_line(&v.loc);
            return format!("{}_conv({}, {}, {}, {})", name, d, x, sv_string(&f), l);
        }
        let x = self.ex(v);
        if self.d.is_integer(target.ty) {
            return self.checked_int(x, target.ty, &v.loc);
        }
        if let Repr::Rec(_) = self.repr(target.ty, &target.loc) {
            return self.rec_conv(target.ty, x, &v.loc);
        }
        x
    }

    fn flush_pre(&mut self, ind: usize) -> String {
        self.flush_pre_from(0, ind)
    }

    /// The pending statements from number `mark` on.
    fn flush_pre_from(&mut self, mark: usize, ind: usize) -> String {
        let mut out = String::new();
        for (name, ty, st) in self.pre_stmts.split_off(mark) {
            self.temps.push((name, ty));
            for line in st.lines() {
                let _ = writeln!(out, "{}{}", " ".repeat(ind), line);
            }
        }
        out
    }

    /// A condition, and the statements to run each time just before it is
    /// tested (the temporaries that hold an array element or a function's
    /// result to select from). They belong neither in the branch that the
    /// condition guards nor before the conditions that come first (§10.2,
    /// §10.3, §10.8, §10.10).
    pub(super) fn condition(&mut self, c: &HExpr, ind: usize) -> (String, String) {
        let mark = self.pre_stmts.len();
        let cv = self.ex(c);
        (self.flush_pre_from(mark, ind), cv)
    }

    /// The SV element type of an array struct (from its name).
    fn arr_elem_sv(&self, name: &str) -> String {
        match &name["vh_a_".len()..] {
            "u8" => "byte unsigned".into(),
            "u32" => "int unsigned".into(),
            "i32" => "int".into(),
            "i64" => "longint".into(),
            "r" => "real".into(),
            other => {
                if let Some(rest) = other.strip_prefix("pk")
                    && let Some((w, n)) = rest.split_once('_')
                    && let (Ok(w), Ok(n)) = (w.parse::<i64>(), n.parse::<i64>())
                {
                    return format!("bit [{}:0]", w * n - 1);
                }
                other.to_string()
            }
        }
    }

    /// Equality of two values of a representation (SV expression).
    fn eq_expr(&self, r: &Repr, a: &str, b: &str) -> String {
        match r {
            Repr::Arr(n, _) => format!("{}_eq({}, {})", n, a, b),
            Repr::Rec(n) => format!("{}_eq({}, {})", n, a, b),
            _ => format!("({} == {})", a, b),
        }
    }
}

/// Where `place_array` stores an aggregate's elements.
enum AggDst {
    /// A packed temporary of `n` elements of `w` bits with static bounds
    /// `b`, stored through `setf`; `set` is its mask of named elements.
    Pk {
        agg: String,
        setf: String,
        set: Option<String>,
        w: u32,
        n: i64,
        b: Bounds,
    },
    /// The dynamic array of an aggregate struct, its mask of named
    /// elements and the variables holding its bounds.
    Arr {
        tv: String,
        setv: String,
        l: String,
        r: String,
        dn: String,
    },
}

impl AggDst {
    /// Store `elem` at offset `off` (from the left) and mark it named.
    fn store(&self, off: &str, elem: &str) -> String {
        match self {
            AggDst::Pk { agg, setf, set, n, .. } => {
                let mut s = format!("{agg} = {setf}({agg}, {off}, {elem});");
                if let Some(set) = set {
                    let _ = write!(s, " {set} = {set} | ({n}'d1 << ({off}));");
                }
                s
            }
            AggDst::Arr { tv, setv, .. } => format!("{tv}[{off}] = {elem}; {setv}[{off}] = 1;"),
        }
    }
}

/// An array value copied into an aggregate (a temporary).
struct AggSrc {
    src: String,
    /// Packed: element width and count.
    pk: Option<(u32, i64)>,
}

impl AggSrc {
    /// Element `i` (from the left).
    fn elem(&self, i: &str) -> String {
        match self.pk {
            Some((w, n)) => Lw::pk_sel(&self.src, w, n, i),
            None => format!("{}.d[{}]", self.src, i),
        }
    }
    fn len(&self) -> String {
        match self.pk {
            Some((_, n)) => n.to_string(),
            None => format!("{}.d.size()", self.src),
        }
    }
}
