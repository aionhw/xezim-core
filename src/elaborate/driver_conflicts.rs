use super::*;

pub(super) fn simple_lhs_name(expr: &Expression) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(bx_ident) if (&**bx_ident).path.len() == 1 && (&**bx_ident).path[0].selects.is_empty() => { let hier = &**bx_ident;
            Some(hier.path[0].name.name.clone())
        }
        ExprKind::Paren(inner) => simple_lhs_name(inner),
        _ => None,
    }
}

/// If `stmt` is a SYNTHETIC declaration-initializer block (`a = '{...};`
/// built by `module_body.rs` for an unpacked variable's declaration
/// initializer), returns the initialized variable's base name. The synthetic
/// block is a bare whole-variable `BlockingAssign` constructed with
/// `Span::dummy()` (`start==0 && end==0`), so a user-written `initial a
/// = ...;` from real source text (nonzero spans) never matches.
fn synthetic_decl_init_name(stmt: &Statement) -> Option<String> {
    if let StatementKind::BlockingAssign { lvalue, .. } = &stmt.kind {
        if lvalue.span.start == 0
            && lvalue.span.end == 0
            && stmt.span.start == 0
            && stmt.span.end == 0
        {
            return simple_lhs_name(lvalue);
        }
    }
    None
}

pub(super) fn collect_written_idents(stmt: &Statement, out: &mut HashSet<String>) {
    match &stmt.kind {
        StatementKind::BlockingAssign { lvalue, .. }
        | StatementKind::NonblockingAssign { lvalue, .. } => {
            if let Some(n) = simple_lhs_name(lvalue) {
                out.insert(n);
            }
        }
        StatementKind::If {
            then_stmt,
            else_stmt,
            ..
        } => {
            collect_written_idents(then_stmt, out);
            if let Some(eb) = else_stmt {
                collect_written_idents(eb, out);
            }
        }
        StatementKind::Case { items, .. } => {
            for item in items {
                collect_written_idents(&item.stmt, out);
            }
        }
        StatementKind::For { body, init, .. } => {
            for fi in init {
                if let ForInit::Assign { lvalue, .. } = fi {
                    if let Some(n) = simple_lhs_name(lvalue) {
                        out.insert(n);
                    }
                }
            }
            collect_written_idents(body, out);
        }
        StatementKind::Foreach { body, .. } => collect_written_idents(body, out),
        StatementKind::While { body, .. } | StatementKind::DoWhile { body, .. } => {
            collect_written_idents(body, out)
        }
        StatementKind::Repeat { body, .. } => collect_written_idents(body, out),
        StatementKind::Forever { body } => collect_written_idents(body, out),
        StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
            for s in stmts {
                collect_written_idents(s, out);
            }
        }
        StatementKind::TimingControl { stmt, .. } => collect_written_idents(stmt, out),
        StatementKind::Wait { stmt, .. } => collect_written_idents(stmt, out),
        _ => {}
    }
}

/// The kind of process (or continuous assign) that writes a variable, for the
/// §6.5 / §9.2.2 single-writer rules.
#[derive(Clone, Copy, PartialEq, Eq)]
enum WriterKind {
    /// `assign v = ...` onto a variable.
    Continuous,
    /// `always_comb` / `always_latch` (§9.2.2.2, §9.2.2.3).
    Comb,
    /// `always_ff` (§9.2.2.4).
    Ff,
    /// `always`, `initial`, `final`.
    Other,
    /// A declared initialization is procedural for the mixed-driver rule.
    Initialization,
    /// §6.5, §23.3.3: the actual of an instance's OUTPUT port, which the
    /// port connection drives like a continuous assignment.
    Port,
}

/// What an lvalue writes: the variable and the declared-label span of a
/// constant bit or part select (`None` = the whole variable). Selects the
/// check cannot place (a variable or genvar index, an element of an array or
/// of a multi-dimensional packed vector, a struct member) yield nothing, so
/// they are never reported.
fn lvalue_write_spans(
    lv: &Expression,
    elab: &ElaboratedModule,
    out: &mut Vec<(String, Option<(i64, i64)>)>,
) {
    let plain_vector = |n: &str| {
        !elab.arrays.contains_key(n)
            && !elab.packed_signal_elem_widths.contains_key(n)
            && elab.packed_full_dims.get(n).is_none_or(|d| d.len() <= 1)
    };
    match &lv.kind {
        ExprKind::Paren(inner) => lvalue_write_spans(inner, elab, out),
        ExprKind::Concatenation(items) => {
            for item in items {
                lvalue_write_spans(item, elab, out);
            }
        }
        ExprKind::Ident(_) => {
            if let Some(n) = ident_flat_name(lv) {
                out.push((n, None));
            }
        }
        ExprKind::Index { expr, index } => {
            if let Some(n) = ident_flat_name(expr).filter(|n| plain_vector(n)) {
                if let Some(i) = const_eval_i64_with_params(index, Some(&elab.parameters)) {
                    out.push((n, Some((i, i))));
                } else {
                    // #2028 #5: a DYNAMIC bit-select `v[sel]` can address any
                    // bit at runtime, so it conservatively writes the WHOLE
                    // variable — a write of `v[2]` and `v[sel]` (sel==2) must
                    // conflict. The non-constant select otherwise fell through
                    // and was silently dropped (the reference simulator flags
                    // both).
                    out.push((n, None));
                }
            }
            // §6.5: an unpacked ARRAY element `arr[i]` is a write of the
            // element's bit range within the single `arr` signal, so two
            // continuous/procedural writes of the same element conflict but
            // writes of disjoint elements do not. Overlap is judged on the
            // LSB offset of the element within the array's packed layout.
            if let Some(n) = ident_flat_name(expr) {
                if let Some(&(lo, hi, width)) = elab.arrays.get(&n)
                    && let Some(i) = const_eval_i64_with_params(index, Some(&elab.parameters))
                {
                    let (first, last) = if lo <= hi { (lo, hi) } else { (hi, lo) };
                    if i >= first && i <= last {
                        let ordinal = if lo <= hi { i - lo } else { lo - i };
                        let off = (ordinal as u64).saturating_mul(width as u64) as i64;
                        out.push((n, Some((off, off + width as i64 - 1))));
                    }
                } else if elab.arrays.contains_key(&n) {
                    // #2028 #5: a DYNAMIC array element `arr[sel]` can be any
                    // element, so it conservatively writes the whole `arr`.
                    out.push((n, None));
                }
            }
        }
        ExprKind::RangeSelect(bx_range_select) => {let (expr, kind, left, right) = (&bx_range_select.expr, &bx_range_select.kind, &bx_range_select.left, &bx_range_select.right);
            if let Some(n) = ident_flat_name(expr).filter(|n| plain_vector(n)) {
                let a = const_eval_i64_with_params(left, Some(&elab.parameters));
                let b = const_eval_i64_with_params(right, Some(&elab.parameters));
                if let (Some(a), Some(b)) = (a, b) {
                    let span = match kind {
                        RangeKind::Constant => Some((a.min(b), a.max(b))),
                        RangeKind::IndexedUp if b > 0 => Some((a, a + b - 1)),
                        RangeKind::IndexedDown if b > 0 => Some((a - b + 1, a)),
                        _ => None,
                    };
                    if let Some(span) = span {
                        out.push((n, Some(span)));
                    } else {
                        // #2028 #5: a part-select whose span can't be pinned to a
                        // constant range (variable base or an IndexedUp/Down width
                        // that isn't a positive constant) conservatively writes the
                        // whole variable.
                        out.push((n, None));
                    }
                } else {
                    // #2028 #5: dynamic bound(s) => whole variable.
                    out.push((n, None));
                }
            }
        }
        // §6.5: a packed-struct member `s.m` and a packed-array element
        // `p[i]` are writes of the member/element's bit range within the
        // enclosing `s`/`p` signal (the member and element are packed into
        // the parent's storage), so overlapping writes of the same member or
        // element conflict while disjoint members do not.
        ExprKind::MemberAccess(bx_member_access) => {let (expr, member) = (&bx_member_access.expr, &bx_member_access.member);
            if let Some(name) = ident_flat_name(lv)
                && elab.signals.contains_key(&name)
            {
                out.push((name, None));
            } else if let Some(base) = ident_flat_name(expr) {
                // Packed struct: the member's bit offset within `base`.
                if let Some(fields) = elab.packed_struct_fields.get(&base) {
                    if let Some((_, off, width)) =
                        fields.iter().find(|(n, _, _)| n == member.name.as_str())
                    {
                        let off = *off as i64;
                        out.push((base, Some((off, off + *width as i64 - 1))));
                    }
                } else if let Some(names) = elab.struct_members.get(&base) {
                    // Unpacked struct: each member is an independent unit, so
                    // use the member's declaration ordinal as the overlap
                    // discriminator — the same member overlaps itself, distinct
                    // members (and bits) never do.
                    if let Some(i) = names.iter().position(|m| m == member.name.as_str()) {
                        out.push((base, Some((i as i64, i as i64))));
                    }
                }
            }
        }
        _ => {}
    }
}

/// Every lvalue a process body assigns (blocking, nonblocking, or an
/// assignment expression). Calls are not followed.
fn collect_stmt_write_spans(
    stmt: &Statement,
    elab: &ElaboratedModule,
    out: &mut Vec<(String, Option<(i64, i64)>)>,
) {
    use crate::ast::stmt::StatementKind as K;
    match &stmt.kind {
        K::BlockingAssign { lvalue, .. } | K::NonblockingAssign { lvalue, .. } => {
            lvalue_write_spans(lvalue, elab, out)
        }
        // A procedural continuous `assign` (IEEE 1800-2017 §10.6.1) is a
        // procedural writer for the §6.5 mixed-driver rule: a variable written
        // by both a module-level continuous `assign` and a procedural `assign`
        // is illegal. `force`/`deassign`/`release` are a separate layer and do
        // not count as independent drivers here.
        K::ProceduralContinuous(crate::ast::stmt::ProceduralContinuous::Assign {
            lvalue, ..
        }) => lvalue_write_spans(lvalue, elab, out),
        K::Expr(e) => {
            match &e.kind {
                ExprKind::AssignExpr { lvalue, .. } => {
                    lvalue_write_spans(lvalue, elab, out);
                }
                // `v++` / `v--` / `++v` / `--v` statement: the operand is a
                // written lvalue (the increment is a read-modify-write). It
                // writes the whole variable, so emit a bare-name span that
                // overlaps any other write to that variable (matches the
                // reference simulator, which rejects `always_comb v = a;`
                // beside `always_comb v++;`).
                ExprKind::Unary {
                    op:
                        crate::ast::expr::UnaryOp::PreIncr
                        | crate::ast::expr::UnaryOp::PreDecr
                        | crate::ast::expr::UnaryOp::PostIncr
                        | crate::ast::expr::UnaryOp::PostDecr,
                    operand,
                } => {
                    if let Some(n) = simple_lhs_name(operand) {
                        out.push((n, None));
                    }
                }
                _ => {}
            }
        }
        K::If {
            then_stmt,
            else_stmt,
            ..
        } => {
            collect_stmt_write_spans(then_stmt, elab, out);
            if let Some(eb) = else_stmt {
                collect_stmt_write_spans(eb, elab, out);
            }
        }
        K::Case { items, .. } => {
            for item in items {
                collect_stmt_write_spans(&item.stmt, elab, out);
            }
        }
        K::For { body, init, .. } => {
            for fi in init {
                if let ForInit::Assign { lvalue, .. } = fi {
                    lvalue_write_spans(lvalue, elab, out);
                }
            }
            collect_stmt_write_spans(body, elab, out);
        }
        K::Foreach { body, .. }
        | K::While { body, .. }
        | K::DoWhile { body, .. }
        | K::Repeat { body, .. }
        | K::Forever { body } => collect_stmt_write_spans(body, elab, out),
        K::SeqBlock { stmts, .. } | K::ParBlock { stmts, .. } => {
            for s in stmts {
                collect_stmt_write_spans(s, elab, out);
            }
        }
        K::TimingControl { stmt, .. } | K::Wait { stmt, .. } => {
            collect_stmt_write_spans(stmt, elab, out)
        }
        _ => {}
    }
}

/// IEEE 1800-2017 §6.5: a variable may be written by one continuous
/// assignment, or by procedural statements, but not by both and not by two
/// continuous assignments; §9.2.2.2/§9.2.2.3: a variable an `always_comb` or
/// `always_latch` writes shall not be written by any other process;
/// §9.2.2.4: likewise for `always_ff`. Each rule applies per written bit
/// (the longest static prefix), so writers of disjoint constant selects
/// (`v[0]` and `v[1]`) do not conflict.
///
/// Each conflict is an error unless `--relax-driver-conflicts` downgrades it
/// to a warning (every shape here is one the LRM forbids but tools commonly
/// let users accept). Matches the reference simulator's verdicts: two `always_ff` blocks
/// writing one variable are accepted (it does not enforce §9.2.2.4 between
/// them), a write made inside a called function is not attributed to the
/// caller, and a variable driven through an output port conflicts with a
/// continuous assignment or another output port, but not with procedural
/// writes (the reference only warns about those).
pub(super) fn validate_driver_conflicts(
    elab: &ElaboratedModule,
    module: Definition,
    all_defs: Option<&HashMap<String, Definition>>,
) -> Result<(), String> {
    let is_var = |n: &str| {
        elab.signals.contains_key(n)
            && (!elab.nets.contains(n) || !declared_driver_net(elab, n))
    };
    let mut writers = DriverWriters::default();
    let mut next = 0usize;
    for ca in &elab.continuous_assigns {
        let mut spans = Vec::new();
        match ca {
            ContinuousAssignment::PlainLink { lhs, .. } => {
                if is_var(lhs.as_str()) {
                    spans.push((lhs.to_string(), None));
                }
            }
            ContinuousAssignment::Full(f) => lvalue_write_spans(&f.lhs, elab, &mut spans),
        }
        for (n, sp) in spans {
            if is_var(&n) {
                writers
                    .entry(n)
                    .or_default()
                    .push((next, WriterKind::Continuous, sp));
            }
        }
        next += 1;
    }
    // §6.5 / §23.3.3: each output-port connection of an instance in this
    // module is a continuous driver of its actual. §27.4/§27.5: so is each
    // one an instance makes in every iteration or branch that a generate
    // construct elaborates.
    if let Some(defs) = all_defs {
        let mut add_ports = |mi: &ModuleInstantiation| {
            let Some(sub) = defs.get(&mi.module_name.name) else {
                return;
            };
            if !matches!(sub, Definition::Module(_) | Definition::Program(_)) {
                return;
            }
            for hi in &mi.instances {
                for actual in output_port_actuals(sub, &hi.connections, defs) {
                    let mut spans = Vec::new();
                    lvalue_write_spans(&actual, elab, &mut spans);
                    for (n, sp) in spans {
                        if is_var(&n) {
                            writers
                                .entry(n)
                                .or_default()
                                .push((next, WriterKind::Port, sp));
                        }
                    }
                    next += 1;
                }
            }
        };
        for item in module.items() {
            if let ModuleItem::ModuleInstantiation(mi) = item {
                add_ports(mi);
            }
        }
        if module.items().iter().any(is_generate_item) {
            let mut params = elab.parameters.clone();
            generated_instantiations(module.items(), elab, &mut params, &mut add_ports);
        }
    }
    for item in module.items() {
        let ModuleItem::DataDeclaration(declaration) = item else {
            continue;
        };
        for decl in &declaration.declarators {
            if decl.init.is_some()
                && is_var(&decl.name.name)
                && let Some(entries) = writers.get_mut(&decl.name.name)
            {
                entries.push((next, WriterKind::Initialization, None));
                next += 1;
            }
        }
    }
    if let PortList::Ansi(ports) = module.ports() {
        for p in ports {
            if p.default.is_some()
                && is_var(&p.name.name)
                && let Some(entries) = writers.get_mut(&p.name.name)
            {
                entries.push((next, WriterKind::Initialization, None));
                next += 1;
            }
        }
    }
    for ab in &elab.always_blocks {
        add_procedural_writer(elab, &mut writers, &ab.stmt, always_writer_kind(ab.kind), &mut next);
    }
    for ib in elab.initial_blocks.iter().chain(&elab.program_initial_blocks).chain(&elab.final_blocks) {
        // A synthesized unpacked declaration initializer has the same
        // single-writer exemption as a scalar declaration initializer.
        let kind = if synthetic_decl_init_name(&ib.stmt).is_some() {
            WriterKind::Initialization
        } else {
            WriterKind::Other
        };
        add_procedural_writer(elab, &mut writers, &ib.stmt, kind, &mut next);
    }
    check_driver_writers(elab, &writers)
}

type DriverWriters = HashMap<String, Vec<(usize, WriterKind, Option<(i64, i64)>)>>;

fn always_writer_kind(kind: AlwaysKind) -> WriterKind {
    match kind {
        AlwaysKind::AlwaysComb | AlwaysKind::AlwaysLatch => WriterKind::Comb,
        AlwaysKind::AlwaysFf => WriterKind::Ff,
        AlwaysKind::Always => WriterKind::Other,
    }
}

// A container (unpacked array / struct) is registered in BOTH `signals`
// and `nets` by the flattening machinery, so `!nets.contains(n)` alone
// would classify a VARIABLE array/struct as a net and skip the §6.5
// one-driver rule that a `logic arr[0:1]` element is still subject to.
// A real net has a declared type that resolves to `Implicit` (the
// ``wire`` style); a variable (`logic`/`reg`/`bit`/...) array resolves to
// an `IntegerVector`/variable type and must enforce the rule.
fn declared_driver_net(elab: &ElaboratedModule, n: &str) -> bool {
    // Reachable only when `nets.contains(n)` (a plain variable that never
    // entered `nets` is handled by the `!nets` path). Classify whether a
    // net-tracked container is a genuine NET or a §6.5 variable that the
    // continuous-assignment machinery staged as an implicit "net"
    // container (`create_implicit_nets`):
    //  - a net with no recorded declared type is an implicit net -> net;
    //  - ``wire``/„tri“ style built-in type -> net;
    //  - a user-defined nettype declared type (`enet n;`, `lwr a[2];`)
    //    -> net, whether genuine or staged;
    //  - any other declared (variable) type is a net only if it was
    //    genuinely declared as one (`wire logic wl;`) and NOT staged as
    //    an implicit container (`logic arr[0:1]` IS staged -> variable).
    match elab.var_decl_types.get(n) {
        None => true,
        Some(DataType::Implicit { .. }) => true,
        Some(DataType::TypeReference { name, .. }) => {
            elab.nettype_resolvers.contains_key(&name.qualified())
        }
        Some(_) => !elab.implicit_nets.contains(n),
    }
}


fn add_procedural_writer(
    elab: &ElaboratedModule,
    writers: &mut DriverWriters,
    stmt: &Statement,
    kind: WriterKind,
    next: &mut usize,
) {
    let mut spans = Vec::new();
    collect_stmt_write_spans(stmt, elab, &mut spans);
    if !spans.is_empty() {
        let mut locally_declared = HashSet::default();
        collect_stmt_declared_names(stmt, &mut locally_declared);
        let mut seen = HashSet::default();
        for (name, span) in spans {
            // A dotted or indexed generate name may itself be a signal. If
            // it denotes a member or an element, test its declared base.
            let mut base = name.as_str();
            let is_variable = loop {
                if elab.arrays.contains_key(base) {
                    break true;
                }
                if elab.signals.contains_key(base) {
                    break !elab.nets.contains(base) || !declared_driver_net(elab, base);
                }
                let Some(end) = base.rfind(['[', '.']) else { break false; };
                base = &base[..end];
            };
            if is_variable && !locally_declared.contains(&name) && seen.insert((name.clone(), span)) {
                writers.entry(name).or_default().push((*next, kind, span));
            }
        }
    }
    *next += 1;
}

/// §9.2.2: instantiated processes have been rewritten by this point.
pub(crate) fn validate_inlined_procedural_drivers(elab: &ElaboratedModule) -> Result<(), String> {
    let exclusive = |kind| matches!(kind, AlwaysKind::AlwaysComb | AlwaysKind::AlwaysLatch | AlwaysKind::AlwaysFf);
    let mut scopes: HashSet<&str> = elab.pending_always.iter()
        .filter(|p| exclusive(p.kind))
        .map(|p| p.ctx.prefix.trim_end_matches('.'))
        .collect();
    scopes.extend(elab.always_blocks.iter()
        .filter(|p| !p.scope.is_empty() && exclusive(p.kind))
        .map(|p| p.scope.as_str()));
    if scopes.is_empty() {
        return Ok(());
    }

    let mut writers = DriverWriters::default();
    let mut next = 0;
    for p in &elab.pending_always {
        if scopes.contains(p.ctx.prefix.trim_end_matches('.')) {
            add_procedural_writer(elab, &mut writers, &p.materialize_ref().stmt, always_writer_kind(p.kind), &mut next);
        }
    }
    for p in &elab.pending_initial {
        if scopes.contains(p.ctx.prefix.trim_end_matches('.')) {
            add_procedural_writer(elab, &mut writers, &p.materialize_ref().stmt, WriterKind::Other, &mut next);
        }
    }
    for p in &elab.always_blocks {
        if scopes.contains(p.scope.as_str()) {
            add_procedural_writer(elab, &mut writers, &p.stmt, always_writer_kind(p.kind), &mut next);
        }
    }
    for p in elab.initial_blocks.iter().chain(&elab.program_initial_blocks).chain(&elab.final_blocks) {
        if scopes.contains(p.scope.as_str()) && synthetic_decl_init_name(&p.stmt).is_none() {
            add_procedural_writer(elab, &mut writers, &p.stmt, WriterKind::Other, &mut next);
        }
    }
    check_driver_writers(elab, &writers)
}

fn check_driver_writers(elab: &ElaboratedModule, writers: &DriverWriters) -> Result<(), String> {
    let overlap = |a: Option<(i64, i64)>, b: Option<(i64, i64)>| match (a, b) {
        (Some((al, ah)), Some((bl, bh))) => al <= bh && bl <= ah,
        _ => true,
    };
    let show = |n: &str, sp: Option<(i64, i64)>| match sp {
        None => n.to_string(),
        Some((l, h)) if l == h => format!("{n}[{l}]"),
        Some((l, h)) => format!("{n}[{h}:{l}]"),
    };
    // Report in a stable order (the variable that sorts first).
    let mut names: Vec<&String> = writers.keys().collect();
    names.sort();
    for n in names {
        let ws = &writers[n];
        for (i, &(pa, ka, sa)) in ws.iter().enumerate() {
            for &(pb, kb, sb) in &ws[i + 1..] {
                if pa == pb || !overlap(sa, sb) {
                    continue;
                }
                let sp = if sa.is_some() { sa } else { sb };
                use WriterKind as W;
                let msg = match (ka, kb) {
                    // A port beside a procedural write is accepted.
                    (W::Port, W::Comb | W::Ff | W::Other)
                    | (W::Comb | W::Ff | W::Other, W::Port) => {
                        continue;
                    }
                    (W::Continuous | W::Port, W::Continuous | W::Port) => {
                        if sp.is_none() {
                            format!("Variable '{n}' has multiple continuous drivers")
                        } else {
                            format!(
                                "Variable '{}' has multiple continuous drivers (IEEE 1800-2017 §6.5)",
                                show(n, sp)
                            )
                        }
                    }
                    (W::Initialization, W::Port)
                    | (W::Port, W::Initialization)
                    | (W::Continuous, _)
                    | (_, W::Continuous) => {
                        if sp.is_none() {
                            format!("Variable '{n}' has both continuous and procedural drivers")
                        } else {
                            format!(
                                "Variable '{}' has both continuous and procedural drivers (IEEE 1800-2017 §6.5)",
                                show(n, sp)
                            )
                        }
                    }
                    (W::Initialization, _) | (_, W::Initialization) => continue,
                    (W::Comb, _) | (_, W::Comb) => format!(
                        "Variable '{}' is written by an always_comb or always_latch block and by another process (IEEE 1800-2017 §9.2.2.2)",
                        show(n, sp)
                    ),
                    (W::Ff, W::Other) | (W::Other, W::Ff) => format!(
                        "Variable '{}' is written by an always_ff block and by another process (IEEE 1800-2017 §9.2.2.4)",
                        show(n, sp)
                    ),
                    _ => continue,
                };
                if relax_driver_conflicts() {
                    // One warning per conflicting variable and module, however
                    // many times the module is elaborated.
                    static SEEN: std::sync::Mutex<Option<HashSet<String>>> =
                        std::sync::Mutex::new(None);
                    let line = format!(
                        "[xezim][warning] {msg} in module '{}'; accepted because \
                         --relax-driver-conflicts is in effect",
                        elab.name
                    );
                    let mut seen = SEEN.lock().unwrap_or_else(|e| e.into_inner());
                    if seen
                        .get_or_insert_with(HashSet::default)
                        .insert(line.clone())
                    {
                        crate::log_eprintln(&line);
                    }
                    break;
                }
                return Err(format!(
                    "{msg}\n  or accept it with a warning: --relax-driver-conflicts \
                     (env XEZIM_RELAX_DRIVER_CONFLICTS=1)"
                ));
            }
        }
    }
    Ok(())
}

/// IEEE 1800-2017 §6.5: an ANSI port with a variable initializer
/// (`output logic x = 0`) is a procedural write and cannot coexist with a
/// continuous assignment (`assign x = a;`) in the same module. Child
/// modules are inlined into their parent rather than run through
/// `validate_driver_conflicts`, so check their ANSI port initializers here.
pub(super) fn validate_child_port_init_conflicts(sub: Definition) -> Result<(), String> {
    let PortList::Ansi(ports) = sub.ports() else {
        return Ok(());
    };
    let mut init_vars: HashSet<&str> = HashSet::default();
    for p in ports {
        if p.default.is_some()
            // An input default applies only when the port is unconnected (§23.2.2.4).
            && p.direction == Some(crate::ast::types::PortDirection::Output)
            && p.net_type.is_none()
            && (p.var_kw
                || p.data_type
                    .as_ref()
                    .is_some_and(|dt| !matches!(dt, DataType::Implicit { .. })))
        {
            init_vars.insert(p.name.name.as_str());
        }
    }
    if init_vars.is_empty() {
        return Ok(());
    }
    for item in sub.items() {
        let ModuleItem::ContinuousAssign(ca) = item else {
            continue;
        };
        for (lhs, _) in &ca.assignments {
            if let Some(n) = simple_lhs_name(lhs)
                && init_vars.contains(n.as_str())
            {
                let msg = format!(
                    "Variable '{n}' has both continuous and procedural drivers (IEEE 1800-2017 §6.5)"
                );
                if relax_driver_conflicts() {
                    crate::log_eprintln(&format!(
                        "[xezim][warning] {msg} in module '{}'; accepted because \
                         --relax-driver-conflicts is in effect",
                        sub.name()
                    ));
                } else {
                    return Err(format!(
                        "{msg}\n  or accept it with a warning: --relax-driver-conflicts \
                         (env XEZIM_RELAX_DRIVER_CONFLICTS=1)"
                    ));
                }
            }
        }
    }
    Ok(())
}

fn is_generate_item(item: &ModuleItem) -> bool {
    matches!(
        item,
        ModuleItem::GenerateRegion(_)
            | ModuleItem::GenerateIf(_)
            | ModuleItem::GenerateCase(_)
            | ModuleItem::GenerateFor(_)
    )
}

/// The module instantiations the generate constructs among `items` elaborate,
/// one per loop iteration and taken branch, each with its genvar substituted
/// and its block's declarations renamed as `elaborate_generate_for`,
/// `elaborate_generate_if` and `elaborate_generate_case` do, so `.o(x[g])`
/// names a different bit in each iteration and a block-local actual keeps its
/// scope. A construct whose condition does not fold to a constant here
/// contributes nothing: it can only miss a conflict, never invent one.
fn generated_instantiations(
    items: &[ModuleItem],
    elab: &ElaboratedModule,
    params: &mut HashMap<String, Value>,
    visit: &mut impl FnMut(&ModuleInstantiation),
) {
    'items: for item in items {
        match item {
            ModuleItem::GenerateRegion(gr) => generated_body(&gr.items, elab, params, visit),
            ModuleItem::GenerateIf(gi) => {
                for (bi, (cond, branch)) in gi.branches.iter().enumerate() {
                    let taken = match cond {
                        Some(c) => {
                            let folded = fold_const_fn_in_generate(c, elab, params);
                            let c = folded.as_ref().unwrap_or(c);
                            if !is_const_expr(c, &*params) {
                                break;
                            }
                            eval_const_expr(c, params) != 0
                        }
                        None => true,
                    };
                    if taken {
                        if gi.branch_direct.get(bi) == Some(&true) {
                            generated_body(branch, elab, params, visit);
                        } else {
                            let label = gi.branch_labels.get(bi).and_then(|l| l.as_ref());
                            let scope = gen_scope_name(label, &gi.implicit_name);
                            generated_body(
                                &rename_decls_in_iter(branch, &scope),
                                elab,
                                params,
                                visit,
                            );
                        }
                        break;
                    }
                }
            }
            ModuleItem::GenerateCase(gc) => {
                let folded = fold_const_fn_in_generate(&gc.selector, elab, params);
                let selector = folded.as_ref().unwrap_or(&gc.selector);
                if !is_const_expr(selector, &*params) {
                    continue;
                }
                let sel = eval_const_expr(selector, params);
                let mut hit = None;
                'arms: for arm in &gc.arms {
                    for value in &arm.values {
                        let folded = fold_const_fn_in_generate(value, elab, params);
                        let value = folded.as_ref().unwrap_or(value);
                        if !is_const_expr(value, &*params) {
                            continue 'items;
                        }
                        if eval_const_expr(value, params) == sel {
                            hit = Some(arm);
                            break 'arms;
                        }
                    }
                }
                let Some(arm) = hit.or_else(|| gc.arms.iter().find(|a| a.values.is_empty())) else {
                    continue;
                };
                if arm.direct {
                    generated_body(&arm.items, elab, params, visit);
                } else {
                    let scope = gen_scope_name(arm.label.as_ref(), &gc.implicit_name);
                    generated_body(
                        &rename_decls_in_iter(&arm.items, &scope),
                        elab,
                        params,
                        visit,
                    );
                }
            }
            ModuleItem::GenerateFor(gf) => {
                let var = gf.var.clone();
                let saved = params.get(&var).cloned();
                // Elaborating the loop reports an endless one.
                for i in generate_for_values(gf, params).unwrap_or_default() {
                    params.insert(var.clone(), genvar_value(i));
                    let subst = substitute_genvar_in_items(&gf.items, &var, i);
                    let scope = format!(
                        "{}[{}]",
                        gen_scope_name(gf.name.as_ref(), &gf.implicit_name),
                        i
                    );
                    generated_body(&rename_decls_in_iter(&subst, &scope), elab, params, visit);
                }
                match saved {
                    Some(v) => params.insert(var, v),
                    None => params.remove(&var),
                };
            }
            _ => {}
        }
    }
}

/// The body of a generate block: its instantiations, and those of the
/// generate constructs nested in it.
fn generated_body(
    items: &[ModuleItem],
    elab: &ElaboratedModule,
    params: &mut HashMap<String, Value>,
    visit: &mut impl FnMut(&ModuleInstantiation),
) {
    for item in items {
        if let ModuleItem::ModuleInstantiation(mi) = item {
            visit(mi);
        }
    }
    generated_instantiations(items, elab, params, visit);
}

/// The actual expressions an instance connects to the OUTPUT ports of `sub`:
/// named (`.o(v)`), implicit (`.o`), positional and `.*` connections.
fn output_port_actuals(
    sub: &Definition,
    conns: &[PortConnection],
    defs: &HashMap<String, Definition>,
) -> Vec<Expression> {
    // §25.5: an interface port is no output, whatever ANSI port before it
    // gave a direction (`output logic d, ifc x`): each of its modport's
    // members carries its own direction, checked on the interface itself.
    let is_interface_port = |dt: &Option<DataType>| match dt {
        Some(DataType::Interface { .. }) => true,
        Some(DataType::TypeReference { name, .. }) => {
            matches!(defs.get(&name.name.name), Some(Definition::Interface(_)))
        }
        _ => false,
    };
    let is_output = |name: &str| -> bool {
        match sub.ports() {
            PortList::Ansi(ports) => ports
                .iter()
                .find(|p| p.name.name == name)
                .is_some_and(|p| {
                    matches!(p.direction, Some(PortDirection::Output))
                        && !is_interface_port(&p.data_type)
                }),
            _ => sub.items().iter().any(|it| {
                matches!(it, ModuleItem::PortDeclaration(pd)
                    if matches!(pd.direction, PortDirection::Output)
                        && pd.declarators.iter().any(|d| d.name.name == name))
            }),
        }
    };
    let port_names: Vec<String> = match sub.ports() {
        PortList::Ansi(ports) => ports.iter().map(|p| p.name.name.clone()).collect(),
        PortList::NonAnsi(names) => names.iter().map(|n| n.name.clone()).collect(),
        PortList::Empty => Vec::new(),
    };
    let mut out = Vec::new();
    let mut named: HashSet<&str> = HashSet::default();
    for (i, c) in conns.iter().enumerate() {
        match c {
            PortConnection::Ordered(Some(e)) => {
                if port_names.get(i).is_some_and(|n| is_output(n)) {
                    out.push((**e).clone());
                }
            }
            PortConnection::Named {
                name,
                expr,
                implicit,
            } => {
                named.insert(name.name.as_str());
                if !is_output(&name.name) {
                    continue;
                }
                match expr {
                    Some(e) => out.push((**e).clone()),
                    None if *implicit => out.push(make_ident_expr(&name.name)),
                    None => {}
                }
            }
            PortConnection::NamedIdent {
                name,
                actual,
                bound,
            } => {
                named.insert(name.name.as_str());
                if is_output(&name.name) {
                    out.push(PortConnection::ident_expr(actual, *bound));
                }
            }
            _ => {}
        }
    }
    if conns.iter().any(|c| matches!(c, PortConnection::Wildcard)) {
        for n in &port_names {
            if !named.contains(n.as_str()) && is_output(n) {
                out.push(make_ident_expr(n));
            }
        }
    }
    out
}

/// Escape hatch for `validate_driver_conflicts`: report a conflicting
/// variable driver (§6.5, §9.2.2.2, §9.2.2.4) as a warning instead of an
/// error, so an existing design that, say, initializes an `always_ff`
/// variable from an `initial` block still runs. Set by
/// `--relax-driver-conflicts` or `XEZIM_RELAX_DRIVER_CONFLICTS=1`.
static RELAX_DRIVER_CONFLICTS: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

pub fn set_relax_driver_conflicts(on: bool) {
    RELAX_DRIVER_CONFLICTS.store(on, std::sync::atomic::Ordering::Relaxed);
}

pub fn relax_driver_conflicts() -> bool {
    if RELAX_DRIVER_CONFLICTS.load(std::sync::atomic::Ordering::Relaxed) {
        return true;
    }
    static ENV: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENV.get_or_init(|| {
        std::env::var("XEZIM_RELAX_DRIVER_CONFLICTS")
            .ok()
            .as_deref()
            == Some("1")
    })
}

/// §6.6.2: unresolved nets permit one driver per bit.
pub fn validate_uwire_drivers(elab: &ElaboratedModule) -> Result<(), String> {
    let is_uwire = |name: &str| elab.resolved_net_kinds.get(name) == Some(&ResolvedNetKind::Uwire);
    if !elab
        .resolved_net_kinds
        .values()
        .any(|kind| *kind == ResolvedNetKind::Uwire)
    {
        return Ok(());
    }
    fn writes(
        expr: &Expression,
        elab: &ElaboratedModule,
        spans: &mut Vec<(String, Option<(i64, i64)>)>,
    ) {
        match &expr.kind {
            ExprKind::Concatenation(items) => {
                for item in items {
                    writes(item, elab, spans);
                }
            }
            ExprKind::Paren(inner) => writes(inner, elab, spans),
            _ => {
                let begin = spans.len();
                lvalue_write_spans(expr, elab, spans);
                if spans.len() == begin {
                    if let Some(name) = ident_flat_name(expr) {
                        spans.push((name, None));
                    }
                }
            }
        }
    }
    let mut by_net: HashMap<String, Vec<Option<(i64, i64)>>> = HashMap::default();
    let mut spans = Vec::new();
    let mut add = |expr: &Expression| -> Result<(), String> {
        writes(expr, elab, &mut spans);
        for (name, span) in spans.drain(..) {
            if !is_uwire(name.as_str()) {
                continue;
            }
            let existing = by_net.entry(name.clone()).or_default();
            if existing.iter().any(|other| match (other, span) {
                (Some((l, r)), Some((a, b))) => *l <= b && a <= *r,
                _ => true,
            }) {
                return Err(format!(
                    "uwire net '{name}' has multiple drivers on the same bit (IEEE 1800 §6.6.2)"
                ));
            }
            existing.push(span);
        }
        Ok(())
    };
    for assignment in &elab.continuous_assigns {
        if let ContinuousAssignment::PlainLink { lhs, .. } = assignment {
            if !is_uwire(lhs.as_str()) {
                continue;
            }
        }
        add(&assignment.lhs_expr())?;
    }
    for assignment in &elab.pending_cont_assign {
        add(&assignment.materialize_lhs())?;
    }
    for udp in &elab.udp_instances {
        add(&udp.output)?;
    }
    for switch in &elab.tran_switches {
        for expr in [&switch.a, &switch.b] {
            writes(expr, elab, &mut spans);
            if let Some((name, _)) = spans.iter().find(|(name, _)| is_uwire(name.as_str())) {
                return Err(format!(
                    "uwire net '{name}' cannot connect to a bidirectional switch (IEEE 1800 §6.6.2)"
                ));
            }
            spans.clear();
        }
    }
    Ok(())
}

/// §10.3.3/§10.3.4 for continuous assigns in instantiated modules, which
/// reach the design as pending assigns and never pass the item-walk checks:
/// a drive strength on a variable target, and a multi-value delay on a
/// user-defined-nettype target, are illegal there too — whether the target
/// is declared before or after the assign in its module.
pub(crate) fn validate_pending_cont_assigns(elab: &ElaboratedModule) -> Result<(), String> {
    for p in &elab.pending_cont_assign {
        if p.lhs_is_net_initializer {
            continue;
        }
        let Some(extras) = &p.extras else {
            continue;
        };
        let multi_delay =
            extras.delay_fall_source.is_some() || extras.delay_off_source.is_some();
        if extras.strength.is_none() && !multi_delay {
            continue;
        }
        // `materialize_lhs` carries the instance prefix (`u.a`), so a
        // same-named parent variable/net is never the one judged.
        let lhs = p.materialize_lhs();
        for n in cont_assign_lhs_names(&lhs) {
            if multi_delay
                && is_net_name(elab, &n)
                && let Some(t) = elab.signals.get(&n).and_then(|s| s.type_name.as_deref())
                && elab.nettype_resolvers.contains_key(t)
            {
                return Err(format!(
                    "a continuous assignment to a user-defined nettype '{}' permits at most one delay value (IEEE 1800-2023 §10.3.3)",
                    t
                ));
            }
            if extras.strength.is_some()
                && elab.signals.contains_key(&n)
                && !is_net_name(elab, &n)
            {
                return Err(format!(
                    "drive strength is not allowed on a continuous assignment to the variable '{}' (IEEE 1800-2023 §10.3.4)",
                    n
                ));
            }
        }
    }
    Ok(())
}
