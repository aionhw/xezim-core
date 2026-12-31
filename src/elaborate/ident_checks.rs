use super::*;

/// §9.4.2.1 / §15.5 (#1717): an event-control expression that names a WHOLE
/// unpacked aggregate (array or non-packed struct). Returns the offending
/// name; `None` when the expression is singular (scalar/vector/packed), or is
/// indexed/selected down to a singular element (`arr[i]`, `mem[j].f`), or
/// names something other than a local signal.
fn singular_violation(e: &Expression, elab: &ElaboratedModule) -> Option<String> {
    use crate::ast::expr::ExprKind;
    let ExprKind::Ident(hier) = &e.kind else { return None; };
    if hier.path.len() != 1 {
        return None;
    }
    let seg = &hier.path[0];
    // Indexing/part-selecting an array (or a packed-struct member select) names
    // a singular element, not the aggregate itself.
    if !seg.selects.is_empty() {
        return None;
    }
    let name = &seg.name.name;
    // An UNPACKED array.
    if elab.unpacked_decl_dims.contains_key(name) {
        return Some(name.clone());
    }
    // An UNPACKED struct/union variable (distinct from a packed one, which is
    // singular). `sab.a` and other selected members are handled above (they
    // carry selects or resolve as scalar member signals). Follow typedef
    // references to the underlying struct.
    if elab.struct_members.contains_key(name)
        && let Some(ty) = elab.var_decl_types.get(name)
    {
        let mut cur = ty;
        loop {
            match cur {
                crate::ast::types::DataType::Struct(su) => {
                    if !su.packed {
                        return Some(name.clone());
                    }
                    break;
                }
                crate::ast::types::DataType::TypeReference { name: tn, .. } => {
                    let key = if tn.scopes.is_empty() {
                        tn.name.name.clone()
                    } else {
                        tn.scopes
                            .iter()
                            .map(|s| s.name.name.as_str())
                            .chain(std::iter::once(tn.name.name.as_str()))
                            .collect::<Vec<_>>()
                            .join("::")
                    };
                    match elab.typedef_types.get(&key) {
                        Some(next) => cur = next,
                        None => break,
                    }
                }
                _ => break,
            }
        }
    }
    None
}

/// Names bound by a §12.6 pattern's `.v` sub-patterns.
pub(super) fn collect_pattern_bindings(p: &crate::ast::stmt::Pattern, out: &mut Vec<String>) {
    use crate::ast::stmt::Pattern as P;
    match p {
        P::Binding(id) => out.push(id.name.clone()),
        P::Tagged { inner: Some(i), .. } => collect_pattern_bindings(i, out),
        P::Struct(ms) => {
            for (_, sp) in ms {
                collect_pattern_bindings(sp, out);
            }
        }
        _ => {}
    }
}

/// §12.6.2 / §12.6.3: all `.v` pattern bindings introduced by a
/// `cond_predicate` (`clause &&& clause ...`), walking through parentheses.
pub(super) fn collect_cond_predicate_bindings(expr: &Expression, out: &mut Vec<String>) {
    match &expr.kind {
        ExprKind::Matches { pattern, .. } => collect_pattern_bindings(pattern, out),
        ExprKind::Paren(inner) => collect_cond_predicate_bindings(inner, out),
        ExprKind::Binary {
            op: BinaryOp::CondAnd,
            left,
            right,
        } => {
            collect_cond_predicate_bindings(left, out);
            collect_cond_predicate_bindings(right, out);
        }
        _ => {}
    }
}

/// §27.6: every `begin : label` name introduced by a generate construct, at
/// any nesting depth. These are SCOPES in the hierarchical namespace
/// (`gblk.u.ID`, `g[0].u.ID`), not values, and validation runs before generate
/// inlining creates the flattened keys — so they are registered up front as
/// placeholder names, exactly as instance names already are.
/// §27.6: register every labelled generate block as a placeholder name so the
/// undeclared-identifier validator accepts it as a SCOPE root. `gblk.u.ID` and
/// `g[0].u.ID` are legal hierarchical references, but validation runs before
/// generate inlining creates the flattened keys, so the bare root (`gblk`, `g`)
/// was rejected and the whole enclosing block failed to elaborate — even though
/// the generate itself was correct, and a non-generate `u1.ID` worked because
/// instance names are registered the same way.
pub(super) fn register_generate_labels(items: &[ModuleItem], elab: &mut ElaboratedModule) {
    let mut labels = Vec::new();
    collect_generate_labels(items, &mut labels);
    for l in labels {
        if !elab.signals.contains_key(&l) {
            signals_insert_traced(
                &mut elab.signals,
                line!(),
                l.clone(),
                Signal {
                    is_const: false,
                    name: l.into(),
                    width: 1,
                    is_signed: false,
                    is_real: false,
                    direction: None,
                    value: Value::new(1).into(),
                    type_name: Some("$genblock".into()),
                },
            );
        }
    }
}

fn collect_generate_labels(items: &[ModuleItem], out: &mut Vec<String>) {
    for item in items {
        match item {
            ModuleItem::GenerateRegion(gr) => collect_generate_labels(&gr.items, out),
            ModuleItem::GenerateFor(gf) => {
                if let Some(n) = &gf.name {
                    out.push(n.clone());
                }
                collect_generate_labels(&gf.items, out);
            }
            ModuleItem::GenerateIf(gi) => {
                for l in gi.branch_labels.iter().flatten() {
                    out.push(l.clone());
                }
                for (_, items) in &gi.branches {
                    collect_generate_labels(items, out);
                }
            }
            ModuleItem::GenerateCase(gc) => {
                for arm in &gc.arms {
                    if let Some(l) = &arm.label {
                        out.push(l.clone());
                    }
                    collect_generate_labels(&arm.items, out);
                }
            }
            _ => {}
        }
    }
}

pub(super) fn validate_stmt_idents(
    stmt: &Statement,
    elab: &ElaboratedModule,
    locals: &mut HashSet<String>,
    consts: &mut HashSet<String>,
) -> Result<(), String> {
    match &stmt.kind {
        StatementKind::BlockingAssign { lvalue, rvalue }
        | StatementKind::NonblockingAssign { lvalue, rvalue, .. } => {
            if let ExprKind::Ident(bx_ident) = &lvalue.kind { let hier = &**bx_ident;
                let name = if hier.path.len() == 1 {
                    Some(hier.path[0].name.name.clone())
                } else {
                    // Hierarchical name: join segments
                    Some(
                        hier.path
                            .iter()
                            .map(|s| s.name.name.as_str())
                            .collect::<Vec<_>>()
                            .join("."),
                    )
                };
                if let Some(n) = name {
                    // §6.20.2/§6.20.3: a block-scope `parameter` /
                    // `localparam` (a `ParamDecl`) is a constant — writing to
                    // it is illegal (LRM §6.20.1). Module-level constants
                    // (`elab.signals[].is_const`) are checked below.
                    if consts.contains(&n) {
                        return Err(format!("Illegal write to constant identifier '{}'", n));
                    }
                    if let Some(sig) = elab.signals.get(&n) {
                        if sig.is_const && !elab.const_decl_inits.contains(&n) {
                            return Err(format!("Illegal write to constant identifier '{}'", n));
                        }
                        if sig.direction == Some(PortDirection::Input) {
                            return Err(format!("Illegal write to input identifier '{}'", n));
                        }
                    }
                }
            }
            if let ExprKind::MemberAccess(bx_member_access) = &lvalue.kind {let (expr, member) = (&bx_member_access.expr, &bx_member_access.member);
                if let ExprKind::Ident(bx_ident1) = &expr.kind { let hier = &**bx_ident1;
                    if hier.path.len() == 1 {
                        let base = &hier.path[0].name.name;
                        if let Some(view) = elab.modport_views.get(base) {
                            if view.get(&member.name) == Some(&PortDirection::Input) {
                                return Err(format!(
                                    "Illegal write to input identifier '{}.{}'",
                                    base, member.name
                                ));
                            }
                        }
                        if let Some(dirs) = elab.clocking_signal_dirs.get(base) {
                            if dirs.get(&member.name) == Some(&PortDirection::Input) {
                                return Err(format!(
                                    "Illegal write to input identifier '{}.{}'",
                                    base, member.name
                                ));
                            }
                        }
                    }
                }
            }
            validate_expr_idents(lvalue, elab, locals)?;
            validate_expr_idents(rvalue, elab, locals)?;
        }
        StatementKind::If {
            condition,
            then_stmt,
            else_stmt,
            ..
        } => {
            validate_expr_idents(condition, elab, locals)?;
            // §12.6.2: `if (cond_predicate)` declares all `.v` bindings from
            // `matches` clauses (including `&&&`-chained predicates) for the
            // then-branch (not the else-branch).
            let mut bound: Vec<String> = Vec::new();
            collect_cond_predicate_bindings(condition, &mut bound);
            let fresh: Vec<String> = bound
                .iter()
                .filter(|b| locals.insert((*b).clone()))
                .cloned()
                .collect();
            let r = validate_stmt_idents(then_stmt, elab, locals, consts);
            for b in fresh {
                locals.remove(&b);
            }
            r?;
            if let Some(eb) = else_stmt {
                validate_stmt_idents(eb, elab, locals, consts)?;
            }
        }
        StatementKind::Case { expr, items, .. } => {
            validate_expr_idents(expr, elab, locals)?;
            for item in items {
                for p in &item.patterns {
                    validate_expr_idents(p, elab, locals)?;
                }
                // §12.6.1: a pattern item's `.v` bindings are declared for the
                // scope of that item's statement (and its `&&&` guard). Add
                // them, validate, then remove so they don't leak to siblings.
                let mut bound: Vec<String> = Vec::new();
                if let Some(pat) = &item.pattern {
                    collect_pattern_bindings(pat, &mut bound);
                }
                let fresh: Vec<String> = bound
                    .iter()
                    .filter(|b| locals.insert((*b).clone()))
                    .cloned()
                    .collect();
                if let Some(g) = &item.guard {
                    validate_expr_idents(g, elab, locals)?;
                }
                let r = validate_stmt_idents(&item.stmt, elab, locals, consts);
                for b in fresh {
                    locals.remove(&b);
                }
                r?;
            }
        }
        StatementKind::For {
            init,
            condition,
            step,
            body,
        } => {
            let mut for_locals = Vec::new();
            for fi in init {
                match fi {
                    ForInit::VarDecl { name, init: e, .. } => {
                        // §12.7.1/§12.7.3: a loop variable shadows a
                        // same-named local only inside the loop; the local
                        // stays declared after it. Its own initializer is in
                        // its scope (`for (e_t e = e.first(); ...)`).
                        if locals.insert(name.name.clone()) {
                            for_locals.push(name.name.clone());
                        }
                        validate_expr_idents(e, elab, locals)?;
                    }
                    ForInit::Assign { lvalue, rvalue } => {
                        validate_expr_idents(lvalue, elab, locals)?;
                        validate_expr_idents(rvalue, elab, locals)?;
                    }
                }
            }
            if let Some(c) = condition {
                validate_expr_idents(c, elab, locals)?;
            }
            for s in step {
                validate_expr_idents(s, elab, locals)?;
            }
            validate_stmt_idents(body, elab, locals, consts)?;
            for n in for_locals {
                locals.remove(&n);
            }
        }
        StatementKind::Foreach { array, body, vars } => {
            validate_expr_idents(array, elab, locals)?;
            let mut foreach_locals = Vec::new();
            for id in vars.iter().flatten() {
                if locals.insert(id.name.clone()) {
                    foreach_locals.push(id.name.clone());
                }
            }
            validate_stmt_idents(body, elab, locals, consts)?;
            for n in foreach_locals {
                locals.remove(&n);
            }
        }
        StatementKind::While { condition, body } | StatementKind::DoWhile { body, condition } => {
            validate_expr_idents(condition, elab, locals)?;
            validate_stmt_idents(body, elab, locals, consts)?;
        }
        StatementKind::Repeat { count, body } => {
            validate_expr_idents(count, elab, locals)?;
            validate_stmt_idents(body, elab, locals, consts)?;
        }
        StatementKind::Forever { body } => validate_stmt_idents(body, elab, locals, consts)?,
        StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
            // §6.20.1: a block-scope `parameter`/`localparam` is scoped to the
            // block that declares it. Restore the parent's const set when the
            // block exits so a sibling block's same-named non-const variable is
            // not refused as a write target.
            let added: Vec<String> = stmts
                .iter()
                .filter_map(|s| match &s.kind {
                    StatementKind::ParamDecl { declarators, .. } => {
                        let names: Vec<String> =
                            declarators.iter().map(|d| d.name.name.clone()).collect();
                        let fresh: Vec<String> = names
                            .into_iter()
                            .filter(|n| consts.insert(n.clone()))
                            .collect();
                        Some(fresh)
                    }
                    _ => None,
                })
                .flatten()
                .collect();
            // A variable the block declares hides an enclosing block's
            // constant of the same name until the block exits.
            let shadowed: Vec<String> = stmts
                .iter()
                .filter_map(|s| match &s.kind {
                    StatementKind::VarDecl { declarators, .. } => Some(declarators),
                    _ => None,
                })
                .flatten()
                .map(|d| d.name.name.clone())
                .filter(|n| consts.remove(n))
                .collect();
            let r: Result<(), String> = (|| {
                for s in stmts {
                    validate_stmt_idents(s, elab, locals, consts)?;
                }
                Ok(())
            })();
            for n in added {
                consts.remove(&n);
            }
            consts.extend(shadowed);
            r?;
        }
        StatementKind::TimingControl { control, stmt } => {
            match control {
                TimingControl::Delay(e) => validate_expr_idents(e, elab, locals)?,
                TimingControl::Event(ev) => validate_event_idents(ev, elab, locals)?,
            }
            validate_stmt_idents(stmt, elab, locals, consts)?;
        }
        StatementKind::Expr(e) => validate_expr_idents(e, elab, locals)?,
        StatementKind::Wait { condition, stmt } => {
            validate_expr_idents(condition, elab, locals)?;
            validate_stmt_idents(stmt, elab, locals, consts)?;
        }
        StatementKind::Assertion(a) => {
            validate_expr_idents(&a.expr, elab, locals)?;
            for action in [a.action.as_deref(), a.else_action.as_deref()]
                .into_iter()
                .flatten()
            {
                if a.deferred.is_some() && sv_parser::strict_checks()
                    && let StatementKind::Expr(expr) = &action.kind
                {
                    let mut expr = expr;
                    while let ExprKind::Paren(inner) = &expr.kind {
                        expr = inner.as_ref();
                    }
                    // The parser lowers a call without parentheses to a Call
                    // too. Resolve the callee rather than the whole expression.
                    let callee = match &expr.kind {
                        ExprKind::Call(bx_call) => { let func = &bx_call.func; func.as_ref() },
                        _ => expr,
                    };
                    if let Some(name) = simple_lhs_name(callee)
                        && (locals.contains(&name)
                            || elab.signals.contains_key(&name)
                            || elab.parameters.contains_key(&name))
                        && !elab.tasks.contains_key(&name)
                        && !elab.functions.contains_key(&name)
                    {
                        return Err(format!(
                            "'{name}' is not a subroutine in a deferred assertion action (IEEE 1800-2017 §16.4)"
                        ));
                    }
                }
                validate_stmt_idents(action, elab, locals, consts)?;
            }
        }
        StatementKind::Return(Some(expr)) => {
            validate_expr_idents(expr, elab, locals)?;
        }
        StatementKind::VarDecl { declarators, .. }
        | StatementKind::ParamDecl { declarators, .. } => {
            let is_param = matches!(&stmt.kind, StatementKind::ParamDecl { .. });
            for d in declarators {
                // §6.19.6: a variable's initializer may name the variable
                // (`Colors c = c.first;`); a constant's may not.
                if !is_param {
                    locals.insert(d.name.name.clone());
                }
                if let Some(init) = &d.init {
                    validate_expr_idents(init, elab, locals)?;
                }
                locals.insert(d.name.name.clone());
                // §6.20.1: block-scope `parameter` / `localparam` is a
                // constant — record it so an assignment to it is rejected.
                if is_param {
                    consts.insert(d.name.name.clone());
                }
            }
        }
        // §6.18: a block-local typedef introduces a type name later statements
        // may use as a scope (`loc_t::static_method(...)`) or declare with.
        StatementKind::Typedef(td) => {
            locals.insert(td.name.name.clone());
        }
        _ => {}
    }
    Ok(())
}

fn is_legacy_verilog_file(elab: &ElaboratedModule, span: Span, owner: Option<&str>) -> bool {
    let loc = match owner {
        Some(o) => span_location_of(elab, span, o).or_else(|| span_location(elab, span)),
        None => span_location(elab, span),
    };
    let Some(loc) = loc else {
        return false;
    };
    // span_location formats "<file>:<line>" (or "<file>:<line>:<col>")
    let file_part = loc.split(':').next().unwrap_or("");
    file_part.ends_with(".v")
}

fn illegal_builtin_net_type(
    dt: &DataType,
    net_type: NetType,
    allow_v_wire_real: bool,
    elab: &ElaboratedModule,
    visited: &mut HashSet<String>,
    depth: usize,
) -> Option<String> {
    if depth >= 64 {
        return None;
    }
    match dt {
        DataType::Implicit { .. } => None,
        DataType::IntegerVector { kind, .. } => match kind {
            IntegerVectorType::Logic | IntegerVectorType::Reg => None,
            IntegerVectorType::Bit => Some("2-state 'bit'".to_string()),
        },
        DataType::IntegerAtom { kind, .. } => match kind {
            IntegerAtomType::Integer | IntegerAtomType::Time => None,
            _ => Some(format!("2-state '{}'", format!("{:?}", kind).to_lowercase())),
        },
        DataType::Real { kind, .. } => {
            if allow_v_wire_real
                && matches!(net_type, NetType::Wire)
                && matches!(kind, RealType::Real)
            {
                None
            } else {
                Some(format!(
                    "real type '{}'",
                    format!("{:?}", kind).to_lowercase()
                ))
            }
        }
        DataType::Simple { kind, .. } => Some(format!("{:?}", kind).to_lowercase()),
        DataType::Void(_) => Some("void".to_string()),
        DataType::Interface { .. } => Some("interface".to_string()),
        DataType::Enum(e) => match e.base_type.as_deref() {
            None => Some("2-state enum (default 'int' base)".to_string()),
            Some(bt) => illegal_builtin_net_type(bt, net_type, false, elab, visited, depth + 1),
        },
        DataType::Struct(su) => {
            // §6.7.1: a TAGGED packed union's `void A;` member is a legal
            // empty-tag variant, not a net of type void — skip it when
            // recursing into members (a plain struct/union `void` member
            // stays illegal below).
            let is_tagged_union = matches!(su.kind, StructUnionKind::Union) && su.tagged;
            for m in &su.members {
                for d in &m.declarators {
                    let eff = struct_member_dims(
                        &m.data_type,
                        &d.dimensions,
                        &elab.typedef_unpacked_dims,
                    );
                    if d.dimensions.iter().chain(eff.iter()).any(|dim| {
                        matches!(
                            dim,
                            UnpackedDimension::Unsized(_)
                                | UnpackedDimension::Queue { .. }
                                | UnpackedDimension::Associative { .. }
                        )
                    }) {
                        return Some(format!(
                            "struct member '{}' with dynamic/queue/associative array",
                            d.name.name
                        ));
                    }
                }
                if is_tagged_union && matches!(m.data_type, DataType::Void(_)) {
                    continue;
                }
                if let Some(bad) =
                    illegal_builtin_net_type(&m.data_type, net_type, false, elab, visited, depth + 1)
                {
                    return Some(bad);
                }
            }
            None
        }
        DataType::TypeReference { name, .. } => {
            let key = nettype_decl_key(name);
            let bad_dims = lookup_scoped_type(name, &elab.typedef_unpacked_dims)
                .or_else(|| elab.typedef_unpacked_dims.get(&key))
                .or_else(|| elab.typedef_unpacked_dims.get(&name.name.name))
                .is_some_and(|dims| {
                    dims.iter().any(|dim| {
                        matches!(
                            dim,
                            UnpackedDimension::Unsized(_)
                                | UnpackedDimension::Queue { .. }
                                | UnpackedDimension::Associative { .. }
                        )
                    })
                });
            if bad_dims {
                return Some(format!(
                    "dynamic/queue/associative array typedef '{}'",
                    key
                ));
            }
            let inner = lookup_scoped_type(name, &elab.typedef_types)
                .or_else(|| elab.typedef_types.get(&key))
                .or_else(|| elab.typedef_types.get(&name.name.name));
            if let Some(next) = inner
                && !matches!(next, DataType::Void(_))
            {
                let self_ref = matches!(
                    next,
                    DataType::TypeReference { name: nn, .. }
                        if nettype_decl_key(nn) == key || nn.name.name == key
                );
                if !self_ref && visited.insert(key.clone()) {
                    let res = illegal_builtin_net_type(
                        next,
                        net_type,
                        false,
                        elab,
                        visited,
                        depth + 1,
                    );
                    visited.remove(&key);
                    return res;
                }
                return None;
            }
            if elab.classes.contains_key(&key) || elab.classes.contains_key(&name.name.name) {
                return Some(format!("class type '{}'", name.name.name));
            }
            None
        }
    }
}

/// §6.7.1: a built-in net's data type shall be a 4-state integral type (or
/// packed/unpacked struct/array of 4-state integral types). `bit`, 2-state
/// integer atoms, real types, class handles, `string`, `chandle`, and `event`
/// are illegal on built-in nets.
pub(super) fn check_net_data_type(
    nd: &crate::ast::decl::NetDeclaration,
    elab: &ElaboratedModule,
) -> Result<(), String> {
    check_net_data_type_in(nd, elab, None)
}

pub(super) fn check_net_data_type_in(
    nd: &crate::ast::decl::NetDeclaration,
    elab: &ElaboratedModule,
    owner: Option<&str>,
) -> Result<(), String> {
    if matches!(nd.net_type, NetType::Wreal | NetType::Interconnect) {
        return Ok(());
    }
    let allow_v_wire_real = is_legacy_verilog_file(elab, nd.span, owner);
    let mut visited = HashSet::default();
    match illegal_builtin_net_type(
        &nd.data_type,
        nd.net_type,
        allow_v_wire_real,
        elab,
        &mut visited,
        0,
    ) {
        Some(what) => Err(span_error(
            elab,
            nd.span,
            &format!("illegal net data type: {} (IEEE 1800-2023 §6.7.1)", what),
        )),
        None => Ok(()),
    }
}

pub(super) fn check_net_port_data_type(
    net_type: NetType,
    dt: &DataType,
    span: Span,
    elab: &ElaboratedModule,
    owner: Option<&str>,
) -> Result<(), String> {
    if matches!(net_type, NetType::Wreal | NetType::Interconnect) {
        return Ok(());
    }
    let allow_v_wire_real = is_legacy_verilog_file(elab, span, owner);
    let mut visited = HashSet::default();
    match illegal_builtin_net_type(dt, net_type, allow_v_wire_real, elab, &mut visited, 0) {
        Some(what) => Err(span_error(
            elab,
            span,
            &format!("illegal net data type: {} (IEEE 1800-2023 §6.7.1)", what),
        )),
        None => Ok(()),
    }
}

/// IEEE 1800-2023 §7.3.1: every member of a hard (non-`soft`, non-`tagged`)
/// packed union shall be the same bit size.
pub(super) fn check_hard_packed_union_widths(
    dt: &DataType,
    elab: &ElaboratedModule,
    span: Span,
) -> Result<(), String> {
    check_hard_packed_union_widths_with_params(dt, &elab.parameters, elab, span)
}

pub(super) fn check_hard_packed_union_widths_with_params(
    dt: &DataType,
    params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
    span: Span,
) -> Result<(), String> {
    fn check_inner(
        dt: &DataType,
        params: &HashMap<String, Value>,
        elab: &ElaboratedModule,
        span: Span,
        depth: u32,
    ) -> Result<(), String> {
        if depth > 16 {
            return Ok(());
        }
        let DataType::Struct(su) = resolve_typedef_chain(dt, &elab.typedef_types) else {
            return Ok(());
        };
        if matches!(su.kind, StructUnionKind::Union) && su.packed && !su.soft && !su.tagged {
            let mut expected: Option<u32> = None;
            for m in &su.members {
                // Skip width comparison if a member references an unresolved typedef or void.
                if let DataType::TypeReference { name, .. } = &m.data_type
                    && lookup_scoped_type(name, &elab.typedefs).is_none()
                    && !elab.typedefs.contains_key(&name.name.name)
                    && lookup_scoped_type(name, &elab.typedef_types).is_none()
                    && !elab.typedef_types.contains_key(&name.name.name)
                {
                    continue;
                }
                let base_w = resolve_type_width(&m.data_type, Some(params), Some(&elab.typedefs));
                if base_w == 0 {
                    continue;
                }
                for d in &m.declarators {
                    let mw = base_w
                        .saturating_mul(unpacked_dims_elem_count(&d.dimensions, Some(params)));
                    if let Some(prev) = expected {
                        if prev != mw {
                            return Err(span_error(
                                elab,
                                span,
                                &format!(
                                    "all members of a hard packed union must have the same bit width \
                                     (found {prev} and {mw} bits on member '{}'; IEEE 1800-2023 §7.3.1)",
                                    d.name.name
                                ),
                            ));
                        }
                    } else {
                        expected = Some(mw);
                    }
                }
            }
        }
        for m in &su.members {
            check_inner(&m.data_type, params, elab, span, depth + 1)?;
        }
        Ok(())
    }
    check_inner(dt, params, elab, span, 0)
}

pub(super) fn validate_expr_idents(
    expr: &Expression,
    elab: &ElaboratedModule,
    locals: &HashSet<String>,
) -> Result<(), String> {
    validate_expr_idents_as(expr, elab, locals, HeadRole::Value)
}

/// Segment names of a hierarchical identifier, for the automatic-scope check.
fn hier_names(h: &crate::ast::expr::HierarchicalIdentifier) -> Vec<&str> {
    h.path.iter().map(|s| s.name.name.as_str()).collect()
}

/// Flatten a `MemberAccess` chain (base `.member`) into dotted segment names:
/// `top.t.loc` → `["top", "t", "loc"]`. The base may itself be a chain or
/// a dotted `Ident` path.
fn member_chain_names<'a>(expr: &'a Expression, member: &'a str) -> Vec<&'a str> {
    let mut out: Vec<&'a str> = Vec::new();
    let tail = member;
    let mut inner: Vec<&'a str> = Vec::new();
    let mut cur: &'a Expression = expr;
    loop {
        match &cur.kind {
            ExprKind::MemberAccess(bx_member_access1) => {let (expr, member) = (&bx_member_access1.expr, &bx_member_access1.member);
                inner.push(member.name.as_str());
                cur = expr;
            }
            ExprKind::Ident(bx_ident2) => { let h = &**bx_ident2;
                for s in &h.path {
                    out.push(s.name.name.as_str());
                }
                break;
            }
            _ => break,
        }
    }
    inner.reverse();
    out.extend(inner);
    out.push(tail);
    out
}

/// §23.8: a hierarchical reference may not descend into an AUTOMATIC
/// subroutine's frame to read or assign its data. Automatic locals have no
/// stable identity across calls, so `top.t.loc` (t an `automatic` task, loc
/// one of its locals) is illegal — the reference simulator rejects it with
/// "Hierarchical access to item loc in automatic task (t) not allowed".
/// Calling the subroutine (`top.t()`) or naming a static subroutine local
/// (`top.s.loc`, static subroutine `s`) is legal.
///
/// Only the case where the path descends PAST the subroutine name is flagged
/// (`path.len() >= 3`): `top.t`/`top.t()` ends at the subroutine name and is
/// the subroutine or its call.
fn check_automatic_hier_seg(
    path: &[&str],
    elab: &ElaboratedModule,
    span: Span,
) -> Result<(), String> {
    use crate::ast::types::Lifetime;
    if path.len() < 3 {
        return Ok(());
    }
    // The module whose members the second segment names: `$root.` adds one
    // leading scope segment (stripped below); otherwise the root is the first
    // segment, which must be the current design unit for this static check to
    // have its subroutine tables (sub-interface/sub-module subroutines reach
    // other modules' frames, which this per-module pass does not model).
    let body: &[&str] = match (path[0], path.get(1)) {
        ("$root", Some(_)) => &path[2..],
        (first, _) if first == elab.name => &path[1..],
        _ => return Ok(()),
    };
    if body.len() < 2 {
        return Ok(());
    }
    let sub = body[0];
    let item = body[1];
    // The second path segment names a subroutine of THIS module. Only reject
    // when it is explicitly AUTOMATIC (static subroutine locals are
    // referenceable hierarchically). Functions and tasks both apply.
    let (automatic, kind) = elab
        .tasks
        .get(sub)
        .filter(|t| t.lifetime == Some(Lifetime::Automatic))
        .map(|_| (true, "task"))
        .or_else(|| {
            elab
                .functions
                .get(sub)
                .filter(|f| f.lifetime == Some(Lifetime::Automatic))
                .map(|_| (true, "function"))
        })
        .unwrap_or((false, ""));
    if !automatic {
        return Ok(());
    }
    Err(span_error(
        elab,
        span,
        &format!(
            "Hierarchical access to item '{}' in automatic {} '{}' is illegal (§23.8): \
             an automatic variable has no stable identity across calls",
            item, kind, sub
        ),
    ))
}

/// `validate_expr_idents` for an expression whose head is written as `role`.
fn validate_expr_idents_as(
    expr: &Expression,
    elab: &ElaboratedModule,
    locals: &HashSet<String>,
    role: HeadRole,
) -> Result<(), String> {
    fn root_ident_name(expr: &Expression) -> Option<&str> {
        match &expr.kind {
            ExprKind::Ident(bx_ident3) if (&**bx_ident3).path.len() == 1 => { let hier = &**bx_ident3; Some(hier.path[0].name.name.as_str()) },
            ExprKind::MemberAccess(bx_member_access2) => { let expr = &bx_member_access2.expr; root_ident_name(expr) },
            _ => None,
        }
    }

    fn generated_subroutine_name(
        expr: &Expression,
        params: &HashMap<String, Value>,
    ) -> Option<String> {
        let ExprKind::MemberAccess(bx_member_access3) = &expr.kind else {
            return None;
        };let (base, member) = (&bx_member_access3.expr, &bx_member_access3.member);
        let ExprKind::Index { expr: scope, index } = &base.kind else {
            return None;
        };
        let ExprKind::Ident(h) = &scope.kind else {
            return None;
        };
        if h.path.len() != 1 || !h.path[0].selects.is_empty() {
            return None;
        }
        let idx = const_eval_i64_with_params(index, Some(params))?;
        Some(format!("{}[{}].{}", h.path[0].name.name, idx, member.name))
    }

    let outer_span = expr.span;
    match &expr.kind {
        ExprKind::Ident(bx_ident4)
            // Only check plain identifiers for now (hierarchical might be valid across modules)
            if (&**bx_ident4).path.len() == 1 => { let hier = &**bx_ident4;
                let name = &hier.path[0].name.name;
                // `std` is the built-in package (§18.12 std::randomize,
                // std::mailbox, std::semaphore, …) — always a legal root.
                // `process` is the built-in class of §9.7 — `process::self()`
                // plus its §18.14 random-stability methods (srandom,
                // get_randstate, set_randstate). It is never user-declared, so
                // its use as a scope root must not be flagged undeclared.
                if name == "new" || name.starts_with('$') || name == "super" || name == "this"
                    || name == "std" || name == "process" || name == "weak_reference"
                {
                    return Ok(());
                }
                // A built-in type keyword captured as an Ident — only the
                // parser's `$bits(<type>)` / `$size(<type>)` type-argument path
                // produces these, so it's a type reference, not a signal.
                if is_builtin_type_keyword(name) || name == "void" {
                    return Ok(());
                }
                // §26.3: `pkg::name` is the storage spelling `pkg_scope`
                // gives a variable several packages declare; it is
                // registered with the package, after this check runs.
                if name
                    .split_once("::")
                    .is_some_and(|(p, _)| elab.packages.contains(p))
                {
                    return Ok(());
                }
                match head_verdict(hier, role) {
                    HeadVerdict::Declared => return Ok(()),
                    HeadVerdict::Unbound => {}
                    // §23.8.1: the top has no upward scope to find a call in.
                    HeadVerdict::Undeclared | HeadVerdict::UpwardCall => {
                        return Err(span_error(
                            elab,
                            expr.span,
                            &format!("Undeclared identifier '{}'", name),
                        ));
                    }
                }
                if !elab.signals.contains_key(name) && !elab.parameters.contains_key(name) &&
                   !elab.functions.contains_key(name) && !elab.tasks.contains_key(name) &&
                   !elab.dpi_imports.contains_key(name) &&
                   !elab.arrays.contains_key(name) && !elab.associative_arrays.contains_key(name) &&
                   !elab.arrays_2d.contains_key(name) && !elab.arrays_nd.contains_key(name) &&
                   !elab.classes.contains_key(name) && !elab.typedefs.contains_key(name) &&
                   !elab.clocking_blocks.contains_key(name) && !elab.lets.contains_key(name) &&
                   !elab.has_named_sva(name) &&
                   // §19.7.1 `cg::type_option.f` scopes on the covergroup name.
                   !elab.covergroups.contains_key(name) &&
                   // §23.11: an instance a compilation-unit bind adds to
                   // this top. Another top cannot name it (§23.8).
                   !(role == HeadRole::Path && is_unit_bind_instance_of(&elab.name, name)) &&
                   !locals.contains(name) {
                   return Err(span_error(
                       elab,
                       expr.span,
                       &format!("Undeclared identifier '{}'", name),
                   ));
                }            }
        ExprKind::Ident(bx_ident5) => { let hier = &**bx_ident5;
            if let HeadVerdict::Undeclared = head_verdict(hier, role) {
                return Err(span_error(
                    elab,
                    expr.span,
                    &format!("Undeclared identifier '{}'", hier.path[0].name.name),
                ));
            }
            // §23.8: a hierarchical reference may not reach DATA inside an
            // automatic subroutine's frame (that data has no stable identity
            // across calls). `top.t.loc` where `t` is `task automatic t` is
            // illegal (the reference simulator rejects it); calling it
            // (`top.t()`, path ends at the subroutine name) is fine.
            check_automatic_hier_seg(&hier_names(hier), elab, expr.span)?;
        }
        ExprKind::Unary { operand, .. } => validate_expr_idents(operand, elab, locals)?,
        ExprKind::Binary {
            op: BinaryOp::CondAnd,
            left,
            right,
        } => {
            // §12.6.2 / §12.6.3: bindings introduced by earlier `&&&` clauses
            // are in scope for the remaining clauses.
            validate_expr_idents(left, elab, locals)?;
            let mut bound = Vec::new();
            collect_cond_predicate_bindings(left, &mut bound);
            if bound.is_empty() {
                validate_expr_idents(right, elab, locals)?;
            } else {
                let mut extended = locals.clone();
                extended.extend(bound);
                validate_expr_idents(right, elab, &extended)?;
            }
        }
        ExprKind::Binary { left, right, .. } => { validate_expr_idents(left, elab, locals)?; validate_expr_idents(right, elab, locals)?; }
        ExprKind::Conditional { condition, then_expr, else_expr } => {
            // §12.6.3: pattern bindings from `condition` are in scope for
            // `then_expr` (not `else_expr`).
            validate_expr_idents(condition, elab, locals)?;
            let mut bound = Vec::new();
            collect_cond_predicate_bindings(condition, &mut bound);
            if bound.is_empty() {
                validate_expr_idents(then_expr, elab, locals)?;
            } else {
                let mut extended = locals.clone();
                extended.extend(bound);
                validate_expr_idents(then_expr, elab, &extended)?;
            }
            validate_expr_idents(else_expr, elab, locals)?;
        }
        ExprKind::Concatenation(parts) => { for p in parts { validate_expr_idents(p, elab, locals)?; } }
        ExprKind::Replication(bx_replication) => {let (count, exprs) = (&bx_replication.count, &bx_replication.exprs);
            validate_expr_idents(count, elab, locals)?;
            for e in exprs { validate_expr_idents(e, elab, locals)?; }
        }
        ExprKind::Index { expr, index } => {
            if let ExprKind::Ident(bx_ident6) = &expr.kind { let hier = &**bx_ident6;
                if hier.path.len() == 1 {
                    let nm = &hier.path[0].name.name;
                    // §6.12.2 forbids a bit-select OF a real, but `r[i]` on an
                    // ARRAY of reals is an ELEMENT select, not a bit-select.
                    // The check keyed only on "the signal is real", so
                    // `real r_aa[int]; r_aa[7]` was rejected outright and any
                    // module holding a real associative/unpacked array failed
                    // to elaborate.
                    let is_indexable_collection = elab.arrays.contains_key(nm)
                        || elab.associative_arrays.contains_key(nm)
                        || elab.arrays_2d.contains_key(nm)
                        || elab.arrays_nd.contains_key(nm)
                        || elab.dynamic_arrays.contains(nm);
                    if !is_indexable_collection {
                        if let Some(sig) = elab.signals.get(nm) {
                            if sig.is_real {
                                return Err(span_error(
                                    elab,
                                    outer_span,
                                    &format!("Bit-select of real variable '{}' is not allowed", sig.name),
                                ));
                            }
                        }
                    }
                }
            }
            if let ExprKind::Ident(bx_ident7) = &index.kind { let hier = &**bx_ident7;
                if hier.path.len() == 1 {
                    if let Some(sig) = elab.signals.get(&hier.path[0].name.name) {
                        if sig.is_real {
                            return Err(span_error(
                                elab,
                                outer_span,
                                &format!("Real variable '{}' cannot be used as bit-select index", sig.name),
                            ));
                        }
                    }
                }
            }
            let base = match role {
                HeadRole::Path => HeadRole::Path,
                _ => HeadRole::Value,
            };
            validate_expr_idents_as(expr, elab, locals, base)?;
            validate_expr_idents(index, elab, locals)?;
        }
        ExprKind::RangeSelect(bx_range_select) => {let (expr, left, right) = (&bx_range_select.expr, &bx_range_select.left, &bx_range_select.right);
            if let ExprKind::Ident(bx_ident8) = &expr.kind { let hier = &**bx_ident8;
                if hier.path.len() == 1 {
                    if let Some(sig) = elab.signals.get(&hier.path[0].name.name) {
                        if sig.is_real {
                            return Err(span_error(
                                elab,
                                outer_span,
                                &format!("Part-select of real variable '{}' is not allowed", sig.name),
                            ));
                        }
                    }
                }
            }
            validate_expr_idents(expr, elab, locals)?;
            validate_expr_idents(left, elab, locals)?;
            validate_expr_idents(right, elab, locals)?;
        }
        ExprKind::Paren(inner) => validate_expr_idents(inner, elab, locals)?,
        ExprKind::Matches { expr, .. } => validate_expr_idents(expr, elab, locals)?,
        ExprKind::Call(bx_call1) => {let (func, args) = (&bx_call1.func, &bx_call1.args);
            let generated = generated_subroutine_name(func, &elab.parameters)
                .is_some_and(|name| {
                    elab.functions.contains_key(&name) || elab.tasks.contains_key(&name)
                });
            if !generated {
                validate_expr_idents(func, elab, locals)?;
            }
            // §18.11: the arguments of `obj.randomize(a, b)` name MEMBERS of
            // the object's class, not identifiers of the enclosing scope, so
            // validating them here rejected perfectly legal code outright
            // ("Undeclared identifier 'a'") and aborted the whole run. The
            // members are resolved against the object at call time instead.
            let randomize_members = matches!(&func.kind,
                ExprKind::MemberAccess(ma) if ma.member.name == "randomize");
            if !randomize_members {
                for a in args { validate_expr_idents(a, elab, locals)?; }
            }
        }
        ExprKind::SystemCall(bx_system_call) => {let (name, args) = (&bx_system_call.name, &bx_system_call.args);
            // Args can be scope/module/instance references (not value lookups)
            // for dump/coverage/scope-info system tasks.
            let skip = system_task_takes_scope_args(name);
            if !skip {
                for a in args { validate_expr_idents(a, elab, locals)?; }
            }
        }
        ExprKind::MemberAccess(bx_member_access4) => {let (expr, member) = (&bx_member_access4.expr, &bx_member_access4.member);
            // Skip validation for package scopes (`pkg::name`) and for
            // hierarchical references rooted at the current top module name
            // (e.g. `tb.x_soc...` inside the testbench) ... but still enforce
            // §23.8: a root-module path may not descend into an automatic
            // subroutine's data frame (`top.t.loc`).
            if let Some(root) = root_ident_name(expr) {
                if root == elab.name || elab.packages.contains(root) {
                    if root == elab.name {
                        check_automatic_hier_seg(&member_chain_names(expr, member.name.as_str()), elab, expr.span)?;
                    }
                    // scope / hierarchy reference, not a value lookup
                } else {
                    validate_expr_idents_as(expr, elab, locals, HeadRole::Path)?;
                }
            } else {
                validate_expr_idents_as(expr, elab, locals, HeadRole::Path)?;
            }
        }
        ExprKind::WithClause { expr, filter } => {
            // The Call's args inside an array-method `with` clause are
            // iterator-name bindings (e.g. `find(item, idx)` introduces
            // `item` and `idx`), not value references. Validate the
            // method receiver but skip the iterator-name args, and add
            // those names to the filter's scope.
            let mut with_locals = locals.clone();
            with_locals.insert("item".to_string());
            match &expr.kind {
                ExprKind::Call(bx_call2) => {let (func, args) = (&bx_call2.func, &bx_call2.args);
                    validate_expr_idents(func, elab, locals)?;
                    for a in args {
                        if let ExprKind::Ident(bx_ident9) = &a.kind { let h = &**bx_ident9;
                            if h.path.len() == 1 && h.path[0].selects.is_empty() {
                                with_locals.insert(h.path[0].name.name.clone());
                                continue;
                            }
                        }
                        validate_expr_idents(a, elab, locals)?;
                    }
                }
                _ => validate_expr_idents(expr, elab, locals)?,
            }
            validate_expr_idents(filter, elab, &with_locals)?;
        }
        _ => {}
    }
    Ok(())
}

fn validate_event_idents(
    ev: &EventControl,
    elab: &ElaboratedModule,
    locals: &HashSet<String>,
) -> Result<(), String> {
    match ev {
        EventControl::EventExpr(exprs) => {
            for ee in exprs {
                if ee.edge.is_some() {
                    if let ExprKind::Ident(bx_ident10) = &ee.expr.kind { let hier = &**bx_ident10;
                        if hier.path.len() == 1 {
                            if let Some(sig) = elab.signals.get(&hier.path[0].name.name) {
                                if sig.is_real {
                                    return Err(format!("Edge event on real variable '{}' is not allowed", sig.name));
                                }
                            }
                        }
                    }
                }
                // §9.4.2.1 / §15.5 (#1717): an event-control EXPRESSION must
                // name a singular (scalar, vector, or packed) value — not an
                // unpacked aggregate. `@(arr)` where `arr` is an unpacked
                // array is an error (reference: "Event expressions must
                // result in a singular type"); `@(arr[i])` (an element) is
                // fine because the element is singular.
                if let Some(unpacked) = singular_violation(&ee.expr, elab) {
                    return Err(span_error(
                        elab,
                        ee.expr.span,
                        &format!(
                            "Event expression must result in a singular type, but '{}' is an \
                             unpacked array or struct",
                            unpacked
                        ),
                    ));
                }
                validate_expr_idents(&ee.expr, elab, locals)?;
            }
        }
        // §14.11: `##N` desugars to the reserved `__xz_default_clocking`
        // marker. It is only legal when a `default clocking` block exists —
        // a clocking block declared WITHOUT `default` does not qualify.
        EventControl::Identifier(id)
            if is_default_clocking_marker(&id.name)
                && !elab.clocking_blocks.values().any(|cd| cd.is_default) =>
        {
            let loc = span_location(elab, id.span)
                .map(|l| format!(" at {}", l))
                .unwrap_or_default();
            return Err(format!(
                "A default clocking block must be specified to use the ##n \
                 timing statement{}",
                loc
            ));
        }
        EventControl::Identifier(id)
            // §14.3/§14.11: `@(cb)` may name a clocking block, and the parser
            // desugars procedural `##N` to a wait on the reserved
            // `__xz_default_clocking` marker — both resolve at simulation
            // time to the block's clock event, not to a declared signal.
            if !elab.signals.contains_key(&id.name) && !elab.parameters.contains_key(&id.name)
                && !elab.has_named_sva(&id.name) && !locals.contains(&id.name)
                && !elab.clocking_blocks.contains_key(&id.name)
                && !is_default_clocking_marker(&id.name)
            => {
                return Err(span_error(
                    elab,
                    id.span,
                    &format!("Undeclared identifier '{}'", id.name),
                ));
            }
        EventControl::HierIdentifier(e) => validate_expr_idents(e, elab, locals)?,
        // §9.4.2.1 (§15.5, #1717): a bare `@(unpacked_array_name)` — parsed as
        // an Identifier event, not an EventExpr — must be rejected as not
        // singular.
        EventControl::Identifier(id) if elab.unpacked_decl_dims.contains_key(&id.name) => {
            return Err(span_error(
                elab,
                id.span,
                &format!(
                    "Event expression must result in a singular type, but '{}' is an \
                     unpacked array or struct",
                    id.name
                ),
            ));
        }
        _ => {}
    }
    Ok(())
}

/// §14.11: the parser desugars a procedural cycle delay `##N` to a wait on
/// this reserved marker (`##0` on the `0` form). Elaboration stamps the
/// marker with the scope it was written in (`a.__xz_default_clocking`), so
/// each scope resolves against its own `default clocking` (§14.12).
pub(super) fn is_default_clocking_marker(name: &str) -> bool {
    name == "__xz_default_clocking"
        || name == "__xz_default_clocking0"
        || name.ends_with(".__xz_default_clocking")
        || name.ends_with(".__xz_default_clocking0")
}

fn marker_scope(name: &str) -> &str {
    match name.rsplit_once('.') {
        Some((scope, _)) => scope,
        None => "",
    }
}

fn marker_is_zero(name: &str) -> bool {
    name.ends_with("__xz_default_clocking0")
}

/// Scopes that declare a `default clocking` block: the clocking-block key
/// minus its leaf name (`a.cb` -> `a`, a bare `cb` -> the root scope).
fn default_clocking_scopes(elab: &ElaboratedModule) -> HashSet<String> {
    elab.clocking_blocks
        .iter()
        .filter(|(_, cd)| cd.is_default)
        .map(|(key, _)| marker_scope(key).to_string())
        .collect()
}

/// §14.11: a cycle delay is legal only when a default clocking has been
/// specified for the current module, interface, or program. Candidate
/// scopes run from the statement's scope up through enclosing generate
/// scopes, stopping at the innermost enclosing instance: a default in a
/// parent (or nested) scope does not qualify.
fn scope_resolves(
    default_scopes: &HashSet<String>,
    instance_paths: &[String],
    scope: &str,
) -> bool {
    let module_scope = instance_paths
        .iter()
        .filter(|p| scope == p.as_str() || scope.starts_with(&format!("{p}.")))
        .max_by_key(|p| p.len())
        .map(String::as_str)
        .unwrap_or("");
    let mut cur = scope;
    loop {
        if default_scopes.contains(cur) {
            return true;
        }
        if cur == module_scope || cur.is_empty() {
            return false;
        }
        cur = marker_scope(cur);
    }
}


/// First cycle-delay marker in `stmt`, with its span.
fn find_default_clocking_marker(stmt: &Statement) -> Option<Span> {
    let mut found = None;
    walk_default_clocking_markers(stmt, &mut |id| {
        if found.is_none() {
            found = Some(id.span);
        }
    });
    found
}

fn walk_default_clocking_markers(stmt: &Statement, f: &mut dyn FnMut(&Identifier)) {
    match &stmt.kind {
        StatementKind::TimingControl { control, stmt } => {
            if let TimingControl::Event(EventControl::Identifier(id)) = control
                && is_default_clocking_marker(&id.name)
            {
                f(id);
            }
            walk_default_clocking_markers(stmt, f);
        }
        StatementKind::If {
            then_stmt,
            else_stmt,
            ..
        } => {
            walk_default_clocking_markers(then_stmt, f);
            if let Some(e) = else_stmt {
                walk_default_clocking_markers(e, f);
            }
        }
        StatementKind::Case { items, .. } => {
            for it in items {
                walk_default_clocking_markers(&it.stmt, f);
            }
        }
        StatementKind::For { body, .. }
        | StatementKind::Foreach { body, .. }
        | StatementKind::While { body, .. }
        | StatementKind::DoWhile { body, .. }
        | StatementKind::Repeat { body, .. }
        | StatementKind::Forever { body }
        | StatementKind::ForeverTail { body }
        | StatementKind::RsAction { body }
        | StatementKind::Wait { stmt: body, .. } => walk_default_clocking_markers(body, f),
        StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
            for c in stmts.iter() {
                walk_default_clocking_markers(c, f);
            }
        }
        StatementKind::RandCase { items } => {
            for (_, c) in items {
                walk_default_clocking_markers(c, f);
            }
        }
        StatementKind::WaitOrder { pass, fail, .. } => {
            if let Some(c) = pass {
                walk_default_clocking_markers(c, f);
            }
            if let Some(c) = fail {
                walk_default_clocking_markers(c, f);
            }
        }
        StatementKind::Assertion(a) => {
            if let Some(c) = &a.action {
                walk_default_clocking_markers(c, f);
            }
            if let Some(c) = &a.else_action {
                walk_default_clocking_markers(c, f);
            }
        }
        _ => {}
    }
}

fn stamp_default_clocking_markers(stmt: &mut Statement, scope: &str) {
    match &mut stmt.kind {
        StatementKind::TimingControl { control, stmt } => {
            if let TimingControl::Event(EventControl::Identifier(id)) = control
                && is_default_clocking_marker(&id.name)
            {
                let leaf = if marker_is_zero(&id.name) {
                    "__xz_default_clocking0"
                } else {
                    "__xz_default_clocking"
                };
                id.name = if scope.is_empty() {
                    leaf.to_string()
                } else {
                    format!("{scope}.{leaf}")
                };
            }
            stamp_default_clocking_markers(stmt, scope);
        }
        StatementKind::If {
            then_stmt,
            else_stmt,
            ..
        } => {
            stamp_default_clocking_markers(then_stmt, scope);
            if let Some(e) = else_stmt {
                stamp_default_clocking_markers(e, scope);
            }
        }
        StatementKind::Case { items, .. } => {
            for it in items {
                stamp_default_clocking_markers(&mut it.stmt, scope);
            }
        }
        StatementKind::For { body, .. }
        | StatementKind::Foreach { body, .. }
        | StatementKind::While { body, .. }
        | StatementKind::DoWhile { body, .. }
        | StatementKind::Repeat { body, .. }
        | StatementKind::Forever { body }
        | StatementKind::ForeverTail { body }
        | StatementKind::RsAction { body }
        | StatementKind::Wait { stmt: body, .. } => stamp_default_clocking_markers(body, scope),
        StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
            for c in stmts.iter_mut() {
                stamp_default_clocking_markers(c, scope);
            }
        }
        StatementKind::RandCase { items } => {
            for (_, c) in items {
                stamp_default_clocking_markers(c, scope);
            }
        }
        StatementKind::WaitOrder { pass, fail, .. } => {
            if let Some(c) = pass {
                stamp_default_clocking_markers(c, scope);
            }
            if let Some(c) = fail {
                stamp_default_clocking_markers(c, scope);
            }
        }
        StatementKind::Assertion(a) => {
            if let Some(c) = &mut a.action {
                stamp_default_clocking_markers(c, scope);
            }
            if let Some(c) = &mut a.else_action {
                stamp_default_clocking_markers(c, scope);
            }
        }
        _ => {}
    }
}

/// Stamp a materialized pending block's cycle-delay markers with its full
/// scope (instance plus generate scope); the instance rewrite alone only
/// reaches the instance scope.
pub(super) fn stamp_pending_default_clocking(stmt: &mut Statement, scope: &str) {
    // Guarded so a body without a cycle delay keeps its shared storage.
    if find_default_clocking_marker(stmt).is_some() {
        stamp_default_clocking_markers(stmt, scope);
    }
}

/// §14.11/§14.12: stamp every materialized process and task body with the
/// scope its cycle delays were written in, and reject a cycle delay whose
/// own module/interface/program scope specifies no default clocking.
/// Pending instance blocks are checked against their recorded scope; their
/// markers are stamped when they materialize.
pub(crate) fn resolve_default_clocking_scopes(elab: &mut ElaboratedModule) -> Result<(), String> {
    let defaults = default_clocking_scopes(elab);
    let instances: Vec<String> = elab
        .instances
        .iter()
        .map(|i| i.path.as_str().to_string())
        .collect();
    let check = |elab: &ElaboratedModule, stmt: &Statement, scope: &str| -> Result<(), String> {
        if let Some(span) = find_default_clocking_marker(stmt)
            && !scope_resolves(&defaults, &instances, scope)
        {
            let loc = span_location(elab, span)
                .map(|l| format!(" at {l}"))
                .unwrap_or_default();
            return Err(format!(
                "A default clocking block must be specified to use the ##n \
                 timing statement{loc}"
            ));
        }
        Ok(())
    };
    // Checks first, against the un-stamped markers, so an error leaves the
    // module untouched.
    for ib in elab
        .initial_blocks
        .iter()
        .chain(&elab.program_initial_blocks)
        .chain(&elab.final_blocks)
    {
        check(elab, &ib.stmt, &ib.scope)?;
    }
    for ab in &elab.always_blocks {
        check(elab, &ab.stmt, &ab.scope)?;
    }
    for p in &elab.pending_initial {
        check(elab, &p.source, &p.scope())?;
    }
    for p in &elab.pending_always {
        check(elab, &p.source, &p.scope())?;
    }
    let task_scopes: Vec<(String, String)> = elab
        .tasks
        .keys()
        .map(|k| (k.clone(), marker_scope(k).to_string()))
        .collect();
    for (key, scope) in &task_scopes {
        if let Some(td) = elab.tasks.get(key) {
            for stmt in td.items.iter() {
                check(elab, stmt, scope)?;
            }
        }
    }
    // Stamp only bodies that carry a marker, so shared task/process
    // storage stays shared when there is nothing to stamp.
    for ib in elab
        .initial_blocks
        .iter_mut()
        .chain(&mut elab.program_initial_blocks)
        .chain(&mut elab.final_blocks)
    {
        if find_default_clocking_marker(&ib.stmt).is_some() {
            let scope = ib.scope.clone();
            stamp_default_clocking_markers(&mut ib.stmt, &scope);
        }
    }
    for ab in &mut elab.always_blocks {
        if find_default_clocking_marker(&ab.stmt).is_some() {
            let scope = ab.scope.clone();
            stamp_default_clocking_markers(&mut ab.stmt, &scope);
        }
    }
    for (key, scope) in &task_scopes {
        if let Some(td) = elab.tasks.get_mut(key)
            && td
                .items
                .iter()
                .any(|stmt| find_default_clocking_marker(stmt).is_some())
        {
            for stmt in td.items.iter_mut() {
                stamp_default_clocking_markers(stmt, scope);
            }
        }
    }
    Ok(())
}
