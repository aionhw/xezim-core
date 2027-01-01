use super::*;

/// True when `e` references any identifier not resolvable in `params` (or the
/// active package/fallback parameter tables), so constant evaluators that
/// default missing identifiers to 0 (like `eval_const_expr_val_env` in
/// `$clog2`) do not fold dependent expressions.
fn expr_has_unbound_ident<P: ParamLookup>(e: &Expression, params: Option<&P>) -> bool {
    match &e.kind {
        ExprKind::Ident(bx_ident) => { let h = &**bx_ident;
            if h.path.is_empty() {
                return false;
            }
            let name = h.path.last().map(|s| s.name.name.as_str()).unwrap_or("");
            let scoped = (h.path.len() >= 2)
                .then(|| format!("{}::{}", h.path[h.path.len() - 2].name.name, name));
            let dotted = (h.path.len() >= 2)
                .then(|| const_parameter_path(e, params))
                .flatten();
            let found_in_params = params.is_some_and(|p| {
                scoped.as_deref().is_some_and(|k| p.get(k).is_some())
                    || dotted.as_deref().is_some_and(|k| p.get(k).is_some())
                    || p.get(name).is_some()
                    || (h.path.len() > 1 && p.get(&h.path[0].name.name).is_some())
            });
            if found_in_params {
                return false;
            }
            let found_in_pkg = CONST_FN_PACKAGE.with(|c| {
                let pkg = c.borrow().clone();
                pkg.is_some_and(|pkg| {
                    let qual = format!("{pkg}::{name}");
                    let dot = format!("{pkg}.{name}");
                    params.is_some_and(|p| p.get(&qual).is_some() || p.get(&dot).is_some())
                        || param_fallback_get(&qual).is_some()
                        || param_fallback_get(&dot).is_some()
                })
            });
            if found_in_pkg || param_fallback_get(name).is_some() {
                return false;
            }
            true
        }
        ExprKind::Paren(inner) => expr_has_unbound_ident(inner, params),
        ExprKind::Unary { operand, .. } => expr_has_unbound_ident(operand, params),
        ExprKind::Binary { left, right, .. } => {
            expr_has_unbound_ident(left, params) || expr_has_unbound_ident(right, params)
        }
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => {
            expr_has_unbound_ident(condition, params)
                || expr_has_unbound_ident(then_expr, params)
                || expr_has_unbound_ident(else_expr, params)
        }
        ExprKind::Concatenation(parts) => parts.iter().any(|p| expr_has_unbound_ident(p, params)),
        ExprKind::Replication(bx_replication) => {let (count, exprs) = (&bx_replication.count, &bx_replication.exprs);
            expr_has_unbound_ident(count, params)
                || exprs.iter().any(|p| expr_has_unbound_ident(p, params))
        }
        ExprKind::Call(bx_call) => {let (func, args) = (&bx_call.func, &bx_call.args);
            expr_has_unbound_ident(func, params)
                || args.iter().any(|a| expr_has_unbound_ident(a, params))
        }
        ExprKind::SystemCall(bx_system_call) => {let (name, args) = (&bx_system_call.name, &bx_system_call.args);
            // §20.6.2 / §20.7: array and type query system functions take a
            // variable, array, or type name as arg 0 (resolved via ARRAYS_TLS /
            // DECL_VAR_TLS / typedefs, not `params`); only check any subsequent
            // dimension expression args.
            if matches!(
                name.as_str(),
                "$bits"
                    | "$size"
                    | "$left"
                    | "$right"
                    | "$high"
                    | "$low"
                    | "$increment"
                    | "$dimensions"
                    | "$unpacked_dimensions"
            ) {
                args.iter().skip(1).any(|a| expr_has_unbound_ident(a, params))
            } else {
                args.iter().any(|a| expr_has_unbound_ident(a, params))
            }
        }
        ExprKind::Index { expr, index } => {
            if expr_has_unbound_ident(index, params) {
                return true;
            }
            // Array-parameter element keys (`pkg::LIM[i]`, `LIM[i]`) are stored
            // per-element in `params` rather than under the bare base name.
            if let Some(idx) = const_eval_i64_with_params_env(index, params) {
                let mut keys = Vec::new();
                const_index_base_keys(expr, params, &mut keys);
                if keys
                    .iter()
                    .any(|k| params.is_some_and(|p| p.get(&format!("{k}[{idx}]")).is_some()))
                {
                    return false;
                }
            }
            expr_has_unbound_ident(expr, params)
        }
        ExprKind::RangeSelect(bx_range_select) => {let (expr, left, right) = (&bx_range_select.expr, &bx_range_select.left, &bx_range_select.right);
            expr_has_unbound_ident(expr, params)
                || expr_has_unbound_ident(left, params)
                || expr_has_unbound_ident(right, params)
        }
        ExprKind::MemberAccess(bx_member_access) => {let (expr, member) = (&bx_member_access.expr, &bx_member_access.member);
            if let ExprKind::Ident(bx_ident1) = &expr.kind
                && (&**bx_ident1).path.len() == 1
                && (&**bx_ident1).path[0].selects.is_empty()
                && let Some(p) = params
            { let h = &**bx_ident1;
                let base = &h.path[0].name.name;
                if p.get(&format!("{base}.{}", member.name)).is_some()
                    || p.get(&format!("{base}::{}", member.name)).is_some()
                {
                    return false;
                }
            }
            expr_has_unbound_ident(expr, params)
        }
        _ => false,
    }
}

/// The first UNPACKED dimension of a declarator as inclusive `(lo, hi)` bounds,
/// when both ends const-evaluate. `[N]` is `0..N-1`; `[l:r]` is normalized
/// ascending so the result matches `ElaboratedClass::array_properties`, which
/// stores `(l.min(r), l.max(r), width)`.
pub(super) fn const_unpacked_bounds(
    dims: &[UnpackedDimension],
    params: Option<&HashMap<String, Value>>,
) -> Option<(i64, i64)> {
    let (left, right) = const_unpacked_decl_bounds(dims, params)?;
    Some((left.min(right), left.max(right)))
}

/// §7.4.2 / §10.9.1: retain the left bound for positional array initializers.
pub(super) fn const_unpacked_decl_bounds(
    dims: &[UnpackedDimension],
    params: Option<&HashMap<String, Value>>,
) -> Option<(i64, i64)> {
    match dims.first()? {
        UnpackedDimension::Expression { expr, .. } => {
            match const_eval_i64_with_params(expr, params) {
                Some(n) if n > 0 => Some((0, n - 1)),
                _ => None,
            }
        }
        UnpackedDimension::Range { left, right, .. } => {
            let l = const_eval_i64_with_params(left, params)?;
            let r = const_eval_i64_with_params(right, params)?;
            Some((l, r))
        }
        // `[N]` with a bare identifier is grammatically ambiguous: a TYPE name
        // makes it associative, a CONSTANT makes it a size. The parser cannot
        // decide and always yields `Associative`. Inside a `localparam` array
        // the name is a size whenever it evaluates in the class constant scope
        // — an associative localparam has no meaning, since it could not be
        // positionally initialized by the `'{...}` it is required to carry.
        UnpackedDimension::Associative {
            data_type: Some(dt),
            ..
        } => {
            if let Some(UnpackedDimension::Expression { expr, .. }) =
                params.and_then(|p| scoped_const_dim(&dims[0], p))
            {
                let n = const_eval_i64_with_params(&expr, params)?;
                return (n > 0).then(|| (0, n - 1));
            }
            let nm = get_type_name(dt)?;
            let n = params?.get(&nm)?.to_u64()? as i64;
            if n > 0 { Some((0, n - 1)) } else { None }
        }
        _ => None,
    }
}

/// §13.4.3: interpret a user constant-function call against FUNCS_TLS and
/// return its result at the function's DECLARED return type (width and
/// signedness, or real). None when the call's shape, the function or any
/// argument cannot be resolved — callers keep their prior fallback.
///
/// A plain table of `params` stays the caller's. Overlaid rows are flattened
/// into a new table, once, which ends in the shell of the call.
pub(super) fn const_eval_user_call<P: ParamLookup>(
    expr: &Expression,
    params: Option<&P>,
) -> Option<Value> {
    call_or_as_before(|| eval_user_call(expr, params))
}

fn eval_user_call<P: ParamLookup>(expr: &Expression, params: Option<&P>) -> Option<Value> {
    let ExprKind::Call(bx_call1) = &expr.kind else {
        return None;
    };let (func, args) = (&bx_call1.func, &bx_call1.args);
    // §11.2.1: a built-in method of a parameter, `STR.len()`.
    let method = match params {
        Some(p) => const_method_value(expr, p),
        None => param_fallback_with(|fallback| const_method_value(expr, fallback)),
    };
    if method.is_some() {
        return method;
    }
    // A SCOPED call (`p::LOG2(64)`) reaches here as either a 2-segment Ident
    // or MemberAccess{Ident(p), LOG2} — resolve the qualified registration
    // first so the right package's fn wins.
    let (fname, scoped_key) = match &func.kind {
        ExprKind::Ident(bx_ident2) => { let h = &**bx_ident2;
            let leaf = h.path.last().map(|s| s.name.name.clone())?;
            let sk = (h.path.len() >= 2)
                .then(|| format!("{}::{}", h.path[h.path.len() - 2].name.name, leaf));
            (leaf, sk)
        }
        ExprKind::MemberAccess(bx_member_access1) => {let (base, member) = (&bx_member_access1.expr, &bx_member_access1.member);
            let sk = match &base.kind {
                ExprKind::Ident(bx_ident3) if (&**bx_ident3).path.len() == 1 => { let bh = &**bx_ident3;
                    Some(format!("{}::{}", bh.path[0].name.name, member.name))
                }
                _ => None,
            };
            (member.name.clone(), sk)
        }
        _ => return None,
    };
    let scoped_key = scoped_key.or_else(|| const_fn_lexical_key(&fname));
    let funcs = FUNCS_TLS.with(|cell| {
        cell.borrow()
            .as_ref()
            .filter(|m| {
                scoped_key.as_deref().is_some_and(|k| m.contains_key(k)) || m.contains_key(&fname)
            })
            .cloned()
    })?;
    // The instance's OWN declaration of a name it declares at its own scope
    // wins over whichever same-named function registered first design-wide
    // (`calcBaseAddrs` exists in both verilog-axi's `axi_interconnect` and
    // `axi_apb_bridge`; the bare-name table kept the wrong body).
    let local_fd = if scoped_key.is_none() {
        CONST_FN_LOCAL_BODIES.with(|c| {
            c.borrow()
                .as_ref()
                .and_then(|bodies| bodies.get(&fname).cloned())
        })
    } else {
        None
    };
    let fd = local_fd.or_else(|| {
        scoped_key
            .as_deref()
            .and_then(|k| funcs.get(k))
            .or_else(|| funcs.get(&fname))
            .cloned()
    })?;
    let mut shell = ElaboratedModule::new(String::new());
    // A table made for this call (an overlay, flattened) moves into the shell.
    // A borrowed one is copied and stays in use: `imported_parameter` knows an
    // instance's scope by the address of its table.
    let params = match params.map(ParamLookup::to_hashmap) {
        Some(std::borrow::Cow::Owned(table)) => {
            shell.parameters = table;
            None
        }
        Some(std::borrow::Cow::Borrowed(table)) => {
            shell.parameters = table.clone();
            Some(table)
        }
        None => None,
    };
    shell.functions = FuncTable::from_shared(Rc::clone(&funcs));
    // Generate-if conditions reach this shell with no typedef table. A formal
    // `fmt_unit_types_t` then has no element width, so `types[i] == MERGED`
    // reads a bit and the merged opgroup is not generated. The localparam
    // path uses the module elaboration, which already has the types.
    if let Some(types) = TYPEDEF_TYPES_TLS.with(|c| c.borrow().clone()) {
        shell.typedef_types = types;
    }
    // Widths too: a missing entry makes `resolve_type_width` answer 32, and
    // the actual is zero-extended. An ascending `[0:N]` index then reads the
    // top of that 32-bit word (zeros) instead of element 0.
    if let Some(widths) = TYPEDEF_WIDTHS_TLS.with(|c| c.borrow().clone()) {
        shell.typedefs = TypedefTable::from_shared(widths);
    }
    // And the dimensions, for a formal or result of an array typedef.
    if fd
        .ports
        .iter()
        .map(|port| &port.data_type)
        .chain([&fd.return_type])
        .any(|dt| matches!(dt, DataType::TypeReference { .. }))
    {
        shell.typedef_unpacked_dims = TYPEDEF_DIMS_TLS.with(|c| c.borrow().clone());
    }
    // §13.4.3, §26.3: the actuals are evaluated in the calling scope. A
    // package parameter its definition imports (`vbits(NA)` under
    // `import p::*`) is in an instance's map only as `p::NA` when the
    // parent does not import `p`, so read a bare name the map lacks through
    // the definition's imports, else from the package/$unit fallback, as a
    // bare name is read elsewhere in the evaluator. The body below still
    // sees only the caller's map.
    let mut imported: HashMap<String, Value> = HashMap::default();
    for a in args {
        for_each_sub_expr(a, &mut |e| {
            if let ExprKind::Ident(bx_ident4) = &e.kind
                && (&**bx_ident4).root.is_none()
                && let [seg] = (&**bx_ident4).path.as_slice()
                && !shell.parameters.contains_key(&seg.name.name)
                && !imported.contains_key(&seg.name.name)
                && let Some(v) =
                    imported_parameter(&seg.name.name, params.unwrap_or(&shell.parameters))
                        .or_else(|| param_fallback_get(&seg.name.name))
            { let _h = &**bx_ident4;
                imported.insert(seg.name.name.clone(), v);
            }
        });
    }
    let actual_env = if imported.is_empty() {
        ParamEnv::Single(&shell.parameters)
    } else {
        ParamEnv::Overlay {
            base: &shell.parameters,
            top: &imported,
        }
    };
    // §13.4.3/§6.24.1: the function casts to the typedefs of the scope
    // that declares it: its package (registered as `pkg::f` with this
    // body), else, called from an instance that does not declare it, `$unit`.
    let owner = match scoped_key.as_deref().and_then(|k| k.split_once("::")) {
        Some((pkg, _)) => Some(pkg.to_string()),
        None => funcs
            .iter()
            .filter(|(k, f)| {
                f.span == fd.span && k.split_once("::").is_some_and(|(_, leaf)| leaf == fname)
            })
            .map(|(k, _)| {
                k.split_once("::")
                    .map_or(k.as_str(), |(pkg, _)| pkg)
                    .to_string()
            })
            .min(),
    };
    let foreign = owner.is_none()
        && CONST_FN_LOCAL_FUNCS
            .with(|c| c.borrow().as_ref().is_some_and(|own| !own.contains(&fname)));
    let mut argv = Vec::with_capacity(args.len());
    for a in args {
        // A pattern actual of a packed-struct formal (#680), as in a constant.
        let env = Some(&actual_env);
        if let Some(v) =
            const_fn_struct_pattern_actual(&fd, argv.len(), a, env, &shell, &owner, foreign)
        {
            argv.push(v);
            continue;
        }
        let folded = substitute_const_fn_calls(a, Some(&actual_env), &shell, 0)?;
        if expr_has_call(&folded) || !is_const_expr(&folded, &actual_env) {
            return None;
        }
        // §13.4.3: actuals retain width, signedness, realness and X/Z until
        // conversion to the formal; an i64/32-bit bridge loses those values.
        argv.push(const_function_actual(
            fd.ports.get(argv.len()),
            &folded,
            Some(&actual_env),
            &shell,
        ));
    }
    let prev_in_unit = CONST_FN_IN_UNIT.with(|c| c.replace(foreign));
    let prev_owner = CONST_FN_PACKAGE.with(|c| c.replace(owner));
    let v = eval_const_user_function(&fd, &argv, Some(&shell.parameters), &shell, 0);
    CONST_FN_PACKAGE.with(|c| *c.borrow_mut() = prev_owner);
    CONST_FN_IN_UNIT.with(|c| c.set(prev_in_unit));
    match v {
        Some(ConstFnResult::Scalar(x) | ConstFnResult::Text(x)) => Some(x),
        _ => None,
    }
}


/// Candidate ENV KEYS for the base of a constant `base[index]` element
/// select. `register_array_param` stores each element of an unpacked-array
/// parameter under `base[idx]`: bare (`LIM[i]`) at module scope, scoped
/// (`pkg::LIM[i]`, the `alias_pkg_param` spelling) for package parameters,
/// dotted (`u.mod.A[i]`) for inlined instances. A scoped reference parses
/// either as a multi-segment Ident or as a MemberAccess, so enumerate the
/// `::` and `.` spellings (bare leaf last, matching the existing bare-leaf
/// fallback for Ident bases).
pub(crate) fn const_index_base_keys<P: ParamLookup>(
    e: &Expression,
    params: Option<&P>,
    out: &mut Vec<String>,
) {
    match &e.kind {
        ExprKind::Ident(bx_ident5) if (&**bx_ident5).path.iter().all(|s| s.selects.is_empty()) => { let h = &**bx_ident5;
            let segs: Vec<&str> = h.path.iter().map(|s| s.name.name.as_str()).collect();
            if segs.len() > 1 {
                out.push(segs.join("::"));
                out.push(segs.join("."));
            }
            if segs.len() == 1
                && let Some(last) = segs.last()
            {
                out.push((*last).to_string());
            }
        }
        ExprKind::MemberAccess(bx_member_access2) => {let (expr, member) = (&bx_member_access2.expr, &bx_member_access2.member);
            let mut subs = Vec::new();
            const_index_base_keys(expr, params, &mut subs);
            for s in subs {
                out.push(format!("{}::{}", s, member.name));
                out.push(format!("{}.{}", s, member.name));
            }
        }
        ExprKind::Index { expr, index } => {
            if let Some(index) = const_eval_i64_with_params_env(index, params) {
                let mut bases = Vec::new();
                const_index_base_keys(expr, params, &mut bases);
                out.extend(bases.into_iter().map(|base| format!("{base}[{index}]")));
            }
        }
        ExprKind::Paren(inner) => const_index_base_keys(inner, params, out),
        _ => {}
    }
}

/// Full spelling of a hierarchical path with constant selects, for parameter
/// lookup and member-wise storage. Retain every selected instance or element.
pub(super) fn const_parameter_path<P: ParamLookup>(
    expr: &Expression,
    params: Option<&P>,
) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(bx_ident6) => { let h = &**bx_ident6;
            let mut path = String::new();
            for (i, segment) in h.path.iter().enumerate() {
                if i > 0 {
                    path.push('.');
                }
                path.push_str(&segment.name.name);
                for select in &segment.selects {
                    let index = const_eval_i64_with_params_env(select, params)?;
                    path.push_str(&format!("[{index}]"));
                }
            }
            Some(path)
        }
        ExprKind::MemberAccess(bx_member_access3) => { let (expr, member) = (&bx_member_access3.expr, &bx_member_access3.member); Some(format!(
            "{}.{}",
            const_parameter_path(expr, params)?,
            member.name
        )) },
        ExprKind::Index { expr, index } => Some(format!(
            "{}[{}]",
            const_parameter_path(expr, params)?,
            const_eval_i64_with_params_env(index, params)?
        )),
        ExprKind::Paren(inner) => const_parameter_path(inner, params),
        _ => None,
    }
}

/// §5.7.1, §11.6.1, §11.8.2: fold literal-only pattern keys with their
/// widths and signedness. Other expressions retain the scalar evaluator.
/// Bounds only guard admission; they do not supply an expression context.
pub fn const_eval_pattern_index(
    expr: &Expression,
    params: Option<&HashMap<String, Value>>,
    bounds: (i64, i64),
) -> Option<i64> {
    let p_dyn = params.map(|p| p as &dyn ParamLookup);
    const_eval_pattern_index_env(expr, p_dyn.as_ref(), bounds)
}

pub(super) fn const_eval_pattern_index_env<P: ParamLookup>(
    expr: &Expression,
    params: Option<&P>,
    bounds: (i64, i64),
) -> Option<i64> {
    const_eval_typed_pattern_index_env(expr, params, bounds)
        .or_else(|| const_eval_i64_with_params_env(expr, params))
}

/// The typed part of pattern-index evaluation; callers keep their own fallback.
pub fn const_eval_literal_pattern_index(expr: &Expression, bounds: (i64, i64)) -> Option<i64> {
    const_eval_typed_pattern_index_env::<HashMap<String, Value>>(expr, None, bounds)
}

/// [`const_eval_literal_pattern_index`] whose leaves may also be integral
/// parameters bound in `params` (bare, or `pkg::NAME`): a parameter has its
/// declared width and sign (§6.20.2), so `'{(F + 4'd1): v}` over a 4-bit `F`
/// of 15 keys element 0 (§11.6.1).
pub fn const_eval_typed_pattern_index(
    expr: &Expression,
    params: Option<&HashMap<String, Value>>,
    bounds: (i64, i64),
) -> Option<i64> {
    const_eval_typed_pattern_index_env(expr, params, bounds)
}

fn const_eval_typed_pattern_index_env<P: ParamLookup>(
    expr: &Expression,
    params: Option<&P>,
    bounds: (i64, i64),
) -> Option<i64> {
    fn literals<P: ParamLookup>(
        e: &Expression,
        params: Option<&P>,
        max_width: u32,
    ) -> Option<()> {
        let literals = |e: &Expression, max_width: u32| literals(e, params, max_width);
        match &e.kind {
            // §6.20, §26.3: a parameter operand has its declared type.
            ExprKind::Ident(bx_ident7)
                if (&**bx_ident7).root.is_none()
                    && (1..=2).contains(&(&**bx_ident7).path.len())
                    && (&**bx_ident7).path.iter().all(|s| s.selects.is_empty()) =>
            { let h = &**bx_ident7;
                let name = &h.path.last()?.name.name;
                let key = match h.path.len() {
                    1 => name.clone(),
                    _ => format!("{}::{}", h.path[0].name.name, name),
                };
                let v = params?.get(&key)?;
                (!v.is_real
                    && !v.has_xz()
                    && !tls_is_string_param(name)
                    && v.width > 0
                    && v.width <= max_width)
                    .then_some(())
            }
            // `pkg::NAME` parses as a member access of the package name.
            ExprKind::MemberAccess(bx_member_access4) => {let (base, member) = (&bx_member_access4.expr, &bx_member_access4.member);
                let ExprKind::Ident(h) = &base.kind else {
                    return None;
                };
                if h.root.is_some() || h.path.len() != 1 || !h.path[0].selects.is_empty() {
                    return None;
                }
                let v = params?.get(&format!("{}::{}", h.path[0].name.name, member.name))?;
                (!v.is_real
                    && !v.has_xz()
                    && !tls_is_string_param(&member.name)
                    && v.width > 0
                    && v.width <= max_width)
                    .then_some(())
            }
            // §11.7: the sign casts keep their operand's width.
            ExprKind::SystemCall(bx_system_call1)
                if matches!(bx_system_call1.name.as_str(), "$signed" | "$unsigned") && bx_system_call1.args.len() == 1 =>
            {let (_name, args) = (&bx_system_call1.name, &bx_system_call1.args);
                literals(&args[0], max_width)
            }
            ExprKind::Number(bx_number)
                if matches!(&**bx_number, NumberLiteral::Integer { .. }) => {let NumberLiteral::Integer {
                size, signed, base, value, ..
             } = &**bx_number else { unreachable!() };
                let radix = match base {
                    NumberBase::Binary => 2,
                    NumberBase::Octal => 8,
                    NumberBase::Decimal => 10,
                    NumberBase::Hex => 16,
                };
                let digits = value.replace('_', "");
                let digits = u64::from_str_radix(&digits, radix)
                    .or_else(|_| i64::from_str_radix(&digits, radix).map(|v| v as u64))
                    .ok()?;
                let width = size.unwrap_or(32);
                // Keep large unsized values on the general evaluator so
                // this scalar folding path cannot truncate their magnitude.
                let unsized_max = if *signed && matches!(base, NumberBase::Decimal) {
                    i32::MAX as u64
                } else {
                    u32::MAX as u64
                };
                (width > 0 && width <= max_width && (size.is_some() || digits <= unsized_max))
                    .then_some(())
            }
            ExprKind::Paren(inner) => literals(inner, max_width),
            ExprKind::Unary {
                op: UnaryOp::Plus | UnaryOp::Minus | UnaryOp::BitNot | UnaryOp::LogNot,
                operand,
            } => literals(operand, max_width),
            ExprKind::Binary { op, left, right }
                if matches!(
                    op,
                    BinaryOp::Add
                        | BinaryOp::Sub
                        | BinaryOp::Mul
                        | BinaryOp::Div
                        | BinaryOp::Mod
                        | BinaryOp::BitAnd
                        | BinaryOp::BitOr
                        | BinaryOp::BitXor
                        | BinaryOp::BitXnor
                        | BinaryOp::ShiftLeft
                        | BinaryOp::ShiftRight
                        | BinaryOp::ArithShiftLeft
                        | BinaryOp::ArithShiftRight
                        | BinaryOp::Eq
                        | BinaryOp::Neq
                        | BinaryOp::CaseEq
                        | BinaryOp::CaseNeq
                        | BinaryOp::Lt
                        | BinaryOp::Leq
                        | BinaryOp::Gt
                        | BinaryOp::Geq
                ) =>
            {
                literals(left, max_width)?;
                // §11.4.10: counts are unsigned and self-determined. The
                // typed evaluator narrows them to u32; retain the old path
                // when the count's tree can have more than 32 bits.
                let shift = matches!(
                    op,
                    BinaryOp::ShiftLeft
                        | BinaryOp::ShiftRight
                        | BinaryOp::ArithShiftLeft
                        | BinaryOp::ArithShiftRight
                );
                literals(right, if shift { 32 } else { max_width })
            }
            ExprKind::Conditional {
                condition,
                then_expr,
                else_expr,
            } => {
                literals(condition, max_width)?;
                literals(then_expr, max_width)?;
                literals(else_expr, max_width)
            }
            _ => None,
        }
    }
    if literals(expr, params, 64).is_some() {
        let empty = HashMap::default();
        let value = match params {
            Some(p) => eval_const_expr_val_inner(expr, p, &mut const_context::Types::default()),
            None => eval_const_expr_val(expr, &empty),
        };
        // Preserve the old index conversion for unsigned high-bit 32-bit
        // keys, and the old fallback for unresolved or out-of-range keys.
        let unsigned_max = if value.width == 32 {
            i32::MAX as u64
        } else {
            i64::MAX as u64
        };
        if (value.is_signed || value.to_u64().is_some_and(|v| v <= unsigned_max))
            && let Some(index) = value.to_index()
            && (bounds.0.min(bounds.1)..=bounds.0.max(bounds.1)).contains(&index)
        {
            return Some(index);
        }
    }
    None
}

thread_local! {
    static SIGN_EXTEND_SIZED_LITERALS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Evaluate a constant integer expression like [`const_eval_i64_with_params`],
/// sign-extending sized and non-decimal signed literals per §5.7.1 (`8'shFB`
/// -> `-5`, `3'sb101` -> `-3`, `'shFFFFFFFB` -> `-5`). Used by class
/// value-parameter folding (#1798–#1800) without disturbing legacy
/// pattern-index fallback semantics.
pub fn const_eval_class_param_i64(
    expr: &Expression,
    params: Option<&HashMap<String, Value>>,
) -> Option<i64> {
    let prev = SIGN_EXTEND_SIZED_LITERALS.with(|c| c.replace(true));
    let res = const_eval_i64_with_params(expr, params);
    SIGN_EXTEND_SIZED_LITERALS.with(|c| c.set(prev));
    res
}

/// The 4-state value of `expr`. Without `params`, only an expression without
/// names has one: a name could resolve to another scope's parameter.
fn fold_value<P: ParamLookup>(expr: &Expression, params: Option<&P>) -> Option<Value> {
    let types = &mut const_context::Types::default();
    let Some(p) = params else {
        let empty = HashMap::<String, Value>::default();
        return is_const_expr(expr, &empty)
            .then(|| eval_const_expr_val_inner(expr, &empty, types));
    };
    Some(eval_const_expr_val_inner(expr, p, types))
}

pub fn const_eval_i64_with_params_env<P: ParamLookup>(
    expr: &Expression,
    params: Option<&P>,
) -> Option<i64> {
    // §6.16, §7.12: `STR.len` without parentheses.
    if matches!(&expr.kind, ExprKind::Ident(h) if h.path.len() > 1)
        && let Some(value) = params.and_then(|p| const_method_value(expr, p))
    {
        return value.to_i64();
    }
    if matches!(&expr.kind, ExprKind::Ident(h) if h.path.len() > 1)
        || matches!(&expr.kind, ExprKind::MemberAccess(_))
    {
        if let Some(value) = params.and_then(|p| p.get(&const_parameter_path(expr, params)?)) {
            return value.to_i64();
        }
    }
    // §25.5 interface-port parameter (`c.DEPTH`) — dotted key seeded at
    // child inlining; parses as MemberAccess. Resolve once without building
    // format! strings in a match guard.
    if let ExprKind::MemberAccess(bx_member_access5) = &expr.kind
        && let ExprKind::Ident(bx_ident8) = &bx_member_access5.expr.kind
        && (&**bx_ident8).path.len() == 1
        && (&**bx_ident8).path[0].selects.is_empty()
        && let Some(p) = params
    { let h = &**bx_ident8; let (_base, member) = (&bx_member_access5.expr, &bx_member_access5.member);
        let base_name = &h.path[0].name.name;
        if let Some(v) = p
            .get(&format!("{base_name}.{}", member.name))
            .or_else(|| p.get(&format!("{base_name}::{}", member.name)))
        {
            return v.to_i64();
        }
    }
    match &expr.kind {
        // §6.20.2/§26.3: element of an UNPACKED-ARRAY parameter in a
        // constant context — `pkg::LIM[3]`, `LIM[1]`, `u.mod.A[2]`.
        // `register_array_param` stores each element under `base[idx]`
        // (scoped `pkg::LIM[i]` for package arrays, bare `LIM[i]` at module
        // scope, dotted for inlined instances), but this i64 evaluator had
        // no Index arm at all: a dimension sized by an array element
        // (`int mem [pkg::LIM[3]]`) evaluated 0 and the array silently
        // vanished. Try the qualified spellings of the base first, then the
        // Value evaluator's packed bit-/element-select for bases that
        // actually resolve.
        ExprKind::Index { expr: base, index } => {
            // §6.20.2/§26.3: element of an UNPACKED-ARRAY parameter —
            // `pkg::LIM[3]`, `LIM[1]`, `u.mod.A[2]`. register_array_param
            // stores each element under `base[idx]` (scoped `pkg::LIM[i]`
            // for package arrays, bare `LIM[i]` at module scope, dotted for
            // inlined instances). Try those env keys first; everything else
            // keeps the former `Index | MemberAccess` tail below (delegate
            // to the full value evaluator).
            if let Some(idx) = const_eval_i64_with_params_env(index, params) {
                let mut keys = Vec::new();
                const_index_base_keys(base, params, &mut keys);
                for k in &keys {
                    if let Some(v) = params.and_then(|p| p.get(&format!("{}[{}]", k, idx))) {
                        return v.to_i64();
                    }
                }
            }
            let p = params?;
            if !is_const_expr(expr, p) {
                return None;
            }
            eval_const_expr_val_inner(expr, p, &mut const_context::Types::default()).to_i64()
        }
        ExprKind::Number(bx_number1)
            if matches!(&**bx_number1, NumberLiteral::Integer { .. }) => {let NumberLiteral::Integer {
            size,
            signed,
            base,
            value,
            ..
         } = &**bx_number1 else { unreachable!() };
            let r = match base {
                NumberBase::Binary => 2,
                NumberBase::Octal => 8,
                NumberBase::Hex => 16,
                NumberBase::Decimal => 10,
            };
            let clean = value.replace('_', "");
            if !SIGN_EXTEND_SIZED_LITERALS.with(|c| c.get()) || clean.starts_with('-') {
                return i64::from_str_radix(&clean, r).ok();
            }
            let raw = u64::from_str_radix(&clean, r).ok()?;
            let masked = match size {
                Some(w) if *w > 0 && *w < 64 => raw & ((1u64 << *w) - 1),
                _ => raw,
            };
            // §5.7.1: sized or non-decimal signed literals sign-extend from
            // their bit width (`8'shFB` -> -5, `3'sb101` -> -3, `'shFFFFFFFB`
            // -> -5). Plain decimal (`size: None, base: Decimal`) stays
            // non-negative magnitude (unary `-` negates it).
            if *signed && (size.is_some() || !matches!(base, NumberBase::Decimal)) {
                let w = match size {
                    Some(w) => *w,
                    None => Value::unsized_integer_width(&clean, r, true),
                };
                if w > 0 && w < 64 && ((masked >> (w - 1)) & 1) != 0 {
                    let sign_ext = masked | (!0u64 << w);
                    return Some(sign_ext as i64);
                }
                return Some(masked as i64);
            }
            i64::try_from(masked).ok()
        }
        ExprKind::Number(bx_number2) if matches!(&**bx_number2, NumberLiteral::UnbasedUnsized('0'))  => { let NumberLiteral::UnbasedUnsized('0') = &**bx_number2 else { unreachable!() }; Some(0) },
        ExprKind::Number(bx_number3) if matches!(&**bx_number3, NumberLiteral::UnbasedUnsized('1'))  => { let NumberLiteral::UnbasedUnsized('1') = &**bx_number3 else { unreachable!() }; Some(1) },
        // Time literal magnitude in tick units (1 ns).
        ExprKind::Number(bx_number4) if matches!(&**bx_number4, NumberLiteral::Time(_s))  => { let NumberLiteral::Time(s) = &**bx_number4 else { unreachable!() }; Some((*s * 1e9) as i64) },
        ExprKind::Ident(bx_ident9) => { let hier = &**bx_ident9;
            let name = hier.path.last().map(|s| s.name.name.as_str()).unwrap_or("");
            // §26.3: a SCOPED `P::x` resolves against THAT package's parameter
            // alias (`alias_pkg_param` registers every package parameter under
            // `pkg::name`). Taking only the leaf dropped the qualifier, so a
            // cross-package reference (`$clog2(cfg_pkg::DEPTH) - 6`) read the
            // bare slot — absent unless someone imported it — and evaluated 0,
            // driving every dependent range negative.
            let scoped = (hier.path.len() >= 2)
                .then(|| format!("{}::{}", hier.path[hier.path.len() - 2].name.name, name));
            // §25.5: interface-port parameter (`c.DEPTH`) — seeded under its
            // dotted spelling at child inlining; try it before the bare name.
            let dotted = (hier.path.len() >= 2)
                .then(|| const_parameter_path(expr, params))
                .flatten();
            scoped
                .as_deref()
                .and_then(|k| params.and_then(|p| p.get(k)))
                .or_else(|| {
                    dotted
                        .as_deref()
                        .and_then(|k| params.and_then(|p| p.get(k)))
                })
                .or_else(|| params.and_then(|p| p.get(name)))
                .and_then(|v| v.to_i64())
                // A package function's own parameter (`N` in `unit_type_t [0:N-1]`)
                // sizes the formal while the generate-if shell is evaluating the
                // call. The value lives under `pkg::N`; the instance map does not
                // re-import it. Same lookup as `eval_const_expr_val`.
                .or_else(|| {
                    CONST_FN_PACKAGE.with(|c| {
                        c.borrow().clone().and_then(|pkg| {
                            let qual = format!("{pkg}::{name}");
                            let dotted = format!("{pkg}.{name}");
                            params
                                .and_then(|p| p.get(&qual).or_else(|| p.get(&dotted)).cloned())
                                .or_else(|| param_fallback_get(&qual))
                                .or_else(|| param_fallback_get(&dotted))
                                .and_then(|v| v.to_i64())
                        })
                    })
                })
                // Fall back to the global package/$unit param snapshot so that a
                // dimension like `[paddr_width_p - page_offset_width_gp - 1:0]`
                // (where the global `page_offset_width_gp` is absent from the
                // scoped instance-merge param map) resolves instead of dropping
                // the whole dimension — which otherwise mis-sized black-parrot's
                // bp_pte_leaf_s and wrapped r_entry_high_bits_lp.
                .or_else(|| param_fallback_get(name).and_then(|v| v.to_i64()))
                // XEZIM_TRACE_PARAM: a name the const evaluator cannot
                // resolve is what most callers silently turn into 0 — the
                // classic seed of a `[N-1:0]` underflow (`LOG_X - 6` with
                // `LOG_X` unresolved → −6). Loud only when traced.
                .or_else(|| {
                    param_trace(
                        "const-eval:MISS",
                        name,
                        "unresolved identifier (callers default it to 0)",
                    );
                    None
                })
        }
        ExprKind::Binary { op, left, right } => {
            if matches!(op, BinaryOp::Lt | BinaryOp::Leq | BinaryOp::Gt | BinaryOp::Geq)
                && let Some(p) = params
                && (names_string_param(left, p) || names_string_param(right, p))
            {
                return eval_const_expr_val_inner(expr, p, &mut const_context::Types::default()).to_i64();
            }
            // LRM §11.4 — full operator set, evaluated in i64 context.
            // Short-circuit logical/conditional handled separately to avoid
            // unnecessary right-side eval (and to match LRM §11.4.7 logical
            // short-circuit semantics).
            match op {
                BinaryOp::LogAnd | BinaryOp::CondAnd => {
                    let l = const_eval_i64_with_params_env(left, params)?;
                    if l == 0 {
                        return Some(0);
                    }
                    let r = const_eval_i64_with_params_env(right, params)?;
                    Some(if r != 0 { 1 } else { 0 })
                }
                BinaryOp::LogOr => {
                    let l = const_eval_i64_with_params_env(left, params)?;
                    if l != 0 {
                        return Some(1);
                    }
                    let r = const_eval_i64_with_params_env(right, params)?;
                    Some(if r != 0 { 1 } else { 0 })
                }
                // LRM §11.4.6 wildcard equality `==?` / inequality `!=?`: the
                // right operand's x/z are don't-cares, and a left x at a non-masked
                // position makes the result x. Handled before the `_` block because
                // an x-bearing operand (`4'b1010 ==? 4'b10xx`) does not fold to i64
                // and would otherwise defeat the eager `?`. Fold the whole
                // expression through the full value evaluator; an x/z or real result
                // is not a static bound.
                BinaryOp::WildcardEq | BinaryOp::WildcardNeq => {
                    let p = params?;
                    let v = eval_const_expr_val_inner(
                        expr,
                        p,
                        &mut const_context::Types::default(),
                    );
                    if v.is_real || v.has_xz() {
                        None
                    } else {
                        v.to_i64()
                    }
                }
                _ => {
                    let l = const_eval_i64_with_params_env(left, params)?;
                    let r = const_eval_i64_with_params_env(right, params)?;
                    match op {
                        BinaryOp::Add => l.checked_add(r),
                        BinaryOp::Sub => l.checked_sub(r),
                        BinaryOp::Mul => l.checked_mul(r),
                        // §11.4.3: the 64-bit result wraps at MIN / -1;
                        // MIN % -1 is zero. Zero divisors remain invalid.
                        BinaryOp::Div => (r != 0).then(|| l.wrapping_div(r)),
                        BinaryOp::Mod => (r != 0).then(|| l.wrapping_rem(r)),
                        // LRM §11.4.3 power. The result is truncated to the BASE
                        // operand's self-determined width and takes the base's
                        // signedness (§11.8.1, Table 11-21): `4'sd3 ** 3` is -5, not
                        // 2**3=8's 27, so a signed 4-bit base wraps (`3**2` = -7, `2**4`
                        // = 0) exactly as `Value::power` and the reference's runtime
                        // do. A negative exponent is 1 divided by the absolute power
                        // (`1 ** -3` = 1, `2 ** -3` = 0; `0 ** -n` is division by zero).
                        // The eager i64 operands have lost the base width, and the
                        // value evaluator must run the exponent at full width to detect
                        // a sign bit, so delegate the whole power to `Value::power`;
                        // only a clean (x/z-free, non-real) result is a static bound.
                        // The packed-dimension size then takes the bound's magnitude
                        // (`(hi - lo).abs() + 1`) like the reference (issue #2026 #10).
                        BinaryOp::Power => {
                            let lv = fold_value(left, params)?;
                            let rv = fold_value(right, params)?;
                            if lv.is_real || rv.is_real || lv.has_xz() || rv.has_xz() {
                                None
                            } else {
                                let res = lv.power(&rv);
                                if res.is_real || res.has_xz() {
                                    None
                                } else {
                                    res.to_i64()
                                }
                            }
                        }
                        BinaryOp::ShiftLeft | BinaryOp::ArithShiftLeft => {
                            // Overshifting a 64-bit const past its width leaves
                            // 0 (all bits shifted out). `wrapping_shl(r as u32)`
                            // masked mod 64 and turned `(1 << 64)` into `1`,
                            // inflating packed/generate range bounds (issue
                            // #2026 #7).
                            if r >= 64 {
                                Some(0)
                            } else {
                                Some(l.wrapping_shl(r as u32))
                            }
                        }
                        BinaryOp::ShiftRight => {
                            if r >= 64 {
                                Some(0)
                            } else {
                                Some((l as u64).wrapping_shr(r as u32) as i64)
                            }
                        }
                        BinaryOp::ArithShiftRight => {
                            if r >= 64 {
                                Some(if l < 0 { -1 } else { 0 })
                            } else {
                                Some(l.wrapping_shr(r as u32))
                            }
                        }
                        BinaryOp::BitAnd => Some(l & r),
                        BinaryOp::BitOr => Some(l | r),
                        BinaryOp::BitXor => Some(l ^ r),
                        BinaryOp::BitXnor => Some(!(l ^ r)),
                        // LRM §11.4.4 equality / §11.4.5 case equality.
                        BinaryOp::Eq | BinaryOp::CaseEq => Some(if l == r { 1 } else { 0 }),
                        BinaryOp::Neq | BinaryOp::CaseNeq => Some(if l != r { 1 } else { 0 }),
                        // LRM §11.4.6 logical implication `->` (`!l || r`) and
                        // equivalence `<->` (`l == r` as truth values).
                        BinaryOp::LogImplies => {
                            Some(if l == 0 { 1 } else if r == 0 { 0 } else { 1 })
                        }
                        BinaryOp::LogEquiv => {
                            Some(if (l != 0) == (r != 0) { 1 } else { 0 })
                        }
                        // LRM §11.4.6 relational.
                        BinaryOp::Lt => Some(if l < r { 1 } else { 0 }),
                        BinaryOp::Leq => Some(if l <= r { 1 } else { 0 }),
                        BinaryOp::Gt => Some(if l > r { 1 } else { 0 }),
                        BinaryOp::Geq => Some(if l >= r { 1 } else { 0 }),
                        _ => None,
                    }
                }
            }
        }
        ExprKind::Unary { op, operand } => {
            let scalar = const_eval_i64_with_params_env(operand, params);
            // §11.4.9: reduction operands are self-determined. Reduce before
            // narrowing to i64: high bits, narrow signed operands and literals
            // too wide for i64 must all retain their declared width. Do not
            // let the Value evaluator's unresolved-name default turn an
            // incomplete parameter binding into a resolved range.
            if matches!(
                op,
                UnaryOp::BitAnd
                    | UnaryOp::BitNand
                    | UnaryOp::BitOr
                    | UnaryOp::BitNor
                    | UnaryOp::BitXor
                    | UnaryOp::BitXnor
            ) {
                let empty = HashMap::default();
                match params {
                    Some(env) if scalar.is_some() || is_const_expr(operand, env) => {
                        let val = eval_const_expr_val_inner(
                            operand,
                            env,
                            &mut const_context::Types::default(),
                        );
                        if !val.is_real {
                            let reduced = match op {
                                UnaryOp::BitAnd => val.reduce_and(),
                                UnaryOp::BitNand => val.reduce_and().logic_not(),
                                UnaryOp::BitOr => val.reduce_or(),
                                UnaryOp::BitNor => val.reduce_or().logic_not(),
                                UnaryOp::BitXor => val.reduce_xor(),
                                _ => val.reduce_xor().logic_not(),
                            };
                            return reduced.to_index();
                        }
                    }
                    None if scalar.is_some() || is_const_expr(operand, &empty) => {
                        let val = eval_const_expr_val(operand, &empty);
                        if !val.is_real {
                            let reduced = match op {
                                UnaryOp::BitAnd => val.reduce_and(),
                                UnaryOp::BitNand => val.reduce_and().logic_not(),
                                UnaryOp::BitOr => val.reduce_or(),
                                UnaryOp::BitNor => val.reduce_or().logic_not(),
                                UnaryOp::BitXor => val.reduce_xor(),
                                _ => val.reduce_xor().logic_not(),
                            };
                            return reduced.to_index();
                        }
                    }
                    _ => {}
                }
            }
            let v = scalar?;
            match op {
                UnaryOp::Plus => Some(v),
                UnaryOp::Minus => Some(v.wrapping_neg()),
                UnaryOp::LogNot => Some(if v == 0 { 1 } else { 0 }),
                UnaryOp::BitNot => Some(!v),
                UnaryOp::BitAnd => Some(if v == -1 { 1 } else { 0 }), // reduction & on all-ones i64
                UnaryOp::BitNand => Some(if v == -1 { 0 } else { 1 }),
                UnaryOp::BitOr => Some(if v != 0 { 1 } else { 0 }),
                UnaryOp::BitNor => Some(if v != 0 { 0 } else { 1 }),
                UnaryOp::BitXor => Some((v.count_ones() & 1) as i64),
                UnaryOp::BitXnor => Some(((!v.count_ones()) & 1) as i64),
                _ => None,
            }
        }
        // LRM §11.4.11 conditional ?: — both branches optional to evaluate
        // depending on cond, but const-eval requires the chosen branch.
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => {
            let c = const_eval_i64_with_params_env(condition, params)?;
            if c != 0 {
                const_eval_i64_with_params_env(then_expr, params)
            } else {
                const_eval_i64_with_params_env(else_expr, params)
            }
        }
        ExprKind::Paren(e) => const_eval_i64_with_params_env(e, params),
        // §11.2.1, §11.4.13: `e inside {...}` over constant operands is a
        // constant expression. A singleton matches by equality and a
        // `[lo:hi]` range by `lo <= e <= hi`; an operand this evaluator
        // cannot fold (an unpacked array, `$`, an x/z literal) leaves the
        // whole expression unevaluated.
        ExprKind::Inside(bx_inside) => {let (e, ranges) = (&bx_inside.expr, &bx_inside.ranges);
            let v = const_eval_i64_with_params_env(e, params)?;
            let mut hit = false;
            for r in ranges {
                hit |= match &r.kind {
                    ExprKind::Range(lo, hi) => {
                        let lo = const_eval_i64_with_params_env(lo, params)?;
                        let hi = const_eval_i64_with_params_env(hi, params)?;
                        lo <= v && v <= hi
                    }
                    _ => const_eval_i64_with_params_env(r, params)? == v,
                };
            }
            Some(hit as i64)
        }
        // LRM §20.8 / §20.9 — constant integer system functions commonly used
        // in array bounds: $clog2, $unsigned, $signed are size-preserving;
        // $min/$max take two args. Real math reaches integer dimensions
        // through $rtoi, retaining each operand's packed width (§20.5).
        ExprKind::SystemCall(bx_system_call2) => { let (name, args) = (&bx_system_call2.name, &bx_system_call2.args); match name.as_str() {
            "$rtoi" if args.len() == 1 && const_fn_expr_supported(&args[0]) => {
                let empty = HashMap::default();
                match params {
                    Some(p) => eval_const_expr_val_inner(expr, p, &mut const_context::Types::default())
                        .to_i64(),
                    None => eval_const_expr_val(expr, &empty).to_i64(),
                }
            }
            "$clog2" => {
                let arg = args.first()?;
                // §6.20.2 (#1767): an identifier not present in `params` (such as
                // a sibling interface parameter `B` in `D = $clog2(B) + 2`) must
                // leave `$clog2` unresolved instead of silently evaluating as 0.
                if expr_has_unbound_ident(arg, params) {
                    return None;
                }
                let empty = HashMap::default();
                let value = match params {
                    Some(p) => eval_const_expr_val_env(arg, p),
                    None => eval_const_expr_val(arg, &empty),
                };
                if !value.has_xz() && !value.is_real {
                    Some(i64::from(value.clog2_unsigned()))
                } else {
                    let narrow = const_eval_i64_with_params_env(arg, params)?;
                    Some(if narrow <= 1 {
                        0
                    } else {
                        i64::from(64 - (narrow - 1).leading_zeros())
                    })
                }
            }
            "$unsigned" | "$signed" => {
                let arg = args.first()?;
                if expr_has_unbound_ident(arg, params) {
                    return None;
                }
                let empty = HashMap::default();
                let v = match params {
                    Some(p) => eval_const_expr_val_env(expr, p),
                    None => eval_const_expr_val(expr, &empty),
                };
                if v.is_real || v.has_xz() {
                    return None;
                }
                v.to_i64()
            }
            // §6.24.1 casts (`int'(e)`, `N'(e)`, `T'(e)`) — the value
            // evaluator applies the cast width as the operand's context. A
            // cast in a dimension (`logic [int'(A + B) - 1:0]`) left the range
            // unresolved.
            "$__xz_size_cast" | "$__xz_type_cast" | "$__xz_named_cast" | "$__xz_const_cast" => {
                let check_start = if matches!(name.as_str(), "$__xz_size_cast" | "$__xz_const_cast") { 0 } else { 1 };
                for arg in args.iter().skip(check_start) {
                    if expr_has_unbound_ident(arg, params) {
                        return None;
                    }
                }
                let empty = HashMap::default();
                let v = match params {
                    Some(p) => {
                        eval_const_expr_val_inner(expr, p, &mut const_context::Types::default())
                    }
                    None => eval_const_expr_val(expr, &empty),
                };
                if v.is_real || v.has_xz() {
                    return None;
                }
                v.to_i64()
            }
            // LRM §20.9 bit-introspection system functions.
            // `$countones(x)` — Hamming weight (count of 1 bits).
            // `$onehot(x)` — 1 iff exactly one bit set.
            // `$onehot0(x)` — 1 iff at most one bit set.
            // `$isunknown(x)` — 1 iff any bit is X or Z.
            // For const-eval we operate on the const-evaluated i64 value
            // (X/Z bits aren't preserved, so $isunknown is 0 here).
            "$countones" => {
                let v = const_eval_i64_with_params_env(args.first()?, params)?;
                Some((v as u64).count_ones() as i64)
            }
            "$onehot" => {
                let v = const_eval_i64_with_params_env(args.first()?, params)?;
                let v = v as u64;
                Some(if v != 0 && v & (v - 1) == 0 { 1 } else { 0 })
            }
            "$onehot0" => {
                let v = const_eval_i64_with_params_env(args.first()?, params)?;
                let v = v as u64;
                Some(if v == 0 || v & (v - 1) == 0 { 1 } else { 0 })
            }
            "$isunknown" => {
                // const_eval flattens X/Z to 0 — so const-eval always
                // returns 0 here. The runtime path is the correct
                // place to check x/z; this just keeps parameter
                // expressions like `parameter int K = $isunknown(N);`
                // from falling through to a generic 0.
                let _ = const_eval_i64_with_params_env(args.first()?, params)?;
                Some(0)
            }
            "$countbits" => {
                // `$countbits(x, ctl1[, ctl2 …])` — count bits matching
                // any of the control values (0/1/X/Z encoded as 2'b
                // const). For const-eval we only count 0/1 controls
                // since X/Z are stripped.
                let v = const_eval_i64_with_params_env(args.first()?, params)? as u64;
                let mut want_zero = false;
                let mut want_one = false;
                for ctl in &args[1..] {
                    if let Some(c) = const_eval_i64_with_params_env(ctl, params) {
                        match c {
                            0 => want_zero = true,
                            1 => want_one = true,
                            _ => {}
                        }
                    }
                }
                if !want_zero && !want_one {
                    return Some(0);
                }
                // Width of x: take the largest set bit + 1, capped at 64.
                let w = 64 - v.leading_zeros() as u64;
                let mut count = 0u32;
                if want_one {
                    count += v.count_ones();
                }
                if want_zero {
                    let mask = if w == 64 { u64::MAX } else { (1u64 << w) - 1 };
                    count += (!v & mask).count_ones();
                }
                Some(count as i64)
            }
            // LRM §20.7 — `$bits(x)` returns the bit width. We handle the
            // cases reachable without a typedef table: a parameter ident
            // (uses its Value width), a sized number literal (uses the
            // declared size), or an `$unsigned`/`$signed` wrapper.
            // `$bits(typedef_name)` requires typedef threading and falls
            // through to None — runtime path still resolves it.
            "$bits" => {
                let arg = args.first()?;
                let mut inner = arg;
                loop {
                    match &inner.kind {
                        ExprKind::SystemCall(bx_system_call3)
                            if matches!(
                                bx_system_call3.name.as_str(),
                                "$unsigned" | "$signed" | "$__xz_type_op"
                            ) && bx_system_call3.args.len() == 1 =>
                        {let (_name, a2) = (&bx_system_call3.name, &bx_system_call3.args);
                            inner = &a2[0];
                        }
                        ExprKind::Paren(p) => inner = p,
                        _ => break,
                    }
                }
                // §20.6.2, §7.2: a member of a declared variable, or a select of
                // one, has the width that its declared type gives it. The field
                // layouts below are kept by a variable's name alone, so theirs
                // may be that of another module's variable.
                // §20.6.2: an unpacked parameter element has its own
                // declared width, including a package-qualified element.
                if matches!(&inner.kind, ExprKind::Index { .. } | ExprKind::MemberAccess(_))
                    || matches!(&inner.kind, ExprKind::Ident(h) if h.path.len() > 1)
                {
                    if let Some(p) = params {
                        let mut keys = Vec::new();
                        const_index_base_keys(inner, Some(p), &mut keys);
                        if let Some(v) = keys.iter().find_map(|k| p.get(k)) {
                            return Some(v.width as i64);
                        }
                    }
                }
                if matches!(&inner.kind, ExprKind::MemberAccess(_))
                    && let Some(width) = decl_var_query("$bits", std::slice::from_ref(inner), params)
                {
                    return Some(width);
                }
                let declared = decl_member_bits(inner, params);
                match &inner.kind {
                    _ if declared.is_some() => declared,
                    // §6.16: a character of a `string` parameter is a `byte`.
                    ExprKind::Index { expr: base, .. }
                        if params.is_some_and(|p| names_string_param(base, p)) =>
                    {
                        Some(8)
                    }
                    // §7.4.5/§20.6.2: an element or slice of a declared
                    // variable (`pk[2]` of `logic [3:0][1:0] pk`) has the
                    // width of the dimensions its index selects leave.
                    ExprKind::Index { .. } | ExprKind::RangeSelect(_)
                        if decl_select_bits(inner, params).is_some() =>
                    {
                        decl_select_bits(inner, params)
                    }
                    ExprKind::Ident(bx_ident10) => { let hier = &**bx_ident10;
                        let name = hier.path.last().map(|s| s.name.name.as_str()).unwrap_or("");
                        // §20.6.2: a live local shadows a same-named constant.
                        live_query_width(hier)
                            .or_else(|| params.and_then(|p| p.get(name)).map(|v| v.width))
                            .map(i64::from)
                            // §20.6.2: a declared variable of this scope, sized
                            // from its declared type (every unpacked dimension
                            // included), then a typedef with unpacked dimensions.
                            .or_else(|| {
                                decl_var_query("$bits", std::slice::from_ref(inner), params)
                            })
                            .or_else(|| typedef_unpacked_bits(name, params))
                            // Then fall through to the thread-local typedef
                            // table (set by callers that have one available).
                            .or_else(|| {
                                let scoped = (hier.path.len() >= 2
                                    && hier.path[1..].iter().all(|s| s.scoped))
                                .then(|| {
                                    hier.path
                                        .iter()
                                        .map(|s| s.name.name.as_str())
                                        .collect::<Vec<_>>()
                                        .join("::")
                                });
                                TYPEDEFS_TLS.with(|td| {
                                    let b = td.borrow();
                                    let m = b.as_ref()?;
                                    scoped
                                        .as_deref()
                                        .and_then(|k| m.get(k).copied())
                                        .or_else(|| m.get(name).copied())
                                        .map(|w| w as i64)
                                })
                            })
                            // §20.6.2 over a BUILT-IN type. `$bits(int)` parses
                            // to a bare Ident (the operand is not a typedef and
                            // not a parameter), so both lookups above miss and
                            // the call answered 0 — a `localparam W = $bits(int)`
                            // used as a vector width then declared a degenerate
                            // vector.
                            .or_else(|| builtin_type_bits(name).map(i64::from))
                            // §20.7: the string container and void.
                            .or_else(|| match name {
                                "string" => Some(1024),
                                "void" => Some(0),
                                _ => None,
                            })
                    }
                    // §20.6.2, §8.25: `$bits(cls#(args)::td)` sizes the
                    // typedef under that specialization's constants.
                    ExprKind::MemberAccess(bx_member_access6)
                        if matches!(bx_member_access6.expr.kind, ExprKind::Specialization(_)) =>
                    {let (base, member) = (&bx_member_access6.expr, &bx_member_access6.member);
                        class_spec_typedef_bits(base, &member.name, params)
                    }
                    // §8.23: `$bits(pkg::cls::td)` — a `::`-chained scope
                    // NESTS member accesses; the one-level arm below only
                    // sees `pkg::td`. Resolve the FULL chain key against
                    // the typedef table (class-scope registration keys it);
                    // a miss falls through to the expression-width arms
                    // exactly as before.
                    ExprKind::MemberAccess(bx_member_access7)
                        if matches!(bx_member_access7.expr.kind, ExprKind::MemberAccess(_)) =>
                    {let _base = &bx_member_access7.expr;
                        member_access_chain_as_scopes(inner)
                            .and_then(|(scopes, leaf)| {
                                let mut key = String::new();
                                for l in &scopes {
                                    key.push_str(&l.name.name);
                                    key.push_str("::");
                                }
                                key.push_str(&leaf.name);
                                TYPEDEFS_TLS.with(|td| {
                                    td.borrow()
                                        .as_ref()
                                        .and_then(|m| m.get(&key).copied())
                                        .map(|w| w as i64)
                                })
                            })
                            .or_else(|| {
                                if let ExprKind::MemberAccess(bx_member_access8) = &inner.kind {let (base, member) = (&bx_member_access8.expr, &bx_member_access8.member);
                                    const_struct_field_in_base(base, &member.name)
                                        .map(|(_, w)| w as i64)
                                } else {
                                    None
                                }
                            })
                    }
                    // §7.2.2: `a[i].field.subfield` — the base is not a bare ident.
                    ExprKind::MemberAccess(bx_member_access9)
                        if !matches!(bx_member_access9.expr.kind, ExprKind::Ident(_)) =>
                    {let (base, member) = (&bx_member_access9.expr, &bx_member_access9.member);
                        const_struct_field_in_base(base, &member.name).map(|(_, w)| w as i64)
                    }
                    // §26.3 package- (or class-) scoped type: `$bits(pkg::t)`.
                    // `::` lowers to the SAME `MemberAccess` node as a struct
                    // member select, so accept the leaf name and let the typedef
                    // table arbitrate — a real type name hits it, a member select
                    // misses and yields None exactly as before. Without this the
                    // whole arm fell through to `_ => None`, so a port declared
                    // `[$bits(some_pkg::some_t)-1:0]` elaborated to ONE BIT and
                    // silently truncated the bus. A struct MEMBER select
                    // (`$bits(CDEF.b)`) answers from the base's registered
                    // field layout.
                    ExprKind::MemberAccess(bx_member_access10)
                        if matches!(bx_member_access10.expr.kind, ExprKind::Ident(_)) =>
                    {let (base, member) = (&bx_member_access10.expr, &bx_member_access10.member);
                        let from_layout =
                            const_struct_field_in_base(base, &member.name).map(|(_, w)| w as i64);
                        // §26.3: `P::T` must reach THAT package's typedef —
                        // the bare name is one global slot a same-named typedef
                        // in another package can own.
                        let scoped = if let ExprKind::Ident(bx_ident11) = &base.kind { let h = &**bx_ident11;
                            h.path
                                .last()
                                .map(|s| format!("{}::{}", s.name.name, member.name))
                        } else {
                            None
                        };
                        from_layout.or_else(|| {
                            TYPEDEFS_TLS.with(|td| {
                                let b = td.borrow();
                                let m = b.as_ref()?;
                                scoped
                                    .as_deref()
                                    .and_then(|k| m.get(k).copied())
                                    .or_else(|| m.get(member.name.as_str()).copied())
                                    .map(|w| w as i64)
                            })
                        })
                    }
                    ExprKind::Number(bx_number5)
                        if matches!(&**bx_number5, NumberLiteral::Integer { size: Some(_), .. })  => {let NumberLiteral::Integer {  size: Some(s), ..  } = &**bx_number5 else { unreachable!() };
                        Some(*s as i64)
                    }
                    ExprKind::Number(bx_number6) if matches!(&**bx_number6, NumberLiteral::Integer { size: None, .. })  => { let n = &**bx_number6; let NumberLiteral::Integer { size: None, .. } = &**bx_number6 else { unreachable!() };
                        Some(i64::from(number_literal_width(n)))
                    }
                    ExprKind::Number(bx_number7) if matches!(&**bx_number7, NumberLiteral::UnbasedUnsized(_))  => { let NumberLiteral::UnbasedUnsized(_) = &**bx_number7 else { unreachable!() }; Some(1) },
                    ExprKind::SystemCall(bx_system_call4) if is_cast_call(&bx_system_call4.name) => { let _cn = &bx_system_call4.name; params
                        .and_then(|p| const_cast_bits(inner, p))
                        .map(i64::from) },
                    // §20.6.2, §20.7: the array query and bit-size functions return `int`,
                    // so `[$bits($size(data))-1:0]` is a 32-bit vector, not one bit.
                    ExprKind::SystemCall(bx_system_call5)
                        if matches!(
                            bx_system_call5.name.as_str(),
                            "$size"
                                | "$left"
                                | "$right"
                                | "$high"
                                | "$low"
                                | "$increment"
                                | "$dimensions"
                                | "$unpacked_dimensions"
                                | "$bits"
                                | "$clog2"
                        ) =>
                    {let _cn = &bx_system_call5.name;
                        Some(32)
                    }
                    // §20.6.2/§11.6.1: an operator, conditional or call
                    // operand has its self-determined width.
                    ExprKind::Binary { .. } => params
                        .and_then(|p| const_self_width(inner, p))
                        .map(i64::from),
            ExprKind::Unary { .. } => params
                        .and_then(|p| const_self_width(inner, p))
                        .map(i64::from),
            ExprKind::Conditional { .. } => params
                        .and_then(|p| const_self_width(inner, p))
                        .map(i64::from),
            ExprKind::Call(_bx_call2) => params
                        .and_then(|p| const_self_width(inner, p))
                        .map(i64::from),
                    // §20.6.2 over an EXPRESSION operand: compute the
                    // self-determined width structurally. A port declared
                    // `[$bits({{A{1'b0}}, {(A*B){1'b0}}})-1:0]` elaborated to
                    // ONE BIT without this and silently truncated the bus.
                    ExprKind::Concatenation(_) => {
                        fn expr_bits<P: ParamLookup>(
                            e: &Expression,
                            params: Option<&P>,
                        ) -> Option<i64> {
                            match &e.kind {
                                ExprKind::Number(bx_number8) if matches!(&**bx_number8, NumberLiteral::Integer {
                                    size: Some(_s), ..
                                })  => { let NumberLiteral::Integer {
                                    size: Some(s), ..
                                } = &**bx_number8 else { unreachable!() }; Some(*s as i64) },
                                ExprKind::Number(bx_number9) if matches!(&**bx_number9, NumberLiteral::Integer { size: None, .. })  => { let n = &**bx_number9; let NumberLiteral::Integer { size: None, .. } = &**bx_number9 else { unreachable!() };
                                    Some(number_literal_width(n) as i64)
                                }
                                ExprKind::Number(bx_number10) if matches!(&**bx_number10, NumberLiteral::UnbasedUnsized(_))  => { let NumberLiteral::UnbasedUnsized(_) = &**bx_number10 else { unreachable!() }; Some(1) },
                                ExprKind::Paren(i) => expr_bits(i, params),
                                ExprKind::Concatenation(parts) => {
                                    let mut t = 0i64;
                                    for p in parts {
                                        t = t.checked_add(expr_bits(p, params)?)?;
                                    }
                                    Some(t)
                                }
                                ExprKind::Replication(repl) => {
                                    let c = const_eval_i64_with_params_env(&repl.count, params)?;
                                    if c < 0 {
                                        return None;
                                    }
                                    let mut t = 0i64;
                                    for p in &repl.exprs {
                                        t = t.checked_add(expr_bits(p, params)?)?;
                                    }
                                    t.checked_mul(c)
                                }
                                ExprKind::Ident(bx_ident12) => { let hier = &**bx_ident12;
                                    let n = hier
                                        .path
                                        .last()
                                        .map(|s| s.name.name.as_str())
                                        .unwrap_or("");
                                    // §26.3: prefer the qualified `P::T` key —
                                    // the bare name is a single global slot a
                                    // same-named typedef elsewhere can own.
                                    let scoped = (hier.path.len() >= 2).then(|| {
                                        format!(
                                            "{}::{}",
                                            hier.path[hier.path.len() - 2].name.name,
                                            n
                                        )
                                    });
                                    live_query_width(hier)
                                        .or_else(|| params.and_then(|m| m.get(n)).map(|v| v.width))
                                        .map(i64::from)
                                        .or_else(|| {
                                            TYPEDEFS_TLS.with(|td| {
                                                let b = td.borrow();
                                                let m = b.as_ref()?;
                                                scoped
                                                    .as_deref()
                                                    .and_then(|k| m.get(k).copied())
                                                    .or_else(|| m.get(n).copied())
                                                    .map(|w| w as i64)
                                            })
                                        })
                                        // A signal (`{sig, arr[1]}`): its
                                        // declared width, as `$bits(sig)`.
                                        .or_else(|| {
                                            params
                                                .and_then(|p| const_self_width(e, p))
                                                .map(i64::from)
                                        })
                                }
                                // A cast, operator, conditional or call inside
                                // the concatenation (`{q_t'(1), 2'b0}`).
                                _ => params.and_then(|p| const_self_width(e, p)).map(i64::from),
                            }
                        }
                        expr_bits(inner, params)
                     },
            ExprKind::Replication(_bx_replication1) => {
                        fn expr_bits<P: ParamLookup>(
                            e: &Expression,
                            params: Option<&P>,
                        ) -> Option<i64> {
                            match &e.kind {
                                ExprKind::Number(bx_number11) if matches!(&**bx_number11, NumberLiteral::Integer {
                                    size: Some(_s), ..
                                })  => { let NumberLiteral::Integer {
                                    size: Some(s), ..
                                } = &**bx_number11 else { unreachable!() }; Some(*s as i64) },
                                ExprKind::Number(bx_number12) if matches!(&**bx_number12, NumberLiteral::Integer { size: None, .. })  => { let n = &**bx_number12; let NumberLiteral::Integer { size: None, .. } = &**bx_number12 else { unreachable!() };
                                    Some(number_literal_width(n) as i64)
                                }
                                ExprKind::Number(bx_number13) if matches!(&**bx_number13, NumberLiteral::UnbasedUnsized(_))  => { let NumberLiteral::UnbasedUnsized(_) = &**bx_number13 else { unreachable!() }; Some(1) },
                                ExprKind::Paren(i) => expr_bits(i, params),
                                ExprKind::Concatenation(parts) => {
                                    let mut t = 0i64;
                                    for p in parts {
                                        t = t.checked_add(expr_bits(p, params)?)?;
                                    }
                                    Some(t)
                                }
                                ExprKind::Replication(repl) => {
                                    let c = const_eval_i64_with_params_env(&repl.count, params)?;
                                    if c < 0 {
                                        return None;
                                    }
                                    let mut t = 0i64;
                                    for p in &repl.exprs {
                                        t = t.checked_add(expr_bits(p, params)?)?;
                                    }
                                    t.checked_mul(c)
                                }
                                ExprKind::Ident(bx_ident13) => { let hier = &**bx_ident13;
                                    let n = hier
                                        .path
                                        .last()
                                        .map(|s| s.name.name.as_str())
                                        .unwrap_or("");
                                    // §26.3: prefer the qualified `P::T` key —
                                    // the bare name is a single global slot a
                                    // same-named typedef elsewhere can own.
                                    let scoped = (hier.path.len() >= 2).then(|| {
                                        format!(
                                            "{}::{}",
                                            hier.path[hier.path.len() - 2].name.name,
                                            n
                                        )
                                    });
                                    live_query_width(hier)
                                        .or_else(|| params.and_then(|m| m.get(n)).map(|v| v.width))
                                        .map(i64::from)
                                        .or_else(|| {
                                            TYPEDEFS_TLS.with(|td| {
                                                let b = td.borrow();
                                                let m = b.as_ref()?;
                                                scoped
                                                    .as_deref()
                                                    .and_then(|k| m.get(k).copied())
                                                    .or_else(|| m.get(n).copied())
                                                    .map(|w| w as i64)
                                            })
                                        })
                                        // A signal (`{sig, arr[1]}`): its
                                        // declared width, as `$bits(sig)`.
                                        .or_else(|| {
                                            params
                                                .and_then(|p| const_self_width(e, p))
                                                .map(i64::from)
                                        })
                                }
                                // A cast, operator, conditional or call inside
                                // the concatenation (`{q_t'(1), 2'b0}`).
                                _ => params.and_then(|p| const_self_width(e, p)).map(i64::from),
                            }
                        }
                        expr_bits(inner, params)
                     },
            ExprKind::Paren(_) => {
                        fn expr_bits<P: ParamLookup>(
                            e: &Expression,
                            params: Option<&P>,
                        ) -> Option<i64> {
                            match &e.kind {
                                ExprKind::Number(bx_number14) if matches!(&**bx_number14, NumberLiteral::Integer {
                                    size: Some(_s), ..
                                })  => { let NumberLiteral::Integer {
                                    size: Some(s), ..
                                } = &**bx_number14 else { unreachable!() }; Some(*s as i64) },
                                ExprKind::Number(bx_number15) if matches!(&**bx_number15, NumberLiteral::Integer { size: None, .. })  => { let n = &**bx_number15; let NumberLiteral::Integer { size: None, .. } = &**bx_number15 else { unreachable!() };
                                    Some(number_literal_width(n) as i64)
                                }
                                ExprKind::Number(bx_number16) if matches!(&**bx_number16, NumberLiteral::UnbasedUnsized(_))  => { let NumberLiteral::UnbasedUnsized(_) = &**bx_number16 else { unreachable!() }; Some(1) },
                                ExprKind::Paren(i) => expr_bits(i, params),
                                ExprKind::Concatenation(parts) => {
                                    let mut t = 0i64;
                                    for p in parts {
                                        t = t.checked_add(expr_bits(p, params)?)?;
                                    }
                                    Some(t)
                                }
                                ExprKind::Replication(repl) => {
                                    let c = const_eval_i64_with_params_env(&repl.count, params)?;
                                    if c < 0 {
                                        return None;
                                    }
                                    let mut t = 0i64;
                                    for p in &repl.exprs {
                                        t = t.checked_add(expr_bits(p, params)?)?;
                                    }
                                    t.checked_mul(c)
                                }
                                ExprKind::Ident(bx_ident14) => { let hier = &**bx_ident14;
                                    let n = hier
                                        .path
                                        .last()
                                        .map(|s| s.name.name.as_str())
                                        .unwrap_or("");
                                    // §26.3: prefer the qualified `P::T` key —
                                    // the bare name is a single global slot a
                                    // same-named typedef elsewhere can own.
                                    let scoped = (hier.path.len() >= 2).then(|| {
                                        format!(
                                            "{}::{}",
                                            hier.path[hier.path.len() - 2].name.name,
                                            n
                                        )
                                    });
                                    live_query_width(hier)
                                        .or_else(|| params.and_then(|m| m.get(n)).map(|v| v.width))
                                        .map(i64::from)
                                        .or_else(|| {
                                            TYPEDEFS_TLS.with(|td| {
                                                let b = td.borrow();
                                                let m = b.as_ref()?;
                                                scoped
                                                    .as_deref()
                                                    .and_then(|k| m.get(k).copied())
                                                    .or_else(|| m.get(n).copied())
                                                    .map(|w| w as i64)
                                            })
                                        })
                                        // A signal (`{sig, arr[1]}`): its
                                        // declared width, as `$bits(sig)`.
                                        .or_else(|| {
                                            params
                                                .and_then(|p| const_self_width(e, p))
                                                .map(i64::from)
                                        })
                                }
                                // A cast, operator, conditional or call inside
                                // the concatenation (`{q_t'(1), 2'b0}`).
                                _ => params.and_then(|p| const_self_width(e, p)).map(i64::from),
                            }
                        }
                        expr_bits(inner, params)
                    }
                    // §20.6.2 `$bits(<data_type>)`. `logic [0:0][1:0][1:0]`
                    // parses to a TypeLiteral (a data-type KEYWORD starts it),
                    // but nothing evaluated that node, so the whole call fell
                    // through to None and the enclosing localparam became 0 —
                    // `logic [VLD_W-1:0]` then declared a degenerate vector and
                    // half the bits silently vanished.
                    ExprKind::TypeLiteral(dt) => {
                        typedefs_snapshot(|td| Some(resolve_type_width_env(dt, params, td) as i64))
                    }
                    // §20.6.2 over a TYPEDEF with packed dimensions —
                    // `$bits(pkg::t [0:0][1:0])`. A scoped type name is not a
                    // data-type keyword, so the parser cannot take the
                    // TypeLiteral path and produces a RangeSelect chain over a
                    // MemberAccess instead. Evaluated as an expression that is
                    // a 2-bit part-select; it is really the typedef's width
                    // times every dimension. Getting 2 instead of 292 truncated
                    // a flattened pipeline stage to two bits.
                    ExprKind::RangeSelect(_bx_range_select1) => {
                        let mut dims: Vec<(i64, i64)> = Vec::new();
                        let mut cur: &Expression = inner;
                        while let ExprKind::RangeSelect(bx_range_select2) = &cur.kind
                        {let (expr, kind, left, right) = (&bx_range_select2.expr, &bx_range_select2.kind, &bx_range_select2.left, &bx_range_select2.right);
                            if !matches!(kind, crate::ast::expr::RangeKind::Constant) {
                                return None;
                            }
                            let l = const_eval_i64_with_params_env(left, params)?;
                            let r = const_eval_i64_with_params_env(right, params)?;
                            dims.push((l, r));
                            cur = expr.as_ref();
                        }
                        // The base must name a TYPE, not a signal — a signal
                        // part-select keeps its existing meaning.
                        let tname = match &cur.kind {
                            ExprKind::MemberAccess(bx_member_access11) => { let member = &bx_member_access11.member; member.name.clone() },
                            ExprKind::Ident(bx_ident15) => { let h = &**bx_ident15; h
                                .path
                                .last()
                                .map(|s| s.name.name.clone())
                                .unwrap_or_default() },
                            _ => return None,
                        };
                        let base_w = TYPEDEFS_TLS
                            .with(|td| td.borrow().as_ref().and_then(|m| m.get(&tname).copied()))?
                            as i64;
                        let mut total = base_w;
                        for (l, r) in dims {
                            total = total.checked_mul((l - r).abs() + 1)?;
                        }
                        Some(total)
                    }
                    _ => None,
                }
            }
            // LRM §20.7 array-introspection system functions over an array
            // name: each consults ARRAYS_TLS for `(lo, hi)` and returns
            // the appropriate bound. Falls through to None when the
            // table is empty or the name is not registered.
            "$size"
            | "$left"
            | "$right"
            | "$high"
            | "$low"
            | "$increment"
            | "$dimensions"
            | "$unpacked_dimensions" => {
                let raw_arg = args.first()?;
                let arg = decl_shapes::unwrap_type_op_expr(raw_arg);
                // §20.7: a declared fixed-size variable answers from its
                // declared type — every dimension, in declared order.
                if let Some(d_expr) = args.get(1)
                    && !matches!(name.as_str(), "$dimensions" | "$unpacked_dimensions")
                {
                    let d = const_eval_i64_with_params_env(d_expr, params)?;
                    if d < 1 {
                        return None;
                    }
                }
                if let Some(res) = decl_var_query_dim(
                    name,
                    arg,
                    if matches!(name.as_str(), "$dimensions" | "$unpacked_dimensions") {
                        1
                    } else {
                        match args.get(1) {
                            Some(d) => const_eval_i64_with_params_env(d, params)?,
                            None => 1,
                        }
                    },
                    params,
                ) {
                    return res;
                }
                if let ExprKind::TypeLiteral(dt) = &arg.kind {
                    return type_literal_query(name, dt, args, params);
                }
                let arr_name = match &arg.kind {
                    ExprKind::Ident(bx_ident16) => { let hier = &**bx_ident16; hier.path.last().map(|s| s.name.name.clone())? },
                    _ => return None,
                };
                let dim = if matches!(name.as_str(), "$dimensions" | "$unpacked_dimensions") {
                    1
                } else {
                    match args.get(1) {
                        Some(d) => {
                            let dv = const_eval_i64_with_params_env(d, params)?;
                            if dv < 1 {
                                return None;
                            }
                            dv as usize
                        }
                        None => 1,
                    }
                };
                ARRAYS_TLS
                    .with(|ar| ar.borrow().as_ref().and_then(|m| m.get(&arr_name).copied()))
                    .and_then(|(lo, hi, _ndim)| {
                        Some(match name.as_str() {
                            "$size" if dim == 1 => hi - lo + 1,
                            "$left" if dim == 1 => lo,
                            "$right" if dim == 1 => hi,
                            "$high" if dim == 1 => hi.max(lo),
                            "$low" if dim == 1 => lo.min(hi),
                            "$dimensions" => 1,
                            _ => return None,
                        })
                    })
                    .or_else(|| {
                        let q = TYPEDEFS_TLS.with(|td| {
                            TYPEDEF_SHAPES_TLS.with(|sh| {
                                let sh = sh.borrow();
                                type_query_dims_by_name(
                                    &arr_name,
                                    params,
                                    td.borrow().as_ref(),
                                    Some(&sh.0),
                                    Some(&sh.1),
                                )
                            })
                        })?;
                        if q.dims.is_empty()
                            && !q.is_string
                            && matches!(name.as_str(), "$dimensions" | "$unpacked_dimensions")
                        {
                            return None;
                        }
                        type_query_bound(name, &q, dim)
                    })
            }
            _ => None,
        } },
        // Packed-array element select / struct member select in an integer
        // const context — e.g. a dimension `[all_cfgs_gp[idx].icache_sets-1:0]`
        // or `[proc_param_lp.field-1:0]`. Delegate to the full value evaluator
        // (which carries the array-elem / struct-layout / package-param TLS
        // context) and reduce to i64. Without this, such a dimension underflows
        // to ~u32::MAX (black-parrot config widths used directly in a range).
        // (`Index` moved to the dedicated arm above, which tries the
        // unpacked-array element env keys first.)
        // §26.3, §6.20.2: a signed value keeps its sign (`pk::LO` of -1 is
        // -1, not 4294967295).
        ExprKind::MemberAccess(_bx_member_access12) => {
            let p = params?;
            eval_const_expr_val_inner(expr, p, &mut const_context::Types::default()).to_i64()
        }
        // §11.5.1: a part-select of a parameter (`logic [C[9:7]:0] v`). With
        // no arm here a dimension bounded by it evaluated nothing, and the
        // variable was declared one bit wide. Only a base that names a
        // parameter is sliced; anything else stays unresolved.
        ExprKind::RangeSelect(bx_range_select3)
            if matches!(
                &bx_range_select3.expr.kind,
                ExprKind::Ident(_) | ExprKind::MemberAccess(_)
            ) && const_parameter_path(&bx_range_select3.expr, params)
                .is_some_and(|k| params.is_some_and(|p| p.get(&k).is_some())) =>
        {let _base = &bx_range_select3.expr;
            let p = params?;
            eval_const_expr_val_inner(expr, p, &mut const_context::Types::default()).to_i64()
        }
        // The same of a body parameter's value (`body_const_params`).
        ExprKind::RangeSelect { .. } if selects_constant(expr, params) => {
            constant_value(expr, params).to_i64()
        }
        // §11.4.12: a constant concatenation or replication, such as the
        // `{Width{1'b1}}` bound of a covergroup bin range.
        ExprKind::Concatenation(_) => {
            const_concat_bits(expr, params).and_then(|(v, w)| (w > 0).then_some(v as i64))
         },
            ExprKind::Replication(_bx_replication2) => {
            const_concat_bits(expr, params).and_then(|(v, w)| (w > 0).then_some(v as i64))
         }
        ExprKind::WithClause { .. } => {
            params.and_then(|p| const_method_value(expr, p)).and_then(|v| v.to_i64())
        }
        // §13.4.3: a user sizing function called directly in a dimension.
        // Interpret its REAL body (FUNCS_TLS) — the name-based ceil-log2
        // fallback below only fires when the declaration isn't visible, and
        // silently assumes $clog2 semantics (wrong for floor-log2 variants).
        ExprKind::Call(bx_call3) => {let (func, args) = (&bx_call3.func, &bx_call3.args);
            if let Some(v) = const_eval_user_call(expr, params) {
                return v.to_i64();
            }
            let fname = match &func.kind {
                ExprKind::Ident(bx_ident17) => { let h = &**bx_ident17; h.path.last().map(|s| s.name.name.as_str())? },
                ExprKind::MemberAccess(bx_member_access13) => { let member = &bx_member_access13.member; member.name.as_str() },
                _ => return None,
            };
            // Name-based ceil-log2 fallback (HardFloat `clog2` == $clog2).
            if fname == "clog2" {
                let n = const_eval_i64_with_params_env(args.first()?, params)? as u64;
                return Some(ceil_log2(n) as i64);
            }
            None
        }
        _ => None,
    }
}

/// Const-evaluate `expr` against a plain parameter table (`None` = empty).
/// The generic core [`const_eval_i64_with_params_env`] additionally accepts a
/// [`ParamLookup`] overlay for constant-function bodies.
pub fn const_eval_i64_with_params(
    expr: &Expression,
    params: Option<&HashMap<String, Value>>,
) -> Option<i64> {
    const_eval_i64_with_params_env(expr, params)
}

/// Is `e` a select of a parenthesized constant (`body_const_params` writes
/// `(5)[1:0]` for `N[1:0]`)?
fn selects_constant<P: ParamLookup>(e: &Expression, params: Option<&P>) -> bool {
    let mut root = match &e.kind {
        ExprKind::Index { expr, .. } => expr,
        ExprKind::RangeSelect(sel) => &sel.expr,
        _ => return false,
    };
    while let ExprKind::Index { expr, .. } = &root.kind {
        root = expr;
    }
    matches!(root.kind, ExprKind::Paren(_)) && !expr_has_unbound_ident(e, params)
}

/// Is `e` a cast of a constant to a size or to a type that is written out?
fn is_constant_cast<P: ParamLookup>(e: &Expression, params: Option<&P>) -> bool {
    matches!(&e.kind, ExprKind::SystemCall(call)
        if matches!(call.name.as_str(), "$__xz_size_cast" | "$__xz_type_cast")
            && !call.args.iter().any(|a| expr_has_unbound_ident(a, params)))
}

fn constant_value<P: ParamLookup>(e: &Expression, params: Option<&P>) -> Value {
    match params {
        Some(p) => eval_const_expr_val_inner(e, p, &mut const_context::Types::default()),
        None => eval_const_expr_val(e, &HashMap::default()),
    }
}

/// Value and width of a constant concatenation operand (§11.4.12), when
/// every operand is a sized literal, a parameter, or a nested concatenation
/// or replication, and the whole fits in 64 bits. A zero replication has
/// width 0 (§11.4.12.1); 65 copies of a nonzero width are already too wide.
fn const_concat_bits<P: ParamLookup>(
    e: &Expression,
    params: Option<&P>,
) -> Option<(u64, u32)> {
    let mask = |v: u64, w: u32| if w >= 64 { v } else { v & ((1u64 << w) - 1) };
    let (v, w) = match &e.kind {
        ExprKind::Paren(x) => return const_concat_bits(x, params),
        ExprKind::Number(bx_number17)
            if matches!(&**bx_number17, NumberLiteral::Integer { size: Some(_), .. })  => {let NumberLiteral::Integer {  size: Some(s), ..  } = &**bx_number17 else { unreachable!() };
            let empty = HashMap::default();
            let lit = match params {
                Some(p) => eval_const_expr_val_inner(e, p, &mut const_context::Types::default()),
                None => eval_const_expr_val(e, &empty),
            };
            (lit.to_u64().filter(|_| !lit.has_xz())?, *s)
        }
        ExprKind::Ident(bx_ident18) if (&**bx_ident18).path.len() == 1 && (&**bx_ident18).path[0].selects.is_empty() => { let h = &**bx_ident18;
            let p = params?.get(&h.path[0].name.name)?;
            if p.has_xz() || p.is_real {
                return None;
            }
            (p.to_u64()?, p.width)
        }
        ExprKind::Concatenation(parts) => {
            let (mut v, mut w) = (0u64, 0u32);
            for part in parts {
                let (pv, pw) = const_concat_bits(part, params)?;
                w = w.checked_add(pw).filter(|&w| w <= 64)?;
                v = v.checked_shl(pw).unwrap_or(0) | pv;
            }
            (v, w)
        }
        ExprKind::Replication(bx_replication3) => {let (count, exprs) = (&bx_replication3.count, &bx_replication3.exprs);
            let n = u32::try_from(const_eval_i64_with_params_env(count, params)?).ok()?;
            let mut inner = Vec::with_capacity(exprs.len());
            for x in exprs {
                inner.push(const_concat_bits(x, params)?);
            }
            let (mut v, mut w) = (0u64, 0u32);
            for _ in 0..n.min(65) {
                for &(pv, pw) in &inner {
                    w = w.checked_add(pw).filter(|&w| w <= 64)?;
                    v = v.checked_shl(pw).unwrap_or(0) | pv;
                }
            }
            (v, w)
        }
        ExprKind::SystemCall(call) if matches!(call.name.as_str(), "$clog2" | "$bits") => {
            (const_eval_i64_with_params_env(e, params)? as u64, 32)
        }
        _ if is_constant_cast(e, params) || selects_constant(e, params) => {
            let v = constant_value(e, params);
            (v.to_u64().filter(|_| !v.has_xz() && !v.is_real)?, v.width)
        }
        _ => return None,
    };
    (w <= 64).then(|| (mask(v, w), w))
}
