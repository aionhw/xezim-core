use super::*;

/// Whether `expr` holds a typed pattern (`word_t'{...}`, §10.9), whose value
/// needs the typedef tables.
pub(super) fn expr_has_typed_pattern(expr: &Expression) -> bool {
    let mut found = false;
    for_each_sub_expr(expr, &mut |e| {
        found |= matches!(e.kind, ExprKind::TypedPattern { .. });
    });
    found
}

pub(super) fn expr_has_call(expr: &Expression) -> bool {
    use crate::ast::expr::ExprKind;
    match &expr.kind {
        ExprKind::Call(_bx_call) => { true },
        // LRM §20.7 array-introspection system funcs over an array
        // identifier need the runtime path: elaboration's const-eval may
        // not yet have the array registered when the parameter init is
        // walked (order-dependent). Deferring guarantees `elab.arrays`
        // is fully populated and the runtime $size/$left/etc handler
        // resolves correctly.
        // …but a TYPE operand (`$size(int)`, `$left(my_vec_t)`) needs no array
        // table at all, so deferring it only left the parameter 0 for the rest
        // of elaboration — long enough for every `logic [W-1:0]` sized from it
        // to come out as `[-1:0]`, i.e. two bits.
        // A DECLARED fixed-size variable of the scope being elaborated is
        // answered from its declared type (§20.7), so it need not wait either.
        ExprKind::SystemCall(bx_system_call)
            if matches!(
                bx_system_call.name.as_str(),
                "$size"
                    | "$left"
                    | "$right"
                    | "$high"
                    | "$low"
                    | "$dimensions"
                    | "$unpacked_dimensions"
                    | "$increment"
            ) =>
        {let (_name, args) = (&bx_system_call.name, &bx_system_call.args);
            !args
                .first()
                .is_some_and(|a| array_query_operand_is_type(a) || is_decl_shape_operand(a))
        }
        ExprKind::Binary { left, right, .. } => expr_has_call(left) || expr_has_call(right),
        ExprKind::Unary { operand, .. } => expr_has_call(operand),
        ExprKind::Paren(e) => expr_has_call(e),
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => expr_has_call(condition) || expr_has_call(then_expr) || expr_has_call(else_expr),
        // #341, §11.5.1 / §7.2.1: a call under a select or an aggregate is
        // still a call. Missing these arms made `f()[3:0]` / `f().field`
        // look call-free, so the constant-function substitution never ran
        // and the parameter was stored as a deferred zero.
        ExprKind::RangeSelect(bx_range_select) => {let (expr, left, right) = (&bx_range_select.expr, &bx_range_select.left, &bx_range_select.right);
            expr_has_call(expr) || expr_has_call(left) || expr_has_call(right)
        }
        ExprKind::Index { expr, index } => expr_has_call(expr) || expr_has_call(index),
        ExprKind::MemberAccess(bx_member_access) => { let expr = &bx_member_access.expr; expr_has_call(expr) },
        ExprKind::AssignmentPattern(items) => items.iter().any(|item| expr_has_call(item.expr())),
        ExprKind::TypedPattern { pattern, .. } => expr_has_call(pattern),
        ExprKind::Concatenation(items) => items.iter().any(expr_has_call),
        ExprKind::Replication(bx_replication) => {let (count, exprs) = (&bx_replication.count, &bx_replication.exprs);
            expr_has_call(count) || exprs.iter().any(expr_has_call)
        }
        _ => false,
    }
}

/// §20.7: does this array-query operand name a TYPE (a built-in keyword or a
/// registered typedef) rather than an array? Such a query is answerable from
/// the type alone, so it need not wait for `elab.arrays`. A name the array
/// table already knows stays an array — a variable never shares its scope with
/// a type of the same name, so only a cross-module coincidence could collide.
fn array_query_operand_is_type(arg: &Expression) -> bool {
    use crate::ast::expr::ExprKind;
    let mut arg = arg;
    while let ExprKind::SystemCall(bx_system_call1) = &arg.kind
        && bx_system_call1.name == "$__xz_type_op"
        && let Some(inner) = bx_system_call1.args.first()
    {let (_name, _args) = (&bx_system_call1.name, &bx_system_call1.args);
        arg = inner;
    }
    let name = match &arg.kind {
        ExprKind::TypeLiteral(_) => return true,
        ExprKind::Ident(bx_ident) => { let h = &**bx_ident; match h.path.last() {
            Some(seg) if seg.selects.is_empty() => seg.name.name.as_str(),
            _ => return false,
        } },
        _ => return false,
    };
    if is_builtin_type_keyword(name) {
        return true;
    }
    if ARRAYS_TLS.with(|ar| ar.borrow().as_ref().is_some_and(|m| m.contains_key(name))) {
        return false;
    }
    TYPEDEFS_TLS.with(|td| td.borrow().as_ref().is_some_and(|m| m.contains_key(name)))
}

/// A constant `Value` as a literal expression (sized, with x/z digits), for
/// substituting an elaboration-time constant into another scope's expression.
pub(super) fn const_value_literal(v: &Value, span: Span) -> Option<Expression> {
    if v.is_real {
        return Some(Expression::new(
            ExprKind::Number(Box::new(NumberLiteral::Real(v.to_f64()))),
            span,
        ));
    }
    if v.width == 0 {
        return None;
    }
    Some(Expression::new(
        ExprKind::Number(Box::new(NumberLiteral::Integer {
            size: Some(v.width),
            signed: v.is_signed,
            base: crate::ast::expr::NumberBase::Binary,
            value: v.to_bin(),
            cached_val: crate::ast::cache::LiteralCache::new(None),
        })),
        span,
    ))
}

pub(super) fn is_const_expr<P: ParamLookup>(expr: &Expression, params: &P) -> bool {
    match &expr.kind {
        ExprKind::Number(_) | ExprKind::StringLiteral(_) => true,
        ExprKind::Ident(bx_ident1) => { let hier = &**bx_ident1;
            // §11.2.1: a select on a constant is constant only when its index
            // is too. Rewritten generate conditions store indices directly on
            // path segments instead of passing through the Index arm below.
            if !hier.path.iter().flat_map(|s| &s.selects).all(|s| is_const_expr(s, params)) {
                return false;
            }
            let last = hier.path.last().map(|s| s.name.name.as_str()).unwrap_or("");
            // Const if the leaf is a param/enum const (`X`, `pkg::C`), or — for a
            // hierarchical `pt.FIELD` — the BASE is a const struct param.
            let base = hier
                .path
                .first()
                .map(|s| s.name.name.as_str())
                .unwrap_or("");
            params.contains_key(last)
                || (hier.path.len() > 1 && params.contains_key(base))
                // §26.3: `p::Info[k].variant` reaches here folded into the
                // path `p.Info[k].variant` (generate bodies are rewritten
                // that way); the package parameter is under `p::Info`.
                || (hier.root.is_none()
                    && hier.path.first().is_some_and(|s| s.selects.is_empty())
                    && hier.path.get(1).is_some_and(|second| {
                        params.contains_key(&format!("{base}::{}", second.name.name))
                    }))
        }
        ExprKind::Unary { operand, .. } => is_const_expr(operand, params),
        ExprKind::Binary { left, right, .. } => {
            is_const_expr(left, params) && is_const_expr(right, params)
        }
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => {
            is_const_expr(condition, params)
                && is_const_expr(then_expr, params)
                && is_const_expr(else_expr, params)
        }
        ExprKind::Concatenation(parts) => parts.iter().all(|p| is_const_expr(p, params)),
        ExprKind::Paren(inner) => is_const_expr(inner, params),
        // §11.2.1, §11.4.13: `inside` over constant operands.
        ExprKind::Inside(bx_inside) => {let (expr, ranges) = (&bx_inside.expr, &bx_inside.ranges);
            is_const_expr(expr, params) && ranges.iter().all(|r| is_const_expr(r, params))
        }
        ExprKind::Range(lo, hi) => is_const_expr(lo, params) && is_const_expr(hi, params),
        // Struct member / packed-array element select on a constant base — e.g.
        // a generate-if on a config-struct parameter field `CVA6Cfg.RVF` (ariane)
        // or `all_cfgs_gp[idx]`. eval_const_expr_val resolves these via the
        // struct-layout / elem-width TLS context (see the Index/MemberAccess arms).
        ExprKind::MemberAccess(bx_member_access1) => {let (expr, member) = (&bx_member_access1.expr, &bx_member_access1.member);
            // `s.field` (const struct base) OR `pkg::CONST` (the scoped member is
            // an imported package constant / enum value, resolved by bare name).
            is_const_expr(expr, params)
                || params.contains_key(&member.name)
                // §26.3, §6.20: a package parameter named with its package
                // (`p::Info`, then `p::Info[k].variant`) is a constant
                // whether or not this scope imports it; its value is under
                // the scoped key.
                || matches!(&expr.kind, ExprKind::Ident(h)
                    if h.root.is_none()
                        && h.path.len() == 1
                        && h.path[0].selects.is_empty()
                        && params.contains_key(&format!("{}::{}", h.path[0].name.name, member.name)))
                // §8.23: a class-scoped constant (`cls::N`, `cls#(4)::N`).
                || class_scoped_const(expr, &member.name, params).is_some()
        }
        ExprKind::Index { expr, index } => {
            is_const_expr(expr, params) && is_const_expr(index, params)
        }
        // §11.2.1: a constant part-select can itself be an index.
        ExprKind::RangeSelect(bx_range_select1) => {let (expr, left, right) = (&bx_range_select1.expr, &bx_range_select1.left, &bx_range_select1.right);
            is_const_expr(expr, params) && is_const_expr(left, params) && is_const_expr(right, params)
        }
        // §20.6.2 / §20.7: `$bits` and the array queries are constant over a
        // fixed-size TYPE or a declared fixed-size VARIABLE — the operand
        // itself need not be constant, only its declared type
        // (`if ($size(fx) - 5 < 0)`, §27.5). Any further argument (the
        // dimension number) must be.
        ExprKind::SystemCall(bx_system_call2)
            if matches!(
                bx_system_call2.name.as_str(),
                "$bits"
                    | "$size"
                    | "$left"
                    | "$right"
                    | "$high"
                    | "$low"
                    | "$dimensions"
                    | "$unpacked_dimensions"
                    | "$increment"
            ) && bx_system_call2.args.first().is_some_and(|a| {
                array_query_operand_is_type(a)
                    || is_decl_shape_operand(a)
                    || (bx_system_call2.name == "$bits"
                        && decl_member_bits(a, Some(params)).is_some())
            }) =>
        {
            let (_name, args) = (&bx_system_call2.name, &bx_system_call2.args);
            args[1..].iter().all(|a| is_const_expr(a, params))
        }
        // §6.23: `type(expr_or_type)` is always a constant expression.
        ExprKind::SystemCall(bx_system_call3) if bx_system_call3.name == "$__xz_type_op" => { let _name = &bx_system_call3.name; true },
        // §6.24.1: a cast to a type (`int'(e)`, `T'(e)`, `pkg::T'(e)`) is
        // constant when its operand is; the target is a type, not a value.
        ExprKind::SystemCall(bx_system_call4)
            if (bx_system_call4.name == "$__xz_type_cast" || bx_system_call4.name == "$__xz_named_cast")
                && bx_system_call4.args.len() == 2
                && cast_target_is_type(&bx_system_call4.args[0]) =>
        {let (_name, args) = (&bx_system_call4.name, &bx_system_call4.args);
            is_const_expr(&args[1], params)
        }
        // System constant functions used in generate conditions ($bits, $clog2…).
        ExprKind::SystemCall(bx_system_call5) => { let args = &bx_system_call5.args; args.iter().all(|a| is_const_expr(a, params)) },
        // §11.2.1: a built-in method of a parameter, `STR.len()`.
        ExprKind::Call(_) | ExprKind::WithClause { .. } => {
            const_method_value(expr, params).is_some()
        }
        _ => false, // Calls (new()) etc. are not constant
    }
}

/// A cast target that names a type: a type literal, or a typedef or type
/// parameter known to the instance's types or the typedef tables.
fn cast_target_is_type(target: &Expression) -> bool {
    let name = match &target.kind {
        ExprKind::TypeLiteral(_) => return true,
        ExprKind::Ident(bx_ident2) if (&**bx_ident2).path.len() == 1 && (&**bx_ident2).path[0].selects.is_empty() => { let h = &**bx_ident2;
            h.path[0].name.name.clone()
        }
        ExprKind::MemberAccess(bx_member_access2) => { let (expr, member) = (&bx_member_access2.expr, &bx_member_access2.member); match &expr.kind {
            ExprKind::Ident(bx_ident3) if (&**bx_ident3).path.len() == 1 && (&**bx_ident3).path[0].selects.is_empty() => { let h = &**bx_ident3;
                format!("{}::{}", h.path[0].name.name, member.name)
            }
            _ => return false,
        } },
        _ => return false,
    };
    let leaf = name.rsplit("::").next().unwrap_or(&name);
    CONST_FN_LOCAL_TYPES.with(|c| c.borrow().as_ref().is_some_and(|m| m.contains_key(leaf)))
        || TYPEDEF_SHAPES_TLS.with(|c| {
            let c = c.borrow();
            c.0.contains_key(&name) || c.0.contains_key(leaf)
        })
        || TYPEDEFS_TLS.with(|c| c.borrow().as_ref().is_some_and(|m| m.contains_key(&name)))
}
