//! §8.25, §6.16: string expressions as arguments of a class specialization.

use super::*;

/// The specialization argument `e` as the string literal it folds to, when
/// it is a constant expression of a string type that is no literal yet
/// (`C #({"a", LP})`, `C #(LP)`). An argument is kept as text, so an
/// expression left in it was dropped, or read as a vector with its leading
/// zero bytes. `own` hides the names of the class that writes it. None for
/// any other argument.
pub(super) fn literal(
    e: &Expression,
    params: &HashMap<String, Value>,
    own: &dyn Fn(&str) -> bool,
) -> Option<Expression> {
    if let ExprKind::NamedArg(named) = &e.kind {
        let folded = literal(named.expr.as_ref()?, params, own)?;
        return Some(Expression::new(
            ExprKind::NamedArg(Box::new(NamedArgData {
                name: named.name.clone(),
                expr: Some(Box::new(folded)),
            })),
            e.span,
        ));
    }
    if matches!(e.kind, ExprKind::StringLiteral(_)) || !is_string(e, params) {
        return None;
    }
    let mut names = Vec::new();
    collect_ident_names(e, &mut names);
    if names.iter().any(|n| own(n)) || !is_const(e, params) {
        return None;
    }
    let value = eval_const_expr_val(e, params);
    Some(Expression::new(ExprKind::StringLiteral(value.to_sv_string()), e.span))
}

/// `is_const_expr`, for a replication or a concatenation of them too.
fn is_const(e: &Expression, params: &HashMap<String, Value>) -> bool {
    match &e.kind {
        ExprKind::Paren(x) => is_const(x, params),
        ExprKind::Replication(r) => {
            is_const_expr(&r.count, params) && r.exprs.iter().all(|x| is_const(x, params))
        }
        ExprKind::Concatenation(parts) => parts.iter().all(|x| is_const(x, params)),
        _ => is_const_expr(e, params),
    }
}

/// Whether the constant expression `e` has a string type (§11.4.12.2: a
/// concatenation with a string operand is a string), counting a literal.
fn is_string(e: &Expression, params: &HashMap<String, Value>) -> bool {
    match &e.kind {
        ExprKind::StringLiteral(_) => true,
        ExprKind::Paren(x) => is_string(x, params),
        ExprKind::Concatenation(parts) => parts.iter().any(|p| is_string(p, params)),
        ExprKind::Replication(r) => r.exprs.iter().any(|p| is_string(p, params)),
        ExprKind::Conditional { then_expr, else_expr, .. } => {
            is_string(then_expr, params) || is_string(else_expr, params)
        }
        ExprKind::Call(call) => {
            let ExprKind::Ident(h) = &call.func.kind else {
                return const_methods::returns_string(e, params);
            };
            let name = h.path.iter().map(|s| s.name.name.as_str()).collect::<Vec<_>>().join("::");
            const_tls::FUNCS_TLS.with(|f| {
                f.borrow().as_ref().and_then(|f| f.get(&name)).is_some_and(|f| {
                    matches!(f.return_type, DataType::Simple { kind: SimpleType::String, .. })
                })
            }) || const_methods::returns_string(e, params)
        }
        ExprKind::Ident(_) | ExprKind::MemberAccess(_) => {
            names_string_param(e, params) || const_methods::returns_string(e, params)
        }
        _ => false,
    }
}
