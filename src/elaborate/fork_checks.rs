//! IEEE 1800-2023 §9.3.2 fork..join* checks for functions, tasks, and class methods.

use super::*;

/// Only `fork..join_none` is permitted inside a function (IEEE 1800-2023 §13.4).
pub(super) fn check_fn_fork(s: &Statement) -> Result<(), String> {
    use crate::ast::stmt::StatementKind as SK;
    match &s.kind {
        SK::ParBlock {
            join_type, stmts, ..
        } => {
            if !matches!(join_type, crate::ast::stmt::JoinType::JoinNone) {
                return Err("only fork-join_none is permitted inside a function".into());
            }
            for st in stmts {
                check_fn_fork(st)?;
            }
            Ok(())
        }
        SK::SeqBlock { stmts, .. } => {
            for st in stmts {
                check_fn_fork(st)?;
            }
            Ok(())
        }
        SK::If {
            then_stmt,
            else_stmt,
            ..
        } => {
            check_fn_fork(then_stmt)?;
            if let Some(eb) = else_stmt {
                check_fn_fork(eb)?;
            }
            Ok(())
        }
        SK::For { body, .. }
        | SK::While { body, .. }
        | SK::DoWhile { body, .. }
        | SK::Repeat { body, .. }
        | SK::Forever { body }
        | SK::Foreach { body, .. } => check_fn_fork(body),
        SK::TimingControl { stmt, .. } | SK::Wait { stmt, .. } => check_fn_fork(stmt),
        SK::Case { items, .. } => {
            for it in items {
                check_fn_fork(&it.stmt)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// `return` is illegal inside any `fork..join*` block (IEEE 1800-2023 §9.3.2).
pub(super) fn check_no_return_in_fork(s: &Statement, in_fork: bool) -> Result<(), String> {
    use crate::ast::stmt::StatementKind as SK;
    match &s.kind {
        SK::Return(_) if in_fork => Err("illegal return from fork".into()),
        SK::ParBlock { stmts, .. } => {
            for st in stmts {
                check_no_return_in_fork(st, true)?;
            }
            Ok(())
        }
        SK::SeqBlock { stmts, .. } => {
            for st in stmts {
                check_no_return_in_fork(st, in_fork)?;
            }
            Ok(())
        }
        SK::If {
            then_stmt,
            else_stmt,
            ..
        } => {
            check_no_return_in_fork(then_stmt, in_fork)?;
            if let Some(eb) = else_stmt {
                check_no_return_in_fork(eb, in_fork)?;
            }
            Ok(())
        }
        SK::For { body, .. }
        | SK::While { body, .. }
        | SK::DoWhile { body, .. }
        | SK::Repeat { body, .. }
        | SK::Forever { body }
        | SK::Foreach { body, .. } => check_no_return_in_fork(body, in_fork),
        SK::TimingControl { stmt, .. } | SK::Wait { stmt, .. } => {
            check_no_return_in_fork(stmt, in_fork)
        }
        SK::Case { items, .. } => {
            for it in items {
                check_no_return_in_fork(&it.stmt, in_fork)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn expr_uses_ref(
    e: &crate::ast::expr::Expression,
    rs: &std::collections::HashSet<String>,
) -> Option<String> {
    use crate::ast::expr::ExprKind as EK;
    match &e.kind {
        EK::Ident(h) => {
            if h.root.is_none()
                && h.path.len() == 1
                && h.path[0].selects.is_empty()
                && rs.contains(&h.path[0].name.name)
            {
                return Some(h.path[0].name.name.clone());
            }
            None
        }
        EK::Unary { operand, .. } => expr_uses_ref(operand, rs),
        EK::Binary { left, right, .. } => {
            expr_uses_ref(left, rs).or_else(|| expr_uses_ref(right, rs))
        }
        EK::Conditional {
            condition,
            then_expr,
            else_expr,
        } => expr_uses_ref(condition, rs)
            .or_else(|| expr_uses_ref(then_expr, rs))
            .or_else(|| expr_uses_ref(else_expr, rs)),
        EK::Concatenation(es) => es.iter().find_map(|x| expr_uses_ref(x, rs)),
        EK::Replication { exprs, .. } => exprs.iter().find_map(|x| expr_uses_ref(x, rs)),
        EK::Call { func, args } => {
            expr_uses_ref(func, rs).or_else(|| args.iter().find_map(|x| expr_uses_ref(x, rs)))
        }
        EK::SystemCall { args, .. } => args.iter().find_map(|x| expr_uses_ref(x, rs)),
        EK::NamedArg { expr, .. } => match expr {
            Some(x) => expr_uses_ref(x, rs),
            None => None,
        },
        EK::Index { expr, index } => expr_uses_ref(expr, rs).or_else(|| expr_uses_ref(index, rs)),
        EK::MemberAccess { expr, .. } => expr_uses_ref(expr, rs),
        EK::RangeSelect {
            expr, left, right, ..
        } => expr_uses_ref(expr, rs)
            .or_else(|| expr_uses_ref(left, rs))
            .or_else(|| expr_uses_ref(right, rs)),
        _ => None,
    }
}

/// Walk a statement for a `fork..join_any` / `fork..join_none` subtree that
/// references a `ref` formal. Once inside `join_any`/`join_none`, every nested
/// statement is still unsafe; a plain `join` does not capture so it keeps
/// descending with `in_fork_an` unchanged.
fn scan_ref_in_fork(
    s: &Statement,
    rs: &std::collections::HashSet<String>,
    in_fork_an: bool,
    errs: &mut Vec<String>,
) {
    use crate::ast::stmt::{JoinType, StatementKind as SK};
    if let SK::ParBlock {
        join_type, stmts, ..
    } = &s.kind
    {
        let child_an =
            in_fork_an || matches!(join_type, JoinType::JoinAny | JoinType::JoinNone);
        if child_an {
            for st in stmts.iter() {
                for_each_stmt_expr(st, &mut |e| {
                    if let Some(name) = expr_uses_ref(e, rs) {
                        errs.push(format!(
                            "ref formal '{}' cannot be used within a \
                             fork-join_any or fork_join_none block \
                             (IEEE 1800-2023 §9.3.2)",
                            name
                        ));
                    }
                });
                scan_ref_in_fork(st, rs, true, errs);
            }
            return;
        }
    }
    match &s.kind {
        SK::SeqBlock { stmts, .. } | SK::ParBlock { stmts, .. } => {
            for st in stmts.iter() {
                scan_ref_in_fork(st, rs, in_fork_an, errs);
            }
        }
        SK::If {
            then_stmt,
            else_stmt,
            ..
        } => {
            scan_ref_in_fork(then_stmt, rs, in_fork_an, errs);
            if let Some(eb) = else_stmt {
                scan_ref_in_fork(eb, rs, in_fork_an, errs);
            }
        }
        SK::Case { items, .. } => {
            for it in items {
                scan_ref_in_fork(&it.stmt, rs, in_fork_an, errs);
            }
        }
        SK::For { body, .. }
        | SK::While { body, .. }
        | SK::DoWhile { body, .. }
        | SK::Repeat { body, .. }
        | SK::Forever { body }
        | SK::Foreach { body, .. }
        | SK::TimingControl { stmt: body, .. }
        | SK::Wait { stmt: body, .. } => scan_ref_in_fork(body, rs, in_fork_an, errs),
        _ => {}
    }
}

/// §9.3.2: a `ref` formal of the enclosing subroutine may not be used inside a
/// `fork..join_any` / `fork..join_none` block.
pub(super) fn check_ref_in_fork(
    ports: &[FunctionPort],
    items: &[Statement],
) -> Result<(), String> {
    let ref_formals: std::collections::HashSet<String> = ports
        .iter()
        .filter(|p| matches!(p.direction, crate::ast::types::PortDirection::Ref))
        .map(|p| p.name.name.clone())
        .collect();
    if ref_formals.is_empty() {
        return Ok(());
    }
    let mut errs = Vec::new();
    for st in items {
        scan_ref_in_fork(st, &ref_formals, false, &mut errs);
    }
    if let Some(e) = errs.into_iter().next() {
        return Err(e);
    }
    Ok(())
}

/// Enforce all §9.3.2 / §13.4 fork rules on a function body.
pub(super) fn check_function_fork_rules(
    ports: &[FunctionPort],
    items: &[Statement],
) -> Result<(), String> {
    for it in items {
        check_fn_fork(it)?;
        check_no_return_in_fork(it, false)?;
    }
    check_ref_in_fork(ports, items)
}

/// Enforce all §9.3.2 fork rules on a task body.
pub(super) fn check_task_fork_rules(
    ports: &[FunctionPort],
    items: &[Statement],
) -> Result<(), String> {
    for it in items {
        check_no_return_in_fork(it, false)?;
    }
    check_ref_in_fork(ports, items)
}

/// Validate §9.3.2 / §13.4 fork rules for all elaborated class methods.
pub fn validate_class_fork_rules(elab: &ElaboratedModule) -> Result<(), String> {
    for cls in elab.classes.values() {
        for m in cls.methods.values() {
            match &m.kind {
                ClassMethodKind::Function(f) => {
                    check_function_fork_rules(&f.ports, &f.items)?;
                }
                ClassMethodKind::Task(t) => {
                    check_task_fork_rules(&t.ports, &t.items)?;
                }
                ClassMethodKind::PureVirtual(_) | ClassMethodKind::Extern(_) => {}
            }
        }
    }
    Ok(())
}
