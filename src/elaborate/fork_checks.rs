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
        EK::Ident(__b0) => { let (h) = (&**__b0); 
            if h.root.is_none()
                && let Some(segment) = h.path.first()
                && rs.contains(&segment.name.name)
            {
                return Some(segment.name.name.clone());
            }
            h.path.iter().flat_map(|seg| &seg.selects).find_map(|sel| expr_uses_ref(sel, rs))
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
        EK::Replication(__b0) => { let (exprs) = (&__b0.exprs); exprs.iter().find_map(|x| expr_uses_ref(x, rs)) },
        EK::Call(__b1) => {let (func, args) = (&__b1.func, &__b1.args); 
            expr_uses_ref(func, rs).or_else(|| args.iter().find_map(|x| expr_uses_ref(x, rs)))
        }
        EK::SystemCall(__b2) => { let (args) = (&__b2.args); args.iter().find_map(|x| expr_uses_ref(x, rs)) },
        EK::NamedArg(__b3) => { let (expr) = (&__b3.expr); match expr {
            Some(x) => expr_uses_ref(x, rs),
            None => None,
        } },
        EK::Index { expr, index } => expr_uses_ref(expr, rs).or_else(|| expr_uses_ref(index, rs)),
        EK::MemberAccess(__b4) => { let (expr) = (&__b4.expr); expr_uses_ref(expr, rs) },
        EK::RangeSelect(__b5) => { let (expr, left, right) = (&__b5.expr, &__b5.left, &__b5.right); expr_uses_ref(expr, rs)
            .or_else(|| expr_uses_ref(left, rs))
            .or_else(|| expr_uses_ref(right, rs)) },
        _ => None,
    }
}

/// Walk a statement for a `fork..join_any` / `fork..join_none` subtree that
/// references a `ref` formal. Once inside `join_any`/`join_none`, every nested
/// statement is still unsafe; a plain `join` does not capture so it keeps
/// descending with `in_fork_an` unchanged.
fn scan_ref_in_fork(
    s: &Statement,
    refs: &std::collections::HashSet<String>,
    detached: bool,
) -> Option<String> {
    use crate::ast::stmt::{ForInit, JoinType, StatementKind as SK};
    let join = match &s.kind {
        SK::ParBlock { join_type, .. } => Some(*join_type),
        _ => None,
    };
    if let SK::SeqBlock { stmts, .. } | SK::ParBlock { stmts, .. } = &s.kind {
        let child_detached = detached || matches!(join, Some(JoinType::JoinAny | JoinType::JoinNone));
        let mut visible = refs.clone();
        for stmt in stmts {
            let declaration = match &stmt.kind {
                SK::VarDecl { declarators, .. } | SK::ParamDecl { declarators, .. } => {
                    for declarator in declarators {
                        visible.remove(&declarator.name.name);
                    }
                    true
                }
                _ => false,
            };
            // Fork block declarations initialize before any child is spawned.
            let in_child = if declaration { detached } else { child_detached };
            if let Some(name) = scan_ref_in_fork(stmt, &visible, in_child) {
                return Some(name);
            }
        }
        return None;
    }

    let mut visible = std::borrow::Cow::Borrowed(refs);
    if let SK::For { init, .. } = &s.kind {
        for i in init {
            if let ForInit::VarDecl { name, .. } = i {
                visible.to_mut().remove(&name.name);
            }
        }
    }
    let mut expression_hit = None;
    let mut child_hit = None;
    super::walkers::for_each_stmt_expr_with_children(
        s,
        &mut |expr| {
            if detached && expression_hit.is_none() {
                expression_hit = expr_uses_ref(expr, &visible);
            }
        },
        &mut |child, _| {
            if child_hit.is_none() {
                if let SK::Foreach { vars, .. } = &s.kind {
                    let mut visible = visible.as_ref().clone();
                    for var in vars.iter().flatten() {
                        visible.remove(&var.name);
                    }
                    child_hit = scan_ref_in_fork(child, &visible, detached);
                } else {
                    child_hit = scan_ref_in_fork(child, &visible, detached);
                }
            }
        },
    );
    expression_hit.or(child_hit)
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
    if let Some(name) = items.iter().find_map(|stmt| scan_ref_in_fork(stmt, &ref_formals, false)) {
        return Err(format!(
            "ref formal '{name}' cannot be used within a fork-join_any or fork_join_none block (IEEE 1800-2023 §9.3.2)"
        ));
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
