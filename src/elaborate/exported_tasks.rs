//! IEEE 1800-2023 §25.7.4: tasks that modules define for an interface.
//!
//! Inlining keeps each module's `task port.name` definition under its own
//! module-instance key (`u1.port.t`) and records it in `exported_tasks`
//! against the interface's key (`i1.t`). Once every instance is inlined:
//! an `extern forkjoin` task's interface key becomes a task that forks one
//! call per definition and joins them all; any other task exported by more
//! than one module is an error. An `extern forkjoin` task with no
//! definition reports a run-time error when called.

use super::*;
use super::hier_names::make_ident_expr;
use crate::ast::expr::CallData;
use crate::ast::stmt::JoinType;

pub fn resolve_exported_tasks(elab: &mut ElaboratedModule) -> Result<(), String> {
    let exported = std::mem::take(&mut elab.exported_tasks);
    let mut keys: Vec<&String> = exported.keys().collect();
    keys.sort();
    for key in keys {
        let owners = &exported[key];
        if elab.forkjoin_tasks.contains(key) {
            let Some(first) = elab.tasks.get(&owners[0]) else {
                continue;
            };
            let mut fork = first.clone();
            fork.name.name.name = key.clone();
            fork.interface_port = None;
            fork.items = vec![fork_join_calls(owners, &first.ports)].into();
            elab.deferred_task_bodies.remove(key);
            elab.tasks.insert(key.clone(), fork);
        } else if owners.len() > 1 {
            return Err(format!(
                "task '{key}' is defined by more than one connected module ({}), but the \
                 interface does not declare it `extern forkjoin` (IEEE 1800-2023 §25.7.4)",
                owners.join(", ")
            ));
        }
    }
    // An `extern forkjoin` task no connected module defines: a call reports
    // a run-time error and returns with no effect.
    let mut missing: Vec<String> = elab
        .forkjoin_tasks
        .iter()
        .filter(|k| !exported.contains_key(*k) && elab.tasks.contains_key(*k))
        .cloned()
        .collect();
    missing.sort();
    for key in missing {
        let msg = format!(
            "no module connected to the interface defines extern forkjoin task '{key}'; \
             the call has no effect (IEEE 1800-2023 §25.7.4)"
        );
        let error = Expression::new(
            ExprKind::SystemCall(Box::new(SystemCallData {
                name: "$error".to_string(),
                args: vec![Expression::new(ExprKind::StringLiteral(msg), Span::dummy())],
            })),
            Span::dummy(),
        );
        elab.deferred_task_bodies.remove(&key);
        if let Some(task) = elab.tasks.get_mut(&key) {
            task.items = vec![Statement::new(StatementKind::Expr(error), Span::dummy())].into();
        }
    }
    Ok(())
}

/// `fork owner1(args); owner2(args); ... join`, passing the task's own
/// formals through to every definition.
fn fork_join_calls(owners: &[String], ports: &[FunctionPort]) -> Statement {
    let stmts: Vec<Statement> = owners
        .iter()
        .map(|owner| {
            let call = Expression::new(
                ExprKind::Call(Box::new(CallData {
                    func: Box::new(make_ident_expr(owner)),
                    args: ports.iter().map(|p| make_ident_expr(&p.name.name)).collect(),
                })),
                Span::dummy(),
            );
            Statement::new(StatementKind::Expr(call), Span::dummy())
        })
        .collect();
    Statement::new(
        StatementKind::ParBlock {
            name: None,
            join_type: JoinType::Join,
            stmts: stmts.into(),
        },
        Span::dummy(),
    )
}
