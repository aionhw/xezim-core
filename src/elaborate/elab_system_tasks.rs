//! IEEE 1800-2023 §20.11 elaboration system tasks: `$fatal`, `$error`,
//! `$warning` and `$info` written as a module or generate item.

use super::*;

/// §20.11: record an elaboration task that elaboration took, in `scope`
/// (relative to the root, empty for the root itself), with its arguments
/// already in the scope of the item (`rewrite`, the instance's name
/// rewrite). An argument is a constant expression of the elaborating scope:
/// each one that folds becomes a literal, so the simulator formats the
/// message from values without reading the design. A string literal (the
/// format) and a number literal (`$fatal`'s finish_number) stay as written.
pub(super) fn record_elab_system_task(
    elab: &mut ElaboratedModule,
    task: &ElabSystemTask,
    scope: String,
    rewrite: impl Fn(&Expression) -> Expression,
) {
    let args = task
        .args
        .iter()
        .map(|a| {
            let e = rewrite(a);
            if matches!(e.kind, ExprKind::StringLiteral(_) | ExprKind::Number(_))
                || !is_const_expr(&e, &elab.parameters)
            {
                return e;
            }
            let v = eval_const_expr_val(&e, &elab.parameters);
            const_value_literal(&v, e.span).unwrap_or(e)
        })
        .collect();
    elab.elab_system_tasks.push(ElabSystemTaskCall {
        name: task.name.clone(),
        args,
        scope,
    });
}
