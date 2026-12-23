//! §13.4.4, §3.14.2.2: a delay inside `fork ... join_none` in a module
//! function body counts the module's time unit, like a delay in a task body.
//! Under `timescale 1us/1us (global tick 1 ns) `#3` in the function fork is
//! 3000 ticks; it stayed a raw 3. Run-time behaviour is pinned in xezim's
//! tests.
use xezim_core::ast::expr::{BinaryOp, ExprKind, Expression, NumberLiteral};
use xezim_core::ast::stmt::{Statement, StatementKind, TimingControl};

const SRC: &str = r#"
`timescale 1us/1us
module top;
  int n, m;
  function void st();
    fork
      begin #3 n = 7; end
    join_none
  endfunction
  task tk();
    fork
      begin #3 m = 7; end
    join_none
  endtask
  initial begin st(); tk(); end
endmodule
"#;

fn delays(stmts: &[Statement], out: &mut Vec<Expression>) {
    for s in stmts {
        match &s.kind {
            StatementKind::TimingControl { control, stmt } => {
                if let TimingControl::Delay(d) = control {
                    out.push(d.clone());
                }
                delays(std::slice::from_ref(stmt), out);
            }
            StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
                delays(stmts, out)
            }
            _ => {}
        }
    }
}

fn ticks(e: &Expression) -> f64 {
    match &e.kind {
        ExprKind::Number(__b0) if let NumberLiteral::Integer { value, .. } = &**__b0 => value.replace('_', "").parse().expect("decimal delay"),
        ExprKind::Number(__b1) if let NumberLiteral::Real(r) = &**__b1 => *r,
        ExprKind::Paren(inner) => ticks(inner),
        // The pre-scaled delay is `value * ticks_per_unit`.
        ExprKind::Binary { op: BinaryOp::Mul, left, right, .. } => ticks(left) * ticks(right),
        ExprKind::Binary { op: BinaryOp::Div, left, right, .. } => ticks(left) / ticks(right),
        other => panic!("constant delay expected, got {other:?}"),
    }
}

#[test]
fn function_fork_delay_uses_module_time_unit() {
    let (_, mut m) = xezim_core::parse_and_elaborate_multi(
        &[SRC.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate");
    m.materialize_pending();
    let f = m.functions.get("st").expect("function st");
    let mut fd = Vec::new();
    delays(&f.items, &mut fd);
    let t = m.tasks.get("tk").expect("task tk");
    let mut td = Vec::new();
    delays(&t.items, &mut td);
    assert_eq!(fd.len(), 1, "one delay in the function fork");
    assert_eq!(td.len(), 1, "one delay in the task fork");
    assert_eq!(ticks(&td[0]), 3000.0, "task delay: 3 us in 1 ns ticks");
    assert_eq!(ticks(&fd[0]), 3000.0, "function delay: 3 us in 1 ns ticks");
}
