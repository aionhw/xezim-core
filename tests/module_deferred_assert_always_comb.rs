//! §16.4: a deferred immediate assertion (`assert #0`, `assert final`)
//! written outside any procedure behaves as if it were in an `always_comb`,
//! so it is checked again whenever its operands change. It was elaborated
//! as an `initial` block and checked once at time zero. Run-time behaviour
//! is pinned in xezim's tests.
use xezim_core::ast::stmt::{Statement, StatementKind};
use xezim_core::ast::decl::AlwaysKind;

const SRC: &str = r#"
module top;
  logic a, b;
  m1: assert #0 (a == b) else $display("m1");
  m2: assert final (a == b) else $display("m2");
  sub u();
endmodule
module sub;
  logic c, d;
  s1: assert #0 (c == d) else $display("s1");
endmodule
"#;

fn holds_assertion(s: &Statement) -> bool {
    match &s.kind {
        StatementKind::Assertion(_) => true,
        StatementKind::SeqBlock { stmts, .. } => stmts.iter().any(holds_assertion),
        _ => false,
    }
}

#[test]
fn module_level_deferred_assertion_is_an_always_comb() {
    let (_, mut m) = xezim_core::parse_and_elaborate_multi(
        &[SRC.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate");
    m.materialize_pending();
    let comb = m
        .always_blocks
        .iter()
        .filter(|b| b.kind == AlwaysKind::AlwaysComb && holds_assertion(&b.stmt))
        .count();
    assert_eq!(comb, 3, "m1, m2 and u.s1 run as always_comb");
    assert!(
        !m.initial_blocks.iter().any(|b| holds_assertion(&b.stmt)),
        "no deferred assertion is left in an initial block"
    );
}
