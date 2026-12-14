//! IEEE 1800-2023 §17.2, §17.7: a checker's `event` formal bound to an edge
//! expression at the instance (`ck c(posedge clk, a)`) is the event of an
//! `always_ff @formal` in the checker body.
//!
//! The substitution unwrapped the edge actual in a `cover property (@formal
//! ...)` clocking event but not in the event control of an `always`, which
//! kept the checker-local name of the formal. That name is no signal, so the
//! block never ran.

const SRC: &str = r#"checker ck(event clk, logic a);
  int n = 0;
  always_ff @clk n <= n + 1;
endchecker
checker ckp(event clk, logic a);
  int n = 0;
  always_ff @(clk) n <= n + 1;
endchecker
module t;
  bit clk = 0, a = 1, rst = 0;
  ck c_pos(posedge clk, a);
  ck c_neg(negedge clk, a);
  ck c_any(clk, a);
  ckp c_paren(posedge clk, a);
endmodule"#;

fn design() -> xezim_core::elaborate::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[SRC.to_string()],
        Some("t"),
        &[],
        &["checker.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1
}

/// The debug form of the always block under `scope`, once the deferred
/// instance bodies are materialized the way the simulator does.
fn block_text(scope: &str) -> String {
    let mut elab = design();
    let mut all: Vec<(String, String)> = Vec::new();
    elab.drain_pending_always_for_each(|b| all.push((b.scope.clone(), format!("{:?}", b.stmt))));
    let blocks: Vec<&String> = all
        .iter()
        .filter(|(sc, _)| sc == scope)
        .map(|(_, t)| t)
        .collect();
    assert_eq!(blocks.len(), 1, "one always block under {scope}: {all:?}");
    blocks[0].clone()
}

#[test]
fn posedge_actual_gives_a_posedge_event_on_the_actual() {
    let t = block_text("c_pos");
    assert!(t.contains("Posedge"), "{t}");
    assert!(t.contains("\"clk\""), "the actual's signal, not the formal: {t}");
}

#[test]
fn negedge_actual_gives_a_negedge_event_on_the_actual() {
    let t = block_text("c_neg");
    assert!(t.contains("Negedge"), "{t}");
}

#[test]
fn plain_event_actual_still_names_the_actual() {
    let t = block_text("c_any");
    assert!(!t.contains("Posedge") && !t.contains("Negedge"), "{t}");
    assert!(t.contains("\"clk\""), "{t}");
}

/// The parenthesized event control `always_ff @(formal)` takes the edge of
/// the actual too.
#[test]
fn parenthesized_event_control_takes_the_edge() {
    let t = block_text("c_paren");
    assert!(t.contains("Posedge"), "{t}");
    assert!(t.contains("\"clk\""), "the actual's signal, not the formal: {t}");
}
