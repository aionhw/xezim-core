//! §10.6, §16.4, §15.5.4, §24.3: the write census covers the action blocks of
//! an assertion and `wait_order`, and the procedures of a program. An override
//! is recorded by each name on its path, also where an instance names its own
//! port, so a force of a struct's member counts as one of the struct.

use xezim_core::elaborate::{collect_override_target_leaves, collect_procedural_write_names};

#[test]
fn action_blocks_and_programs_count_as_writers() {
    let source = r#"
program p;
  initial begin force top.by_program = 1; top.program_wrote = 1; end
endprogram
module leaf(input logic own_initial, own_always, own_property, input logic clk);
  initial force own_initial = 1;
  always @(posedge clk) force own_always = 1;
  assert property (@(posedge clk) 0) else force own_property = 1;
endmodule
module top;
  logic a, b, c, clk;
  leaf l(a, b, c, clk);
  logic by_program, by_pass, by_fail, by_order, by_disorder;
  logic program_wrote, pass_wrote, order_wrote;
  event e1, e2;
  p u();
  initial assert (1) begin force by_pass = 1; pass_wrote = 1; end
    else release by_fail;
  initial wait_order (e1, e2) begin assign by_order = 1; order_wrote = 1; end
    else deassign by_disorder;
endmodule
"#;
    let (_, mut model) = xezim_core::parse_and_elaborate_multi(
        &[source.to_string()],
        Some("top"),
        &[],
        &["write-census.sv".to_string()],
        &[],
    )
    .expect("elaborate");
    model.materialize_pending();
    let overrides = collect_override_target_leaves(&model);
    for name in [
        "by_program",
        "by_pass",
        "by_fail",
        "by_order",
        "by_disorder",
        "own_initial",
        "own_always",
        "own_property",
    ] {
        assert!(overrides.contains(name), "{name} missing: {overrides:?}");
    }
    let writes = collect_procedural_write_names(&model);
    for name in ["program_wrote", "pass_wrote", "order_wrote"] {
        assert!(
            writes.iter().any(|w| w.ends_with(name)),
            "{name} missing: {writes:?}"
        );
    }
}

#[test]
fn a_part_of_a_signal_counts_as_the_signal() {
    let source = r#"
typedef struct packed { logic [3:0] x, y; } p_t;
typedef struct packed { p_t [1:0] m; } q_t;
module top;
  p_t by_member, by_bit, by_concat;
  q_t by_element;
  initial begin
    force by_member.x = 1;
    release top.by_bit.y[2];
    force {by_concat.x, by_element.m[1].y} = 0;
  end
endmodule
"#;
    let (_, model) = xezim_core::parse_and_elaborate_multi(
        &[source.to_string()],
        Some("top"),
        &[],
        &["part-census.sv".to_string()],
        &[],
    )
    .expect("elaborate");
    let overrides = collect_override_target_leaves(&model);
    for name in ["by_member", "by_bit", "by_concat", "by_element"] {
        assert!(overrides.contains(name), "{name} missing: {overrides:?}");
    }
}
