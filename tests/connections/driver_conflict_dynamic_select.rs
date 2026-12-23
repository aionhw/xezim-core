//! IEEE 1800-2017 §6.5 (#2028 #5): a variable may have at most one driver,
//! and continuous-vs-procedural mixed drivers are illegal. A select with a
//! *dynamic* (non-constant) index or part-select range can address any bit/
//! element at run time, so for the one-driver check it is treated as a
//! conservative write of the WHOLE variable — `assign v[2]` together with a
//! procedural `v[sel]` must be flagged (a runtime `sel==2` would be two
//! drivers of the same bit), exactly as the reference simulator does. Before
//! the fix such a dynamic write was silently dropped from the writer map and
//! the conflict went unreported.

fn elaborate(src: &str, top: &str) -> Result<xezim_core::ElaboratedModule, String> {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some(top),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .map(|(_, m)| m)
}

/// A constant bit-select with a dynamic bit-select written onto the same
/// variable conflict — the dynamic write may hit the same bit (issue #2028 #5).
#[test]
fn dynamic_bit_select_conflicts_with_constant_bit() {
    let src = "\
module top;
  reg [2:0] sel = 0;
  logic [7:0] v;
  assign v[2] = 1'b1;
  always @(*) v[sel] = 1'b0;
endmodule
";
    let e = elaborate(src, "top").err().expect("dynamic select must conflict");
    assert!(
        e.contains("continuous and procedural drivers"),
        "unexpected error: {e}"
    );
}

/// A dynamic select written alone (single driver) is legal.
#[test]
fn dynamic_select_alone_is_single_driver() {
    let src = "\
module top;
  reg [2:0] sel = 0;
  logic [7:0] v;
  always @(*) v[sel] = v;
endmodule
";
    elaborate(src, "top").expect("a single dynamic-select writer must be legal");
}

/// Two DISJOINT constant selects do not conflict (the constant path keeps
/// its precision — no regression).
#[test]
fn disjoint_constant_selects_do_not_conflict() {
    let src = "\
module top;
  logic [7:0] v;
  assign v[1] = 1'b1;
  always @(*) v[2] = 1'b0;
endmodule
";
    elaborate(src, "top").expect("disjoint constant selects must be legal");
}

/// A dynamic unpacked-array element select is a conservative whole-array
/// write, so it conflicts with a constant continuous write to a single
/// element of the same array (issue #2028 #5).
#[test]
fn dynamic_array_element_conflicts_with_constant_element() {
    let src = "\
module top;
  reg [2:0] sel = 0;
  logic [7:0] arr [3];
  assign arr[1] = 8'hAA;
  always @(*) arr[sel] = 8'h00;
endmodule
";
    let e = elaborate(src, "top").err().expect("dynamic element must conflict");
    assert!(
        e.contains("continuous and procedural drivers"),
        "unexpected error: {e}"
    );
}

/// A dynamic part-select range (`v[a +: b]` with a variable width) is a
/// conservative whole-variable write.
#[test]
fn dynamic_range_select_conflicts_with_constant_write() {
    let src = "\
module top;
  reg [2:0] base = 0;
  logic [7:0] v;
  assign v[2] = 1'b1;
  always @(*) v[base +: 2] = 2'b00;
endmodule
";
    let e = elaborate(src, "top").err().expect("dynamic range must conflict");
    assert!(
        e.contains("continuous and procedural drivers"),
        "unexpected error: {e}"
    );
}