//! IEEE 1800-2023 §23.3.3.5, §28.3.5, §29.8: an instance array of a
//! user-defined primitive becomes one instance for each element, and an input
//! terminal that is an expression keeps its driver.

#[test]
fn arrays_and_expressions_are_kept() {
    let src = r#"primitive my (o, a, b);
  output o; input a, b;
  table 1 1 : 1; 0 ? : 0; ? 0 : 0; endtable
endprimitive
module top;
  wire x = 1; wire [1:0] o2, xx = 2'b11; wire o1;
  my a2 [1:0] (o2, xx, 2'b11);
  my a1 (o1, x & x, 1'b1);
endmodule"#;
    let design = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["udp.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    assert_eq!(design.udp_instances.len(), 3);
}
