//! §27.4, §27.5: a parameter declared in a generate block nested in a
//! generate loop, named like the loop's genvar, hides the genvar in that
//! block. Name binding stopped at the genvar, so `wire [i:0] x;` next to
//! `localparam i = 5;` was sized by the iteration's value.

#[test]
fn nested_block_localparam_hides_the_genvar() {
    let mut m = xezim_core::parse_and_elaborate_multi(
        &[r#"
module top;
  genvar i;
  for (i = 0; i < 2; i = i + 1) begin : loop
    if (1) begin : blk
      localparam i = 5;
      wire [i:0] x;
    end
    wire [i:0] y;
  end
endmodule
"#
        .to_string()],
        Some("top"),
        &[],
        &["t.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    m.materialize_pending();
    for k in 0..2 {
        let x = format!("loop[{k}].blk.x");
        let y = format!("loop[{k}].y");
        assert_eq!(m.signals.get(x.as_str()).map(|s| s.width), Some(6), "{x}");
        assert_eq!(m.signals.get(y.as_str()).map(|s| s.width), Some(k + 1), "{y}");
    }
}
