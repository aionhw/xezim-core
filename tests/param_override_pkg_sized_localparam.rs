//! §6.20.2, §23.10: in `localparam int SW = p::W; localparam logic [SW-1:0]
//! V = 16'hbeef;` the range of V is known only once `p::W` is bound. The
//! early pass that seeds the module's parameters sized V with the unknown
//! range, stored bit 0 only, and an override `.S(V)` passed 1 to the child.

#[test]
fn override_from_a_localparam_sized_by_a_package_parameter() {
    let m = xezim_core::parse_and_elaborate_multi(
        &[r#"
package p; parameter int W = 16; endpackage
module child #(parameter logic [15:0] S = 16'h0, parameter U = 0) (); endmodule
module top;
  localparam int SW = p::W;
  localparam logic [SW-1:0] V = 16'hbeef;
  child #(.S(V), .U(V)) c ();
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
    for k in ["V", "c.S", "c.U"] {
        assert_eq!(m.parameters.get(k).and_then(|v| v.to_i64()), Some(0xbeef), "{k}");
    }
}
