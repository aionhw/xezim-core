//! §7.4.6, §11.5.1: a part-select of a multi-dimensional packed parameter in
//! a constant expression selects elements, not bits. `Q[7:0]` of a
//! `logic [255:0][2:0]` localparam is 8 elements (24 bits); it sliced 8 bits,
//! so a localparam (and a parameter override) set from it got the low byte.

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".into()],
        &[],
    )
    .unwrap_or_else(|e| panic!("{e}\n{src}"))
    .1
}

fn param(m: &xezim_core::ElaboratedModule, name: &str) -> Option<u64> {
    m.parameters.get(name).and_then(|v| v.to_u64())
}

/// The constant, indexed-up and indexed-down forms, a middle slice, an
/// ascending outer range, a non-zero low bound, an array of packed structs,
/// the second select of `M[i][a:b]`, a package parameter, and a plain vector
/// (bits, as before).
#[test]
fn part_select_of_packed_array_parameter_counts_elements() {
    let src = "\
package p;
  localparam logic [7:0][3:0] PQ = 32'h76543210;
endpackage
module top;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } s_t;
  localparam logic [255:0][2:0] Q = 768'hfac688;
  localparam logic [23:0] A = Q[7:0];
  localparam logic [23:0] U = Q[0+:8];
  localparam logic [23:0] D = Q[7-:8];
  localparam logic [5:0] MID = Q[3:2];
  localparam logic [0:7][3:0] R = 32'h01234567;
  localparam logic [7:0] R12 = R[1:2];
  localparam logic [8:1][3:0] L = 32'h87654321;
  localparam logic [7:0] LS = L[3:2];
  localparam s_t [3:0] SA = 32'h44332211;
  localparam logic [15:0] SS = SA[2:1];
  localparam logic [1:0][3:0][1:0] M = 16'hb4e1;
  localparam logic [3:0] M1 = M[1][2:1];
  localparam logic [11:0] PQS = p::PQ[6:4];
  localparam logic [7:0] V8 = 8'ha5;
  localparam logic [3:0] V8S = V8[5:2];
endmodule
";
    let m = elaborate(src);
    for (name, want) in [
        ("A", 0xfac688),
        ("U", 0xfac688),
        ("D", 0xfac688),
        ("MID", 0x1a),
        ("R12", 0x12),
        ("LS", 0x32),
        ("SS", 0x3322),
        ("M1", 0xd),
        ("PQS", 0x654),
        ("V8S", 0x9),
    ] {
        assert_eq!(param(&m, name), Some(want), "{name}");
    }
}

/// §11.5.1: a partially out-of-range part-select preserves the selected
/// elements that exist and fills the missing elements with X.
#[test]
fn part_select_of_packed_array_parameter_keeps_partial_overlap() {
    let m = elaborate(
        r#"
module top;
    localparam logic [7:0][3:0] DESC = 32'h76543210;
    localparam logic [0:7][3:0] ASC = 32'h01234567;
    localparam logic [15:0] UPPER = DESC[9:6];
    localparam logic [15:0] LOWER = DESC[1:-2];
    localparam logic [15:0] ASC_END = ASC[6:9];
endmodule
"#,
    );
    let upper = &m.parameters["UPPER"];
    assert_eq!(upper.range_select(7, 0).to_u64(), Some(0x76));
    assert_eq!(upper.range_select(15, 8), xezim_core::value::Value::all_x(8));

    let lower = &m.parameters["LOWER"];
    assert_eq!(lower.range_select(15, 8).to_u64(), Some(0x10));
    assert_eq!(lower.range_select(7, 0), xezim_core::value::Value::all_x(8));

    let asc = &m.parameters["ASC_END"];
    assert_eq!(asc.range_select(15, 8).to_u64(), Some(0x67));
    assert_eq!(asc.range_select(7, 0), xezim_core::value::Value::all_x(8));
}
