//! §6.20.2, §11.4.12, §6.19: a typed package or $unit parameter keeps its
//! declared width in an enum member's constant expression. The early fold of
//! package and $unit typedefs held every parameter as a 32-bit int, so
//! `{16'h6e5d, F0}` of a 16-bit `F0` folded to 48 bits (`6e5d0000f97d`).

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

#[test]
fn enum_member_concatenation_reads_parameters_at_their_width() {
    let m = elaborate(
        "\
parameter logic [7:0] UF = 8'hc3;
typedef enum logic [15:0] { UX = {8'h5a, UF} } ue_t;
package pk;
  parameter logic [15:0] F0 = 16'hf97d;
  localparam logic [15:0] F1 = 16'h1234;
  parameter U0 = 16'habcd;
  localparam byte B0 = 8'h12;
  localparam bit [3:0] N0 = 4'ha;
  localparam int I0 = 7;
  typedef enum logic [31:0] {
    A = {16'h6e5d, F0},
    B = {16'h6e5d, F1},
    C = {16'h6e5d, U0},
    D = {B0, N0, N0, 8'h00},
    E = {2{F1}},
    H = F0 + I0
  } e_t;
endpackage
module top;
  import pk::*;
  e_t e;
  ue_t u;
endmodule
",
    );
    let got = |k: &str| m.parameters.get(k).and_then(|v| v.to_u64());
    for (k, want) in [
        ("pk::A", 0x6e5d_f97d),
        ("pk::B", 0x6e5d_1234),
        ("pk::C", 0x6e5d_abcd),
        ("pk::D", 0x0012_aa00),
        ("pk::E", 0x1234_1234),
        ("pk::H", 0xf984),
        ("UX", 0x5ac3),
    ] {
        assert_eq!(got(k), Some(want), "{k}");
    }
}

/// §6.20.2: a signed value fills its full declared width before concatenation.
#[test]
fn enum_concatenation_sign_extends_wide_package_parameter() {
    let m = elaborate(
        r#"
package pk;
  parameter logic signed [95:0] NEG = -1;
  typedef enum logic [103:0] { WIDE = {8'h7f, NEG} } wide_t;
endpackage
module top;
  pk::wide_t result;
endmodule
"#,
    );
    let value = &m.parameters["pk::WIDE"];
    assert_eq!(value.width, 104);
    assert_eq!(value.range_select(63, 0).to_u64(), Some(u64::MAX));
    assert_eq!(value.range_select(103, 64).to_u64(), Some(0x7f_ffff_ffff));
}
