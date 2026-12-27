// §6.19: extend in the base type's context before auto-increment.
#[test]
fn enum_base_context() {
    let src = r#"
module top;
  localparam int R = 6;
  typedef enum longint {A = -4, B} l_t;
  typedef enum logic signed [7:0] {C = 3'(R), D} s_t;
  typedef enum logic [2:0] {E = '1} f_t;
  typedef enum logic [3:0] {F = 3'd7 + 3'd2, G} w_t;
endmodule
"#;
    let (_, m) = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".into()],
        &[],
    )
    .unwrap();
    for (name, bits) in [
        ("A", u64::MAX - 3),
        ("B", u64::MAX - 2),
        ("C", 254),
        ("D", 255),
        ("E", 7),
        ("F", 9),
        ("G", 10),
    ] {
        assert_eq!(m.parameters[name].to_u64(), Some(bits), "{name}");
    }
}
