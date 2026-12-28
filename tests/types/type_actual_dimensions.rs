//! IEEE 1800-2023 §6.20.3, §7.4.1: a type actual `word_t [1:0]` that names a
//! package typedef is a packed array of it, so `$bits` counts every element.

#[test]
fn a_packed_array_of_a_package_typedef_keeps_its_element_width() {
    let src = r#"package p;
  typedef enum logic [11:0] {EA} e_t; typedef logic [6:0] n_t; typedef struct packed {n_t x; e_t e;} s_t;
endpackage
module c #(parameter type T = int) (input T i); localparam int B = $bits(T); endmodule
module top; import p::*;
  c #(.T(e_t [1:0])) a(.i('0)); c #(.T(n_t [3:0])) b(.i('0)); c #(.T(s_t [1:0])) d(.i('0));
endmodule"#;
    let design = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["actuals.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    for (name, want) in [("a.B", 24), ("b.B", 28), ("d.B", 38)] {
        assert_eq!(design.parameters[name].to_u64(), Some(want), "{name}");
    }
    for (name, want) in [("a.i", 24), ("b.i", 28), ("d.i", 38)] {
        assert_eq!(design.signals[name].width, want, "{name}");
    }
}
