//! §6.18, §7.4.1, §6.20.3: `typedef word_t [1:0] acc_t;` is a packed array
//! of two `word_t`. As a type parameter's actual, `acc_t` was resolved
//! through `word_t` to `logic [31:0]` and the `[1:0]` was lost, so the
//! child's type was 32 bits wide instead of 64.

fn width(src: &str, name: &str) -> Option<u32> {
    let mut m = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["t.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    m.materialize_pending();
    m.signals.get(name).map(|s| s.width)
}

#[test]
fn packed_array_of_a_type_parameter() {
    let src = r#"
module child #(parameter type acc_t = logic) (); acc_t v; endmodule
module mid #(parameter type word_t = logic) ();
  typedef word_t [1:0] acc_t;
  child #(.acc_t(acc_t)) u ();
endmodule
module top; mid #(.word_t(logic [31:0])) m (); endmodule
"#;
    assert_eq!(width(src, "m.u.v"), Some(64));
}

#[test]
fn packed_array_of_a_plain_typedef() {
    let src = r#"
module child #(parameter type acc_t = logic) (); acc_t v; endmodule
module top;
  typedef logic [31:0] word_t;
  typedef word_t [1:0] acc_t;
  child #(.acc_t(acc_t)) u ();
endmodule
"#;
    assert_eq!(width(src, "u.v"), Some(64));
}
