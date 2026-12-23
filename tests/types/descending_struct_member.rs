//! §7.4.2, §10.9.1: an unpacked struct member declared with a descending
//! range is read and copied left bound first, as a variable of the same type
//! is, so it is recorded as descending like the variable.

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1
}

#[test]
fn descending_member_is_marked_like_a_variable() {
    let m = elaborate(
        r#"
module top;
  typedef struct { bit [7:0] dn[3:0]; bit [7:0] up[0:3]; } s_t;
  s_t s;
  bit [7:0] dn[3:0];
endmodule
"#,
    );
    assert!(m.descending_arrays.contains("dn"));
    assert!(m.descending_arrays.contains("s.dn"), "member s.dn is not descending");
    assert!(!m.descending_arrays.contains("s.up"));
}
