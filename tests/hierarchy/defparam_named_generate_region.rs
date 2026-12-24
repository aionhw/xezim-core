//! §27.3, §23.10.1 (IEEE 1364-2001 §12.1.3): a named `begin : g ... end`
//! written as a module item, as Verilog-2001 code does inside
//! `generate ... endgenerate`, is the generate block `g`; its label was
//! dropped, so `defparam g.u.P` matched nothing. A defparam whose first
//! name is declared nowhere in the design is an error: its target shall be
//! a hierarchical name of a parameter (it was once dropped without a
//! message, then only warned).

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["t.v".to_string()],
        &[],
    )
    .expect("elaborate")
    .1
}

#[test]
fn defparam_into_a_named_generate_region() {
    let m = elaborate(
        r#"
module b; parameter P = 1; endmodule
module top;
  generate begin : g
    b u();
  end endgenerate
  defparam g.u.P = 7;
endmodule
"#,
    );
    assert_eq!(m.parameters.get("g.u.P").and_then(|v| v.to_i64()), Some(7));
}

#[test]
fn defparam_naming_no_scope_errors() {
    let e = xezim_core::parse_and_elaborate_multi(
        &[r#"
module b; parameter P = 1; endmodule
module top;
  b u();
  defparam u.P = 3;
  defparam nosuch.P = 5;
endmodule
"#
        .to_string()],
        Some("top"),
        &[],
        &["t.v".to_string()],
        &[],
    )
    .err()
    .expect("must be rejected");
    assert!(e.contains("defparam 'nosuch.P'"), "{e}");
    assert!(e.contains("names no instance or generate block"), "{e}");
}
