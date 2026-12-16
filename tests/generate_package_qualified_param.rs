//! §26.3, §27.5: a package-qualified name (`p::HIGH`, `p::OP_BITS`) names the
//! package parameter whether or not the scope imports the package. In a
//! generate condition or a generate-block localparam of a module inlined as a
//! child, the constant evaluator looked the name up in the child's own map,
//! which holds only the child's and its imported names, and then fell back to
//! the bare `HIGH`, so a child that does not import `p` read 0: the
//! generate-if took the wrong branch and the localparam was 0. Run-time reads
//! are pinned in xezim's tests.

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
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
    m
}

#[test]
fn generate_if_on_package_param_bit_in_child_without_import() {
    let m = elaborate(
        r#"
package p; parameter logic [2:0] HIGH = 3'b011; endpackage
module c ();
  for (genvar i = 0; i < 3; i++) begin : g
    if (p::HIGH[i]) begin : hi logic x; end
    else            begin : lo logic x; end
  end
endmodule
module top; c u (); endmodule
"#,
    );
    for (i, want) in [(0, "hi"), (1, "hi"), (2, "lo")] {
        let other = if want == "hi" { "lo" } else { "hi" };
        assert!(m.signals.contains_key(&format!("u.g[{i}].{want}.x")), "g[{i}] should take {want}");
        assert!(!m.signals.contains_key(&format!("u.g[{i}].{other}.x")), "g[{i}] took {other}");
    }
}

#[test]
fn generate_block_localparam_from_package_param_in_child_without_import() {
    let m = elaborate(
        r#"
package p; localparam int unsigned OP_BITS = 4; endpackage
module c ();
  if (1) begin : g
    localparam int W = p::OP_BITS;
    logic [W-1:0] v;
  end
  for (genvar i = 0; i < 1; i++) begin : f
    localparam int W = p::OP_BITS;
    logic [W-1:0] v;
  end
endmodule
module top; c u (); endmodule
"#,
    );
    for name in ["u.g.v", "u.f[0].v"] {
        let sig = m.signals.get(name).unwrap_or_else(|| panic!("no {name}"));
        assert_eq!(sig.width, 4, "{name} sized from p::OP_BITS");
    }
}
