//! §7.4.1, §23.3.3: an input port keeps its own packed dimensions. A port
//! connected to a signal of the same width but another packed shape
//! (`[1:0][0:0]` fed by `[0:0][1:0]`, `[27:0]` fed by the element `a[0]` of
//! `logic [1:0][31:4] a`, or `[247:0]` fed by `v[1]` of
//! `logic [1:0][3:0][61:0] v`) was replaced by the actual inside the child,
//! so selects on the port used the actual's dimensions. Such a port now
//! keeps its own net, driven from the actual.

use xezim_core::ast::expr::{ExprKind, Expression};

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
fn port_of_another_packed_shape_keeps_its_net() {
    let m = elaborate(
        r#"
module inner (input [1:0][0:0] p, output logic [1:0] o);
  assign o[1] = p[1];
endmodule
module m2 #(parameter W = 1) (input logic [W-1:0] din, output logic [W-1:0] o3);
  assign o3 = din[3:0];
endmodule
module flat_on_multidim (input logic [247:0] p_i, output logic [61:0] e2_o);
  assign e2_o = p_i[124 +: 62];
endmodule
module same (input [1:0] q, output logic o);
  assign o = q[1];
endmodule
module top;
  logic [0:0][1:0] s;
  logic [1:0] o, s2;
  logic [1:0][31:4] a;
  logic [27:0] o3;
  logic [1:0][3:0][61:0] v;
  logic [61:0] e2;
  logic o4;
  inner u(.p(s), .o(o));
  m2 #(28) v0 (.din(a[0]), .o3);
  flat_on_multidim m_srb (.p_i(v[1]), .e2_o(e2));
  same w (.q(s2), .o(o4));
endmodule
"#,
    );
    assert_eq!(m.signals.get("u.p").map(|s| s.width), Some(2));
    assert_eq!(m.signals.get("v0.din").map(|s| s.width), Some(28));
    assert_eq!(m.signals.get("m_srb.p_i").map(|s| s.width), Some(248));
    // The child's selects read the formal, not the actual (`s`, `a[0]`, `v[1]`).
    assert_eq!(rhs_base(&m, "u.o"), "u.p");
    assert_eq!(rhs_base(&m, "v0.o3"), "v0.din");
    assert_eq!(rhs_base(&m, "m_srb.e2_o"), "m_srb.p_i");
}

/// The name a select chain starts from: `a` for `a[0][3:0]`.
fn base(e: &Expression) -> String {
    match &e.kind {
        ExprKind::Ident(h) => h
            .path
            .iter()
            .map(|s| s.name.name.as_str())
            .collect::<Vec<_>>()
            .join("."),
        ExprKind::Index { expr, .. } => base(expr),
        ExprKind::RangeSelect(__b12) => base(&__b12.expr),
        _ => String::new(),
    }
}

/// The base of the RHS of the child's own continuous assignment to `lhs`
/// (the assignment written in the child, whose RHS is a select).
fn rhs_base(m: &xezim_core::ElaboratedModule, lhs: &str) -> String {
    m.continuous_assigns
        .iter()
        .find(|ca| {
            base(ca.lhs_expr().as_ref()) == lhs
                && !matches!(ca.rhs_expr().as_ref().kind, ExprKind::Ident(_))
        })
        .map(|ca| base(ca.rhs_expr().as_ref()))
        .unwrap_or_else(|| panic!("no assignment to {lhs}"))
}
