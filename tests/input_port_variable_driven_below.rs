//! IEEE 1800-2017 §23.3.3.2, §6.5: an input port whose net the body also
//! drives (here through a child's `inout`) keeps a net of its own when its
//! actual is a VARIABLE; the connection is a continuous assignment from the
//! variable. The port was renamed onto the parent `reg`, so the child's `z`
//! driver wrote the parent's variable.

use xezim_core::ast::expr::ExprKind;

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    let (_, mut m) = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .unwrap_or_else(|e| panic!("elaboration failed: {e}"));
    m.materialize_pending();
    m
}

/// The source of the continuous assignment that drives `lhs`: the name it
/// reads when that is a plain identifier, or `<expr>`.
fn source_of(m: &xezim_core::ElaboratedModule, lhs: &str) -> Option<String> {
    m.continuous_assigns.iter().find_map(|ca| {
        let l = ca.lhs_expr();
        let ExprKind::Ident(h) = &l.kind else {
            return None;
        };
        let name: Vec<&str> = h.path.iter().map(|s| s.name.name.as_str()).collect();
        if name.join(".") != lhs {
            return None;
        }
        Some(match &ca.rhs_expr().kind {
            ExprKind::Ident(r) if r.path.iter().all(|s| s.selects.is_empty()) => r
                .path
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join("."),
            _ => "<expr>".to_string(),
        })
    })
}

#[test]
fn driven_input_on_a_variable_keeps_its_net() {
    let m = elaborate(
        r#"
module ram (inout [7:0] data, input we);
  assign data = we ? 8'hAA : 8'bz;
endmodule
module fifo (input [7:0] data_in, input [7:0] plain, input wr_en);
  ram u_ram (.data(data_in), .we(wr_en));
  wire [7:0] seen = plain;
endmodule
module top;
  reg [7:0] tb_d, other;
  reg wr_en;
  fifo u_fifo (.data_in(tb_d), .plain(other), .wr_en(wr_en));
endmodule
"#,
    );
    // The ram's inout joins the fifo's own input net, which the variable
    // drives; it was joined to `tb_d` itself.
    assert_eq!(
        source_of(&m, "u_fifo.u_ram.data").as_deref(),
        Some("u_fifo.data_in")
    );
    // An input the body only reads is still renamed onto its actual.
    assert_eq!(source_of(&m, "u_fifo.seen").as_deref(), Some("other"));
}
