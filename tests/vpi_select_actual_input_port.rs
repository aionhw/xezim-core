//! IEEE 1800-2017 §23.3.3.2, §38.34: a select of a net connected to an input
//! net port (`.p(tv[1])`) is a continuous assignment, not a merge. With
//! foreign (VPI) code loaded the port keeps its own net, so a deposit on it
//! reaches the names joined to it below. It was renamed onto the parent's
//! bit, and the deposit reached only the unused port signal.

use xezim_core::ast::expr::ExprKind;

fn elaborate(src: &str, vpi: bool) -> xezim_core::ElaboratedModule {
    xezim_core::elaborate::set_vpi_net_drivers(vpi);
    let r = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    );
    xezim_core::elaborate::set_vpi_net_drivers(false);
    let (_, mut m) = r.unwrap_or_else(|e| panic!("elaboration failed: {e}"));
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

const SRC: &str = r#"
module inner(input wire q);
endmodule
module leaf(input wire p);
  inner i(.q(p));
endmodule
module top;
  wire t;
  wire [3:0] tv;
  leaf l0(.p(t));
  leaf l1(.p(tv[1]));
  leaf l2(.p(tv[2 +: 1]));
endmodule
"#;

#[test]
fn select_actual_keeps_the_port_net_with_vpi() {
    let m = elaborate(SRC, true);
    assert_eq!(source_of(&m, "l0.i.q").as_deref(), Some("t"));
    assert_eq!(source_of(&m, "l1.i.q").as_deref(), Some("l1.p"));
    assert_eq!(source_of(&m, "l2.i.q").as_deref(), Some("l2.p"));
}

#[test]
fn select_actual_is_renamed_without_vpi() {
    let m = elaborate(SRC, false);
    assert_eq!(source_of(&m, "l1.i.q").as_deref(), Some("<expr>"));
}
