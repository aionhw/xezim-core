//! §10.9.1, §23.3.3: an unpacked-array port actual written as a replicated
//! or `default:` assignment pattern drives each element of the formal with
//! the pattern's item.

use xezim_core::ast::expr::{ExprKind, Expression};

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    let (_, mut m) = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate");
    m.materialize_pending();
    m
}

fn path_of(e: &Expression) -> String {
    match &e.kind {
        ExprKind::Ident(h) => h
            .path
            .iter()
            .map(|s| s.name.name.as_str())
            .collect::<Vec<_>>()
            .join("."),
        ExprKind::Index { expr, .. } => path_of(expr),
        _ => String::new(),
    }
}

/// The constant values driven on the elements of formal `port`, in the order
/// the connections were made, and how many connections there are.
fn driven(m: &xezim_core::ElaboratedModule, port: &str) -> Vec<Option<i64>> {
    m.continuous_assigns
        .iter()
        .filter(|ca| path_of(ca.lhs_expr().as_ref()) == port)
        .map(|ca| xezim_core::elaborate::const_eval_i64_with_params(ca.rhs_expr().as_ref(), None))
        .collect()
}

const DESIGN: &str = r#"
module m(input bit [7:0] p[3], input bit [7:0] q[2:0], input bit [7:0] r[2][2]);
endmodule
module top;
  m u1(.p('{default: 8'd7}), .q('{default: 8'd9}), .r('{default: 8'd3}));
  m u2(.p('{3{8'd12}}), .q('{3{8'd13}}), .r('{2{'{2{8'd4}}}}));
  m u3(.p('{1: 8'd5, default: 8'd1}), .q('{0: 8'd6, default: 8'd2}), .r('{default: 8'd0}));
endmodule
"#;

#[test]
fn default_pattern_drives_every_element() {
    let m = elaborate(DESIGN);
    assert_eq!(driven(&m, "u1.p"), [Some(7); 3]);
    assert_eq!(driven(&m, "u1.q"), [Some(9); 3]);
    assert_eq!(driven(&m, "u1.r"), [Some(3); 4]);
}

#[test]
fn replication_drives_every_element() {
    let m = elaborate(DESIGN);
    assert_eq!(driven(&m, "u2.p"), [Some(12); 3]);
    assert_eq!(driven(&m, "u2.q"), [Some(13); 3]);
}

#[test]
fn keyed_items_go_to_their_index() {
    let m = elaborate(DESIGN);
    // p[0:2] in ascending order, q[2:0] from its left bound.
    assert_eq!(driven(&m, "u3.p"), [Some(1), Some(5), Some(1)]);
    assert_eq!(driven(&m, "u3.q"), [Some(2), Some(2), Some(6)]);
}
