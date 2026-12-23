//! IEEE 1800-2023 §7.4.2 / §23.3.3.5: an actual that adds its own unpacked
//! dimension to a typedef's (`row_t bus [0:1]`) hands one row to each instance
//! whose formal is that typedef (`input row_t p`).

use xezim_core::ast::expr::{ExprKind, Expression, NumberLiteral};

fn text(e: &Expression) -> String {
    match &e.kind {
        ExprKind::Ident(h) => h
            .path
            .iter()
            .map(|s| s.name.name.as_str())
            .collect::<Vec<_>>()
            .join("."),
        ExprKind::Index { expr, index } => format!("{}[{}]", text(expr), text(index)),
        ExprKind::Number(__nb) => {
            let NumberLiteral::Integer { value, .. } = &**__nb else { panic!() };
            value.clone()
        },
        ExprKind::Paren(inner) => text(inner),
        _ => "?".to_string(),
    }
}

#[test]
fn typedef_row_actual_splits_per_instance() {
    // The leftmost instance takes the leftmost row, whatever the direction.
    for (range, first, second) in [("0:1", 0, 1), ("1:0", 1, 0)] {
        let src = format!(
            "typedef logic [7:0] row_t [0:1];
module leaf(input row_t p); endmodule
module top;
  row_t bus [{range}];
  leaf u[0:1] (.p(bus));
endmodule"
        );
        let model = xezim_core::parse_and_elaborate_multi(
            &[src],
            Some("top"),
            &[],
            &["rows.sv".to_string()],
            &[],
        )
        .expect("elaborate")
        .1;
        let connections: Vec<_> = model
            .continuous_assigns
            .iter()
            .map(|ca| (text(&ca.lhs_expr()), text(&ca.rhs_expr())))
            .collect();
        for (instance, row) in [(0, first), (1, second)] {
            for element in [0, 1] {
                let pair = (
                    format!("u[{instance}].p[{element}]"),
                    format!("bus[{row}][{element}]"),
                );
                assert!(
                    connections.contains(&pair),
                    "{range}: missing {pair:?}: {connections:?}"
                );
            }
        }
    }
}
