//! IEEE 1800-2017 §23.2.2.4, §10.9.1: the default of an unpacked-array input
//! port is a constant expression of the child's scope: an assignment pattern
//! (ordered, replicated, `default:`) or an unpacked-array parameter. A
//! pattern was rejected ("must be a constant expression") and a parameter
//! was bound as its packed whole.

use xezim_core::ast::expr::{ExprKind, NumberBase, NumberLiteral};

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

/// The literal values driven into the elements of the unpacked port `port`,
/// in the order of their assignments.
fn element_values(m: &xezim_core::ElaboratedModule, port: &str) -> Vec<String> {
    m.continuous_assigns
        .iter()
        .filter_map(|ca| {
            let lhs = ca.lhs_expr();
            let ExprKind::Index { expr, .. } = &lhs.kind else {
                return None;
            };
            let ExprKind::Ident(h) = &expr.kind else {
                return None;
            };
            let name: Vec<&str> = h.path.iter().map(|s| s.name.name.as_str()).collect();
            if name.join(".") != port {
                return None;
            }
            match &ca.rhs_expr().kind {
                ExprKind::Number(__b0)
                    if let NumberLiteral::Integer { value, base, .. } = &**__b0 =>
                {
                    Some(match base {
                        NumberBase::Binary => u64::from_str_radix(value, 2).ok()?.to_string(),
                        _ => value.clone(),
                    })
                }
                _ => Some("<expr>".to_string()),
            }
        })
        .collect()
}

#[test]
fn assignment_pattern_defaults_elaborate() {
    let m = elaborate(
        r#"
module sub #(parameter CNT = 4) (
  input wire logic [7:0] cfg_ifg [CNT] = '{CNT{8'd12}},
  input wire logic [7:0] cfg_one [2]   = '{8'd1, 8'd2},
  input wire logic [7:0] cfg_dflt [3]  = '{default: 8'd7}
);
endmodule
module top;
  sub #(.CNT(5)) u ();
endmodule
"#,
    );
    assert_eq!(element_values(&m, "u.cfg_ifg"), ["12"; 5]);
    assert_eq!(element_values(&m, "u.cfg_one"), ["1", "2"]);
    assert_eq!(element_values(&m, "u.cfg_dflt"), ["7"; 3]);
}

#[test]
fn unpacked_parameter_default_elaborates_to_its_elements() {
    let m = elaborate(
        r#"
module sub #(parameter CNT = 4,
             parameter logic [7:0] DEF [CNT] = '{8'd10, 8'd20, 8'd30, 8'd40}) (
  input wire logic [7:0] p [CNT] = DEF
);
endmodule
module top;
  sub u ();
endmodule
"#,
    );
    assert_eq!(element_values(&m, "u.p"), ["10", "20", "30", "40"]);
}
