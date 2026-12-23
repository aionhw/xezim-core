//! §10.3.2, §23.3.3: a concatenation on the left of a continuous assignment
//! drives each of its nets. When one of those nets has another driver, the
//! concatenation's value is staged in its own net and each part is assigned
//! from a slice of it, so the part joins that net's multi-driver resolution
//! instead of overwriting the other driver. Run-time values are pinned in
//! xezim's tests.
use xezim_core::ast::expr::ExprKind;
use xezim_core::elaborate::ContinuousAssignment;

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

fn concat_lhs_count(m: &xezim_core::ElaboratedModule) -> usize {
    fn is_concat(k: &ExprKind) -> bool {
        match k {
            ExprKind::Paren(x) => is_concat(&x.kind),
            ExprKind::Concatenation(_) => true,
            _ => false,
        }
    }
    m.continuous_assigns
        .iter()
        .filter(|ca| matches!(ca, ContinuousAssignment::Full(f) if is_concat(&f.lhs.kind)))
        .count()
}

#[test]
fn shared_net_in_concatenation_is_staged() {
    let m = elaborate(
        r#"
module top;
  wor  [1:0] A;
  wire [1:0] B;
  assign {A, B} = 4'b0110;
  assign A = 2'b10;
endmodule
"#,
    );
    assert_eq!(
        concat_lhs_count(&m),
        0,
        "concatenation LHS should be staged"
    );
    assert!(
        m.signals.keys().any(|k| k.starts_with("$__concat_driver_")),
        "stage net expected"
    );
}

#[test]
fn unshared_concatenation_stages_rhs_once() {
    let m = elaborate(
        r#"
module top;
  wire [1:0] A, B;
  assign {A, B} = 4'b0110;
endmodule
"#,
    );
    assert_eq!(concat_lhs_count(&m), 0);
    let stages: Vec<_> = m
        .signals
        .iter()
        .filter(|(name, _)| name.starts_with("$__concat_driver_"))
        .collect();
    assert_eq!(stages.len(), 1);
    assert_eq!(stages[0].1.width, 4);
}
