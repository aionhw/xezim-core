//! `assign dst = sel ? a : b;` over unpacked arrays selects per element
//! (§11.4.11, §7.6, §10.3).
use xezim_core::ast::expr::{ExprKind, Expression, NumberLiteral};
use xezim_core::elaborate::ContinuousAssignment;

/// `name[i][j]...`, a literal, or `c ? a : b` of these, as text.
fn text(e: &Expression) -> String {
    match &e.kind {
        ExprKind::Ident(h) => h.path.iter().map(|s| s.name.name.as_str()).collect(),
        ExprKind::Paren(x) => text(x),
        ExprKind::Index { expr, index } => format!("{}[{}]", text(expr), text(index)),
        ExprKind::Number(n) => match &**n {
            NumberLiteral::Integer { value, .. } => value.to_string(),
            other => panic!("unexpected {other:?}"),
        },
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => format!(
            "{} ? {} : {}",
            text(condition),
            text(then_expr),
            text(else_expr)
        ),
        other => panic!("unexpected {other:?}"),
    }
}

/// The drivers of `top`'s arrays `a`, `b`, `m`, `n` and `o` after expansion.
fn drivers(assign: &str) -> Vec<String> {
    let source = format!(
        "module top; logic c, d; logic [7:0] a [0:1], b [1:0], o [0:1], s [0:3];
  logic [7:0] m [0:1][0:1], n [0:1][1:0], q [0:1][0:1];
  {assign}
endmodule"
    );
    let design = xezim_core::parse_and_elaborate_multi(
        &[source],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    let show =
        |a: &ContinuousAssignment| format!("{} = {}", text(&a.lhs_expr()), text(&a.rhs_expr()));
    design.continuous_assigns.iter().map(show).collect()
}

#[test]
fn elements_pair_left_to_right() {
    assert_eq!(
        drivers("assign o = c ? a : (b);"),
        ["o[0] = c ? a[0] : b[1]", "o[1] = c ? a[1] : b[0]"],
    );
}

#[test]
fn a_branch_may_be_a_pattern_a_row_a_slice_or_a_conditional() {
    assert_eq!(
        drivers("assign o = (c ? '{8, 9} : m[1]);"),
        ["o[0] = c ? 8 : m[1][0]", "o[1] = c ? 9 : m[1][1]"],
    );
    assert_eq!(
        drivers("assign s[1:2] = c ? a : d ? b : s[2:3];"),
        [
            "s[1] = c ? a[0] : d ? b[1] : s[2]",
            "s[2] = c ? a[1] : d ? b[0] : s[3]",
        ],
    );
}

#[test]
fn every_dimension_is_expanded() {
    assert_eq!(
        drivers("assign q = c ? m : n;"),
        [
            "q[0][0] = c ? m[0][0] : n[0][1]",
            "q[0][1] = c ? m[0][1] : n[0][0]",
            "q[1][0] = c ? m[1][0] : n[1][1]",
            "q[1][1] = c ? m[1][1] : n[1][0]",
        ],
    );
}

#[test]
fn a_conditional_of_scalars_is_left_alone() {
    assert_eq!(
        drivers("assign o[0] = c ? a[0] : b[0];"),
        ["o[0] = c ? a[0] : b[0]"]
    );
}
