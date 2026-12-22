//! `assign dst = sel ? a : b;` over unpacked arrays evaluates `sel` once and
//! drives each element of `dst` with one whole element (§11.4.11, §7.6, §10.3).
use xezim_core::ast::expr::{BinaryOp, ExprKind, Expression, NumberLiteral, UnaryOp};
use xezim_core::elaborate::ContinuousAssignment;

fn text(e: &Expression) -> String {
    match &e.kind {
        ExprKind::Ident(h) => {
            let names: Vec<_> = h.path.iter().map(|s| s.name.name.as_str()).collect();
            names.join(".")
        }
        ExprKind::Paren(x) => text(x),
        ExprKind::MemberAccess(m) => format!("{}.{}", text(&m.expr), m.member.name),
        ExprKind::StringLiteral(s) => format!("{s:?}"),
        ExprKind::Index { expr, index } => format!("{}[{}]", text(expr), text(index)),
        ExprKind::Number(n) => match &**n {
            NumberLiteral::Integer { value, .. } => value.to_string(),
            other => panic!("unexpected {other:?}"),
        },
        ExprKind::Unary {
            op: UnaryOp::BitXor,
            operand,
        } => format!("^{}", text(operand)),
        ExprKind::Binary { op, left, right } => {
            let op = match op {
                BinaryOp::Eq => "==",
                BinaryOp::CaseEq => "===",
                BinaryOp::CaseNeq => "!==",
                BinaryOp::LogAnd => "&&",
                BinaryOp::LogOr => "||",
                other => panic!("unexpected {other:?}"),
            };
            format!("({} {op} {})", text(left), text(right))
        }
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => format!("({} ? {} : {})", text(condition), text(then_expr), text(else_expr)),
        ExprKind::SystemCall(call) => format!("{}({})", call.name, text(&call.args[1])),
        other => panic!("unexpected {other:?}"),
    }
}

/// The drivers `assign` elaborates to.
fn drivers(assign: &str) -> Vec<String> {
    let source = format!(
        "module top; logic c, d; logic [7:0] a [0:1], b [1:0], o [0:1], s [0:3];
  logic [7:0] m [0:1][0:1], n [0:1][1:0], q [0:1][0:1]; wire [7:0] w [0:1];
  typedef logic [7:0] byt; typedef struct {{ byt a; string n; }} st; st t [1], u [1], v [1];
  function automatic logic f(logic x); return x; endfunction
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

/// The driver of an element that selects `first` or `second` on net `sel`:
/// one of them, or the default when `sel` is unknown and they differ.
fn select(sel: &str, first: &str, second: &str) -> String {
    let selected = format!("({sel} ? {first} : {second})");
    format!("((({sel} === x) && (^{selected} === x)) ? x : {selected})")
}

#[test]
fn a_predicate_is_evaluated_once_and_elements_pair_left_to_right() {
    assert_eq!(
        drivers("assign o = c ? a : (b);"),
        [
            "o$arraysel0 = (c ? 1 : 0)".to_string(),
            format!("o[0] = {}", select("o$arraysel0", "a[0]", "b[1]")),
            format!("o[1] = {}", select("o$arraysel0", "a[1]", "b[0]")),
        ],
    );
}

#[test]
fn the_target_and_the_sources_may_be_rows_slices_or_patterns() {
    assert_eq!(
        drivers("assign q[1] = (c ? '{8, 9} : m[1]);"),
        [
            "q$arraysel0 = (c ? 1 : 0)".to_string(),
            format!("q[1][0] = {}", select("q$arraysel0", "$__xz_type_cast(8)", "m[1][0]")),
            format!("q[1][1] = {}", select("q$arraysel0", "$__xz_type_cast(9)", "m[1][1]")),
        ],
    );
    assert_eq!(
        drivers("assign s[1:2] = c ? a : s[2:3];"),
        [
            "s$arraysel0 = (c ? 1 : 0)".to_string(),
            format!("s[1] = {}", select("s$arraysel0", "a[0]", "s[2]")),
            format!("s[2] = {}", select("s$arraysel0", "a[1]", "s[3]")),
        ],
    );
}

#[test]
fn a_row_matches_as_a_whole() {
    let selected = |a: String, b: String| format!("(q$arraysel0 ? {a} : {b})");
    let row = |i: usize| {
        let first = selected(format!("m[{i}][0]"), format!("n[{i}][1]"));
        let second = selected(format!("m[{i}][1]"), format!("n[{i}][0]"));
        let net = format!("q$arraysel{}", i + 1);
        [
            format!(
                "{net} = ((q$arraysel0 === x) && ((^{first} === x) || (^{second} === x)))"
            ),
            format!("q[{i}][0] = ({net} ? x : {first})"),
            format!("q[{i}][1] = ({net} ? x : {second})"),
        ]
    };
    let mut expected = vec!["q$arraysel0 = (c ? 1 : 0)".to_string()];
    expected.extend(row(0).into_iter().chain(row(1)));
    assert_eq!(drivers("assign q = c ? m : n;"), expected);
}

#[test]
fn a_structure_matches_as_a_whole_and_members_take_their_types_defaults() {
    let all = drivers("assign v = c ? t : u;");
    let ends = |target: &str, default: &str| {
        let driver = all.iter().find(|d| d.starts_with(target));
        let driver = driver.unwrap_or_else(|| panic!("{target} has no driver in {all:#?}"));
        assert!(driver.contains(&format!("(v$arraysel1 ? {default} : ")), "{driver}");
    };
    ends("v[0].a =", "x");
    ends("v[0].n =", "\"\"");
}

#[test]
fn a_nested_predicate_is_evaluated_only_when_its_operand_is() {
    let all = drivers("assign o = c ? a : d ? b : m[0];");
    assert_eq!(
        all[..2],
        [
            "o$arraysel0 = (c ? 1 : 0)",
            "o$arraysel1 = ((o$arraysel0 !== 1) ? (d ? 1 : 0) : 0)",
        ],
    );
    assert_eq!(all.len(), 4);
}

#[test]
fn each_net_element_keeps_a_driver_of_its_own() {
    let all = drivers("assign w = c ? a : b; assign w = d ? b : a;");
    let count = |prefix: &str| all.iter().filter(|d| d.starts_with(prefix)).count();
    assert_eq!((count("w$arraysel0 ="), count("w$arraysel1 =")), (1, 1));
    // The two drivers of an element resolve together, not against the array.
    for (element, sources) in [("w[0]", ["a[0]", "b[1]"]), ("w[1]", ["a[1]", "b[0]"])] {
        let driven: Vec<_> = all.iter().filter(|d| d.starts_with(element)).collect();
        assert!(!driven.is_empty(), "{element} has no driver in {all:#?}");
        assert!(sources.iter().all(|s| all.iter().any(|d| d.contains(s))));
    }
}

#[test]
fn a_conditional_of_scalars_is_left_alone() {
    assert_eq!(drivers("assign o[0] = c ? a[0] : b[0];"), ["o[0] = (c ? a[0] : b[0])"]);
}
