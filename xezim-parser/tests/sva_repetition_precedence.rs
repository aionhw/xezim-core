//! §16.9.2, A.2.10: `sequence_expr ::= expression_or_dist [boolean_abbrev]`,
//! so an unparenthesized repetition (`[*n]`, `[=n]`, `[->n]`, `[*]`, `[+]`)
//! applies to the whole expression before it: `a == b [*2]` is
//! `(a == b) [*2]`, not `a == (b [*2])`. The suffix still binds tighter than
//! `##`, so `p ##1 q [*2]` repeats `q` alone. The conditional, implication
//! and equivalence operators are expression operators too, so in a sequence
//! they bind tighter than the repetition and `##`. A `dist` operand
//! (`expression_or_dist`) is checked as `inside` (§16.14.2).

use sv_parser::ast::Description;
use sv_parser::ast::decl::ModuleItem;
use sv_parser::ast::expr::{ExprKind, Expression, NumberLiteral};

/// The grouping of the property `body` as an S-expression, with
/// parentheses dropped, so two bodies that group the same way compare equal.
fn shape(body: &str) -> String {
    let src = format!(
        "module m(input logic clk, a, b, c, x, y);\n  \
         property p; @(posedge clk) {body}; endproperty\nendmodule\n"
    );
    let r = sv_parser::parse(&src);
    assert!(
        r.errors.is_empty(),
        "`{body}` must parse, got: {:?}",
        r.errors
    );
    let Description::Module(module) = &r.source.descriptions[0] else {
        panic!()
    };
    for item in &module.items {
        if let ModuleItem::PropertyDeclaration(p) = item {
            return render(p.body.as_ref().expect("a property body"));
        }
    }
    panic!("`{body}`: no property");
}

fn render(e: &Expression) -> String {
    match &e.kind {
        ExprKind::Ident(h) => h.path.iter().map(|s| s.name.name.clone()).collect(),
        ExprKind::Number(__b) => match &**__b {
            NumberLiteral::Integer { value, .. } => value.clone(),
            _ => unreachable!("non-integer numeric literal in repetition"),
        },
        ExprKind::Dollar => "$".to_string(),
        ExprKind::Paren(inner) => render(inner),
        ExprKind::SvaClocked(__b0) => { let (body) = (&__b0.body); render(body) },
        ExprKind::Unary { op, operand } => format!("({op:?} {})", render(operand)),
        ExprKind::Binary { op, left, right } => {
            format!("({op:?} {} {})", render(left), render(right))
        }
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => format!(
            "(? {} {} {})",
            render(condition),
            render(then_expr),
            render(else_expr)
        ),
        ExprKind::Inside(__b1) => {let (expr, ranges) = (&__b1.expr, &__b1.ranges); 
            let ranges: Vec<String> = ranges.iter().map(render).collect();
            format!("(inside {} {})", render(expr), ranges.join(" "))
        }
        ExprKind::Range(lo, hi) => format!("[{}:{}]", render(lo), render(hi)),
        ExprKind::SystemCall(__b2) => {let (name, args) = (&__b2.name, &__b2.args); 
            let args: Vec<String> = args.iter().map(render).collect();
            format!("({name} {})", args.join(" "))
        }
        other => panic!("unexpected node {other:?}"),
    }
}

#[test]
fn repetition_applies_to_the_whole_expression() {
    for (bare, grouped) in [
        ("a == b [*2] |-> c", "(a == b) [*2] |-> c"),
        ("a == b [->1] |-> c", "(a == b) [->1] |-> c"),
        ("a == b [=1] |-> c", "(a == b) [=1] |-> c"),
        ("a && b [*1:2] |=> c", "(a && b) [*1:2] |=> c"),
        ("!a [*2] |-> c", "(!a) [*2] |-> c"),
        ("a | b ^ c [*2:$] ##1 x", "(a | b ^ c) [*2:$] ##1 x"),
        ("a + b == 2 [*2] |-> c", "(a + b == 2) [*2] |-> c"),
        ("x ? a : b [*2] |-> c", "(x ? a : b) [*2] |-> c"),
        ("a -> b [*2] |-> c", "(a -> b) [*2] |-> c"),
        ("a <-> b [=2] |-> c", "(a <-> b) [=2] |-> c"),
        ("$past(a) == b [*2] |-> c", "($past(a) == b) [*2] |-> c"),
        (
            "x throughout a == b [*2] |-> c",
            "x throughout ((a == b) [*2]) |-> c",
        ),
        ("x |-> ##1 a == b [*2]", "x |-> ##1 ((a == b) [*2])"),
        ("not a == b [*2]", "not ((a == b) [*2])"),
    ] {
        assert_eq!(shape(bare), shape(grouped), "`{bare}` vs `{grouped}`");
    }
}

#[test]
fn repetition_after_a_delay_repeats_the_right_operand() {
    for (bare, grouped) in [
        ("x ##1 b [*2] |-> c", "x ##1 (b [*2]) |-> c"),
        ("x ##1 a == b [*2] |-> c", "x ##1 ((a == b) [*2]) |-> c"),
        ("x ##1 a == b [->2] |-> c", "x ##1 ((a == b) [->2]) |-> c"),
        ("x [*2] ##1 y [*3] |-> c", "(x [*2]) ##1 (y [*3]) |-> c"),
    ] {
        assert_eq!(shape(bare), shape(grouped), "`{bare}` vs `{grouped}`");
    }
}

#[test]
fn plus_and_star_shorthands_parse() {
    // `[+]` is `[*1:$]` and `[*]` is `[*0:$]`.
    assert_eq!(shape("x [+] ##1 y |-> c"), shape("x [*1:$] ##1 y |-> c"));
    assert_eq!(
        shape("a ##1 x [*] ##1 y |-> c"),
        shape("a ##1 x [*0:$] ##1 y |-> c")
    );
    assert_eq!(shape("a == b [+] |-> c"), shape("(a == b) [*1:$] |-> c"));
}

#[test]
fn expression_operators_bind_tighter_than_a_delay() {
    for (bare, grouped) in [
        ("a ##1 x ? b : c |-> y", "a ##1 (x ? b : c) |-> y"),
        ("x ? a : b ##1 c |-> y", "(x ? a : b) ##1 c |-> y"),
        ("a -> b ##1 c |-> y", "(a -> b) ##1 c |-> y"),
        ("a ##1 b -> c |-> y", "a ##1 (b -> c) |-> y"),
        ("a <-> b ##1 c |-> y", "(a <-> b) ##1 c |-> y"),
        ("x ? a : y ? b : c", "x ? a : (y ? b : c)"),
        ("a -> b -> c", "a -> (b -> c)"),
    ] {
        assert_eq!(shape(bare), shape(grouped), "`{bare}` vs `{grouped}`");
    }
}

#[test]
fn dist_operand_is_checked_as_inside() {
    for (bare, grouped) in [
        ("a dist {0 := 1, 1 := 2}", "a inside {0, 1}"),
        ("a + b dist {[1:2] :/ 1}", "(a + b) inside {[1:2]}"),
        ("a dist {1} [*2] |-> c", "(a inside {1}) [*2] |-> c"),
        ("x ##1 a dist {1 := 1} ##1 y", "x ##1 (a inside {1}) ##1 y"),
        ("x |-> a ^ b dist {0}", "x |-> ((a ^ b) inside {0})"),
    ] {
        assert_eq!(shape(bare), shape(grouped), "`{bare}` vs `{grouped}`");
    }
}

/// An index or a part-select with a unary `+` stays a select.
#[test]
fn selects_are_not_repetitions() {
    let src = "module m; logic [7:0] v; int i; logic o;\n  \
               initial o = v[+1] | v[+i] | v[i +: 2] == 0;\nendmodule\n";
    let r = sv_parser::parse(src);
    assert!(r.errors.is_empty(), "got: {:?}", r.errors);
    assert!(!format!("{:?}", r.source).contains("$sva_rep"));
}
