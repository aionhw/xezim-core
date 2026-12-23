//! IEEE 1800-2023 §18.5.3: a distribution item may be `default :/ w`, the
//! weight of every value no other item lists. It shall use `:/`, and a
//! distribution has at most one. It was a parse error.

use sv_parser::parse;

fn run(src: &str) -> (String, Vec<String>) {
    let r = parse(src);
    (
        format!("{:?}", r.source),
        r.errors.iter().map(|e| format!("{e:?}")).collect(),
    )
}

#[test]
fn a_default_item_is_a_whole_domain_range_with_a_default_weight() {
    let (t, errors) = run(
        "class C; rand bit [3:0] x;
           constraint c { x dist { 0 := 1, [8:9] :/ 2, default :/ 3 }; }
         endclass",
    );
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(t.matches("Default(").count(), 1, "{t}");
    assert_eq!(t.matches("Dollar").count(), 2, "{t}");
}

#[test]
fn a_default_item_needs_the_total_weight_operator() {
    let (_, errors) = run("class C; rand int x; constraint c { x dist { 0 := 1, default := 1 }; } endclass");
    assert!(errors.iter().any(|e| e.contains(":/ operator")), "{errors:?}");
}

#[test]
fn a_distribution_has_one_default_item_at_most() {
    let (_, errors) = run(
        "class C; rand int x; constraint c { x dist { default :/ 1, default :/ 2 }; } endclass",
    );
    assert!(errors.iter().any(|e| e.contains("at most one default")), "{errors:?}");
}
