//! IEEE 1800-2023 §18.17.7: a randsequence production with a return type has
//! a value. `return expr;` in its code block sets the value and leaves the
//! production, and a code block of a rule that uses the production reads the
//! value through the production's name.
//!
//! The return type was parsed and dropped, and only a bare `return;` was
//! turned into the production-local return, so `return 5;` stayed a return
//! from the enclosing subroutine and ended the process.

use sv_parser::parse;

/// The debug form of the parsed module.
fn tree(src: &str) -> String {
    let r = parse(src);
    assert!(r.errors.is_empty(), "{:?}", r.errors);
    format!("{:?}", r.source.descriptions)
}

const TYPED: &str = r#"module t;
  int r = 0;
  initial randsequence(m)
    m : p { r = p; };
    int p : { return 5; };
  endsequence
endmodule
"#;

#[test]
fn a_typed_return_sets_the_value_and_leaves_the_production() {
    let t = tree(TYPED);
    assert!(!t.contains("Return(Some"), "a value return is left as a subroutine return: {t}");
    assert!(t.contains("RsReturn"), "{t}");
    assert!(t.contains("BlockingAssign"), "{t}");
}

/// The same rule with `p` untyped and a bare `return;`.
fn untyped() -> String {
    TYPED.replace("int p :", "p :").replace("return 5;", "return;")
}

#[test]
fn the_using_rule_declares_the_value_variable() {
    let count = |t: &str, what: &str| t.matches(what).count();
    let (typed, plain) = (tree(TYPED), tree(&untyped()));
    // One variable for `p`, and one assignment of the returned value to it.
    assert_eq!(count(&typed, "VarDecl {"), count(&plain, "VarDecl {") + 1, "{typed}");
    assert_eq!(count(&typed, "BlockingAssign {"), count(&plain, "BlockingAssign {") + 1, "{typed}");
}

/// Guard: a production without a return type declares no value, and its
/// bare `return;` still leaves only the production.
#[test]
fn an_untyped_production_declares_no_value() {
    let t = tree(&untyped());
    assert!(t.contains("RsReturn"), "{t}");
    assert!(!t.contains("Return(Some"), "{t}");
}
