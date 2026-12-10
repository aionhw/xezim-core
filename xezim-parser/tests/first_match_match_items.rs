//! IEEE 1800-2023 §16.9.7, §16.10: `first_match(sequence_expr {,
//! sequence_match_item})`.
//!
//! The match items were skipped by a balanced-parenthesis scan and dropped
//! from the AST, so an assignment to a sequence local variable (`x = 1`) or a
//! subroutine call never ran, and a property that read the variable failed.
//! They now wrap the `first_match` marker the way a parenthesized
//! `(seq, item)` is wrapped, so they run on the match `first_match` keeps.

use sv_parser::parse;

fn prop(body: &str) -> String {
    format!(
        r#"
module m(input logic clk, a, b);
  property p;
    int x;
    @(posedge clk) {body};
  endproperty
  ap: assert property (p);
endmodule
"#
    )
}

fn errors(src: &str) -> Vec<String> {
    parse(src).errors.iter().map(|e| format!("{e:?}")).collect()
}

/// The `Debug` text of the parsed design, in which a marker call appears as
/// its name.
fn ast_text(src: &str) -> String {
    let r = parse(src);
    assert!(r.errors.is_empty(), "{:?}", r.errors);
    format!("{:?}", r.source)
}

#[test]
fn match_item_assignment_is_kept_and_wraps_the_marker() {
    let t = ast_text(&prop("first_match(a ##0 b, x = 1) |-> (x == 1)"));
    let wrap = t.find("$sva_match").expect("match items are kept");
    let first = t.find("$sva_first_match").expect("first_match marker");
    assert!(wrap < first, "the match wraps first_match, not the other way round");
}

#[test]
fn several_items_assignments_calls_and_increments() {
    let src = prop("first_match(a ##1 b, x = 1, x++, $display(\"hit\")) |-> (x == 2)");
    assert!(errors(&src).is_empty(), "{:?}", errors(&src));
    let t = ast_text(&src);
    assert!(t.contains("$sva_match") && t.contains("$sva_first_match"));
}

#[test]
fn first_match_without_items_is_unchanged() {
    let t = ast_text(&prop("first_match(a ##1 b) |-> 1'b1"));
    assert!(t.contains("$sva_first_match"));
    assert!(!t.contains("$sva_match"), "no items, no match wrapper");
}
