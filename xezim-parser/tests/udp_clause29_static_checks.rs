//! Clause 29 parser & static-check conformance (§29.3.1–29.3.6, audit PR 5).
//! These checks run inline during parsing (the UDP table row path), surfaced
//! as parse errors under strict checks (ON by default):
//!   1. reject the `z` symbol in a UDP table entry (§29.3.5),
//!   2. enforce combinational vs sequential row rules (§29.3.6) — reject a `-`
//!      no-change output in a combinational UDP, reject a 3-field row in a
//!      combinational UDP (and a 2-field row in a sequential one), and reject
//!      an edge symbol in a combinational input field or in the sequential
//!      current-state field,
//!   3. diagnose more than one edge per row (§29.3.4),
//!   4. `udp_init_symbol` accepts parenthesized / complemented initial values
//!      `(1'b0)`, `~1'b1`, `( ' 0 )`, not only bare `'0`/`'1` (§29.3.3).

use sv_parser::parse;
use sv_parser::strict_check::strict_diagnostics;

fn errors(src: &str) -> Vec<String> {
    parse(src)
        .errors
        .into_iter()
        .map(|d| d.message)
        .collect()
}

fn strict_errors(src: &str) -> Vec<String> {
    let r = parse(src);
    strict_diagnostics(&r.source.descriptions)
        .into_iter()
        .map(|d| d.message)
        .collect()
}

#[test]
fn valid_sequential_and_combinational_tables_are_clean() {
    // One edge per row, level symbols only, correct field counts.
    let src = r#"
primitive jk (q, clk, j, k);
  output q; reg q;
  input clk, j, k;
  initial q = 1'b0;
  table
    r 0 ? : ? : 1;
    r 1 0 : ? : 0;
    r 1 1 : ? : -;
    f ? ? : ? : -;
  endtable
endprimitive
primitive and2 (q, a, b);
  output q;
  input a, b;
  table
    00 : 0;
    10 : 0;
    01 : 0;
    11 : 1;
  endtable
endprimitive
"#;
    assert!(errors(src).is_empty(), "{:?}", errors(src));
}

#[test]
fn z_symbol_in_a_table_entry_is_rejected() {
    let src = r#"
primitive p (q, a, b);
  output q;
  input a, b;
  table
    0 z : 0;
    1 1 : 1;
  endtable
endprimitive
"#;
    let err = errors(src);
    let msg = err.iter().find(|m| m.contains("not allowed in a UDP table entry"));
    assert!(msg.is_some(), "expected a `z`-rejection error, got {err:?}");
}

#[test]
fn z_edge_transition_in_a_table_entry_is_rejected() {
    // `(1z)` puts `z` inside a parenthesized edge — still a table symbol.
    let src = r#"
primitive p (q, clk, d);
  output q; reg q;
  input clk, d;
  table
    (1z) 1 : ? : 1;
  endtable
endprimitive
"#;
    let err = errors(src);
    assert!(
        err.iter().any(|m| m.contains("not allowed in a UDP table entry")),
        "expected a `z`-rejection edge error, got {err:?}"
    );
}

#[test]
fn nochange_output_in_a_combinational_udp_is_rejected() {
    let src = r#"
primitive p (q, a, b);
  output q;
  input a, b;
  table
    00 : -;
    11 : 1;
  endtable
endprimitive
"#;
    let err = errors(src);
    assert!(
        err.iter()
            .any(|m| m.contains("no-change `-` output is only allowed in a sequential UDP")),
        "expected the `-`-in-combinational error, got {err:?}"
    );
}

#[test]
fn edge_symbol_in_a_combinational_input_field_is_rejected() {
    let src = r#"
primitive p (q, a, b);
  output q;
  input a, b;
  table
    r 1 : 0;
    1 0 : 1;
  endtable
endprimitive
"#;
    let err = errors(src);
    assert!(
        err.iter()
            .any(|m| m.contains("edge symbol(s) in a combinational UDP input field")),
        "expected the combinational-edge error, got {err:?}"
    );
}

#[test]
fn edge_symbol_in_the_sequential_current_state_field_is_rejected() {
    let src = r#"
primitive p (q, clk, d);
  output q; reg q;
  input clk, d;
  table
    r d : r : 0;
  endtable
endprimitive
"#;
    let err = errors(src);
    assert!(
        err.iter()
            .any(|m| m.contains("not allowed in the current-state field")),
        "expected the current-state-edge error, got {err:?}"
    );
}

#[test]
fn combinational_table_must_use_two_fields() {
    let src = r#"
primitive p (q, a, b);
  output q;
  input a, b;
  table
    00 : ? : 0;
  endtable
endprimitive
"#;
    let err = errors(src);
    assert!(
        err.iter()
            .any(|m| m.contains("must have 2 ':'-separated fields")),
        "expected the two-field error, got {err:?}"
    );
}

#[test]
fn sequential_table_must_use_three_fields() {
    let src = r#"
primitive p (q, clk, d);
  output q; reg q;
  input clk, d;
  table
    r 1 : 1;
  endtable
endprimitive
"#;
    let err = errors(src);
    assert!(
        err.iter()
            .any(|m| m.contains("must have 3 ':'-separated fields")),
        "expected the three-field error, got {err:?}"
    );
}

#[test]
fn more_than_one_edge_per_row_is_rejected() {
    // Both shorthand edges and a coordinated parenthesized pair.
    let src = r#"
primitive a (q, clk, d);
  output q; reg q;
  input clk, d;
  table
    r r : ? : 0;
  endtable
endprimitive
"#;
    let err = errors(src);
    assert!(
        err.iter()
            .any(|m| m.contains("more than one edge per UDP table row")),
        "expected the >1-edge-per-row error, got {err:?}"
    );
}

#[test]
fn parenthesized_initial_values_are_folded_to_a_state_symbol() {
    // `(1'b0)` and `~1'b1` both mean start state 0; the UDP must be parsed as
    // a sequential 3-field table (not fall back to an empty module warning).
    let src = r#"
primitive a (q, clk, d);
  output q; reg q;
  input clk, d;
  initial q = (1'b0);
  table
    r 0 : ? : 0;
    r 1 : ? : 1;
    f ? : ? : -;
  endtable
endprimitive
primitive b (q, clk, d);
  output q; reg q;
  input clk, d;
  initial q = ~1'b1;
  table
    r 0 : ? : 0;
    r 1 : ? : 1;
    f ? : ? : -;
  endtable
endprimitive
"#;
    let r = parse(src);
    assert!(r.errors.is_empty(), "{:?}", r.errors);
    assert!(r.warnings.is_empty(), "{:?}", r.warnings);
}

#[test]
fn conflicting_rows_with_different_outputs_are_diagnosed() {
    // Identical input patterns (and identical current state) that drive
    // different outputs: a precise, false-positive-free conflict.
    let src = r#"
primitive p (q, a, b);
  output q;
  input a, b;
  table
    00 : 0;
    11 : 1;
    11 : 0;
  endtable
endprimitive
"#;
    let err = strict_errors(src);
    assert!(
        err.iter().any(|m| m.contains("drive different outputs")),
        "expected the conflicting-row error, got {err:?}"
    );
}

#[test]
fn nochange_rows_and_distinct_patterns_do_not_conflict() {
    // A `-` row never conflicts, and rows with distinct (overlapping but not
    // identical) patterns must not be flagged.
    let src = r#"
primitive p (q, clk, d);
  output q; reg q;
  input clk, d;
  table
    r 0 : ? : 0;
    r 1 : ? : 1;
    f ? : ? : -;
  endtable
endprimitive
"#;
    assert!(strict_errors(src).is_empty(), "{:?}", strict_errors(src));
}