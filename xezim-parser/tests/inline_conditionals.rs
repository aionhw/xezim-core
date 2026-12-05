//! IEEE 1800-2017 §22.6: `` `ifdef ``/`` `ifndef ``/`` `elsif ``/`` `else ``/
//! `` `endif `` may appear MID-LINE, not only at the start of a line.
//!
//! UVM 2020.3.1 writes
//!   `static `ifndef UVM_ENABLE_DEPRECATED_API local `endif bit m;`
//! The line-based directive resolver only recognised a directive at the start
//! of a line, so the inline form passed through verbatim and the parser choked
//! on the `local` keyword — the whole UVM 2020 package failed to compile.

use sv_parser::preprocess;

/// Collapse whitespace so the assertions don't depend on how the split lands.
fn norm(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[test]
fn inline_ifndef_keeps_the_body_when_the_macro_is_undefined() {
    let out = preprocess("static `ifndef FOO local `endif bit x;\n");
    assert!(
        norm(&out).contains("static local bit x ;") || norm(&out).contains("static local bit x;"),
        "inline `ifndef should keep `local` when FOO is undefined; got: {:?}",
        norm(&out)
    );
}

#[test]
fn inline_ifndef_drops_the_body_when_the_macro_is_defined() {
    let out = preprocess("`define FOO\nstatic `ifndef FOO local `endif bit x;\n");
    let n = norm(&out);
    assert!(
        n.contains("static bit x"),
        "expected `static bit x`, got: {:?}",
        n
    );
    assert!(
        !n.contains("local"),
        "`local` must be dropped when FOO is defined; got: {:?}",
        n
    );
}

#[test]
fn inline_ifdef_keeps_the_body_when_the_macro_is_defined() {
    let out = preprocess("`define FOO\nstatic `ifdef FOO local `endif bit x;\n");
    assert!(
        norm(&out).contains("static local bit x"),
        "got: {:?}",
        norm(&out)
    );
}

#[test]
fn inline_conditional_inside_a_string_is_not_treated_as_a_directive() {
    // A backtick inside a string literal is data, not a directive.
    let out = preprocess("string s = \"a `ifndef b\";\nint y;\n");
    assert!(
        norm(&out).contains("`ifndef"),
        "string content must be preserved: {:?}",
        norm(&out)
    );
}

#[test]
fn a_conditional_in_a_define_body_is_not_split() {
    // The `ifdef inside a macro BODY belongs to the body; splitting it at
    // define time would break the `define. The pre-pass must leave the define
    // line untouched, so code AFTER it preprocesses cleanly. (Whether xezim
    // then resolves a body conditional on expansion is a separate matter and
    // not what this fix touches.)
    let out = preprocess("`define PICK `ifdef FOO 1 `else 2 `endif\nint after = 7;\n");
    assert!(
        norm(&out).contains("int after = 7"),
        "a `define with an inline conditional in its body must not disturb later code: {:?}",
        norm(&out)
    );
}

#[test]
fn sv2023_ifdef_boolean_expressions() {
    let src = "\
`define A
module top;
  initial begin
`ifdef (A)
    keep_paren_a();
`endif
`ifdef (!B)
    keep_not_b();
`endif
`ifdef (A && !B)
    keep_and_not();
`else
    drop_else();
`endif
`ifdef(A && !B)
    keep_no_space();
`endif
`ifdef (A || B)
    keep_or();
`endif
`ifndef (A && B)
    keep_ifndef_expr();
`endif
`ifdef (A && B)
    drop_if();
`elsif (B -> A)
    keep_elsif_implies();
`endif
`ifdef (A <-> !B)
    keep_equiv();
`endif
`ifdef ((B || A) && !(B || C))
    keep_nested();
`endif
`ifdef (A || B && C)
    keep_prec();
`endif
`ifdef (A && !B) // trailing comment
    keep_trailing_comment();
`endif
`ifdef (A /* inner */ && !B) /* trailing block */
    keep_block_comment();
`endif
    static `ifdef (A && !B) local `endif bit x;
  end
endmodule
";
    let out = norm(&preprocess(src));
    for expected in [
        "keep_paren_a",
        "keep_not_b",
        "keep_and_not",
        "keep_no_space",
        "keep_or",
        "keep_ifndef_expr",
        "keep_elsif_implies",
        "keep_equiv",
        "keep_nested",
        "keep_prec",
        "keep_trailing_comment",
        "keep_block_comment",
        "static local bit x",
    ] {
        assert!(out.contains(expected), "missing `{expected}` in {out:?}");
    }
    for forbidden in ["drop_else", "drop_if", "(A && B)"] {
        assert!(!out.contains(forbidden), "unexpected `{forbidden}` in {out:?}");
    }
}

#[test]
fn sv2023_ifdef_right_assoc_implies_and_invalid_exprs() {
    // IEEE 1800-2023 §22.6 / Table 11-2: `->` is right-associative, so
    // `A -> B -> B` == `A -> (B -> B)` == true when A is defined and B is not.
    // Unclosed or malformed expressions safely evaluate to false.
    let src = "\
`define A
`ifdef (A -> B -> B)
keep_right_assoc();
`endif
`ifdef (A
drop_unclosed();
`endif
`ifdef ()
drop_empty();
`endif
`ifdef (A B)
drop_trailing_garbage();
`endif
";
    let out = norm(&preprocess(src));
    assert!(out.contains("keep_right_assoc"), "got: {out:?}");
    for forbidden in ["drop_unclosed", "drop_empty", "drop_trailing_garbage"] {
        assert!(!out.contains(forbidden), "unexpected `{forbidden}` in {out:?}");
    }
}
