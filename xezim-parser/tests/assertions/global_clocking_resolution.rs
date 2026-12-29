//! IEEE 1800-2023 §14.14: `$global_clock` is the event expression of the
//! `global clocking` of the design element.
//!
//! The parser dropped the `global` qualifier and left `$global_clock` as a
//! system call that the runtime answers with the constant 0, so
//! `@($global_clock)` never fired. An event term that names `$global_clock`
//! is now resolved while it is parsed to the edge and signal of the
//! declaration, wherever in the element that declaration sits.

use sv_parser::parse;

/// The parse result's text, its errors and the text of its warnings.
fn run(src: &str) -> (String, Vec<String>, Vec<String>) {
    let r = parse(src);
    (
        format!("{:?}", r.source),
        r.errors.iter().map(|e| format!("{e:?}")).collect(),
        r.warnings.iter().map(|w| format!("{w:?}")).collect(),
    )
}

#[test]
fn event_control_resolves_to_the_declared_edge_and_signal() {
    let (t, errors, warnings) = run(r#"
module m(input logic clk);
  int n = 0;
  global clocking gck @(negedge clk); endclocking
  always @($global_clock) n++;
endmodule
"#);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(!t.contains("$global_clock"), "the call is replaced: {t}");
    assert!(
        warnings.iter().all(|w| !w.contains("global_clock")),
        "{warnings:?}"
    );
    // The declaration's own edge and the always block's resolved one.
    assert!(t.matches("Negedge").count() >= 2, "{t}");
}

#[test]
fn a_use_before_the_declaration_resolves() {
    let (t, errors, _) = run(r#"
module m(input logic clk);
  int n = 0;
  always @($global_clock) n++;
  global clocking @(posedge clk); endclocking
endmodule
"#);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(!t.contains("$global_clock"), "{t}");
}

#[test]
fn an_assertion_clock_resolves() {
    let (t, errors, _) = run(r#"
module m(input logic clk, a, b);
  global clocking gck @(posedge clk); endclocking
  assert property (@($global_clock) a |-> b);
endmodule
"#);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(!t.contains("$global_clock"), "{t}");
}

#[test]
fn a_bare_signal_event_resolves_without_an_edge() {
    let (t, errors, _) = run(r#"
module m(input logic clk);
  int n = 0;
  global clocking gck @(clk); endclocking
  always @($global_clock) n++;
endmodule
"#);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(!t.contains("$global_clock"), "{t}");
}

#[test]
fn another_element_does_not_leak_its_declaration() {
    let (t, _, warnings) = run(r#"
module a(input logic clk);
  global clocking gck @(posedge clk); endclocking
endmodule
module b(input logic clk);
  int n = 0;
  always @($global_clock) n++;
endmodule
"#);
    assert!(t.contains("$global_clock"), "b stays unresolved");
    assert!(
        warnings.iter().any(|w| w.contains("no `global clocking`")),
        "{warnings:?}"
    );
}

#[test]
fn a_compound_event_resolves_to_its_terms() {
    let (t, errors, warnings) = run(r#"
module m(input logic clk1, clk2, en, d);
  int n = 0;
  global clocking gck @(posedge clk1 iff en or clk2); endclocking
  always @($global_clock iff d) if ($past_gclk(d)) n++;
endmodule
"#);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(!t.contains("$global_clock"), "{t}");
    assert!(
        warnings.iter().all(|w| !w.contains("global_clock")),
        "{warnings:?}"
    );
    // The guards of the declaration and of the use hold together.
    assert!(t.contains("LogAnd"), "{t}");
}

/// §16.9.4: a future sampled value function takes one edge of one signal.
#[test]
fn a_future_function_on_a_compound_event_is_reported() {
    let (_, _, warnings) = run(r#"
module m(input logic clk1, clk2, a);
  global clocking gck @(clk1 or clk2); endclocking
  assert property (@(posedge clk1) $future_gclk(a) |-> a);
endmodule
"#);
    assert!(
        warnings.iter().any(|w| w.contains("single edge on a simple signal")),
        "{warnings:?}"
    );
}

#[test]
fn two_global_clockings_in_one_element_are_an_error() {
    let (_, errors, _) = run(r#"
module m(input logic clk);
  global clocking g1 @(posedge clk); endclocking
  global clocking g2 @(negedge clk); endclocking
endmodule
"#);
    assert!(
        errors.iter().any(|e| e.contains("at most one global clocking")),
        "{errors:?}"
    );
}

#[test]
fn an_interface_and_a_program_have_their_own() {
    let (t, errors, _) = run(r#"
interface i(input logic clk);
  global clocking gck @(posedge clk); endclocking
  logic x;
  always @($global_clock) x <= 1;
endinterface
program p(input logic clk);
  global clocking gck @(negedge clk); endclocking
  initial @($global_clock) $display("tick");
endprogram
"#);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(!t.contains("$global_clock"), "{t}");
}

/// §14.14: global clocking may be declared in a checker, and the
/// checker's body resolves `$global_clock` to it — not to a declaration
/// of the module the checker is declared in.
#[test]
fn a_checker_has_its_own_global_clocking() {
    let (t, errors, warnings) = run(r#"
module m(input logic clk);
  global clocking gck @(posedge clk); endclocking
  checker chk;
    logic cclk;
    global clocking cc @(negedge cclk); endclocking
    int n = 0;
    cover property (@($global_clock) 1'b1) n++;
  endchecker
endmodule
"#);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(!t.contains("$global_clock"), "{t}");
    assert!(
        warnings.iter().all(|w| !w.contains("global_clock")),
        "{warnings:?}"
    );
    assert!(t.contains("Negedge"), "the checker's edge: {t}");
}

/// §14.14: a checker's global clocking does not leak into the enclosing
/// element, and a second declaration in one checker is an error.
#[test]
fn a_checkers_global_clocking_does_not_leak_and_is_unique() {
    let (t, _, warnings) = run(r#"
module m(input logic clk);
  checker chk;
    global clocking cc @(posedge clk); endclocking
  endchecker
  int n = 0;
  always @($global_clock) n++;
endmodule
"#);
    assert!(t.contains("$global_clock"), "the module use stays unresolved");
    assert!(
        warnings.iter().any(|w| w.contains("no `global clocking`")),
        "{warnings:?}"
    );
    let (_, errors, _) = run(r#"
checker chk(input logic clk);
  global clocking a @(posedge clk); endclocking
  global clocking b @(negedge clk); endclocking
endchecker
"#);
    assert!(
        errors.iter().any(|e| e.contains("at most one global clocking")),
        "{errors:?}"
    );
}
