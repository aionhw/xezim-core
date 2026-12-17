//! IEEE 1800-2023 §16.9.4: the global clocking past sampled value functions
//! are defined as the sampled value functions clocked by the global clock:
//! `$past_gclk(v)` is `$past(v,,, @$global_clock)` and `$rose_gclk(v)` is
//! `$rose(v, @$global_clock)`, as are `$fell_gclk`, `$stable_gclk` and
//! `$changed_gclk`. They were kept as calls the runtime answers with 0.

use sv_parser::parse;

fn run(src: &str) -> (String, Vec<String>, Vec<String>) {
    let r = parse(src);
    (
        format!("{:?}", r.source),
        r.errors.iter().map(|e| format!("{e:?}")).collect(),
        r.warnings.iter().map(|w| format!("{w:?}")).collect(),
    )
}

#[test]
fn past_gclk_functions_become_sampled_functions_on_the_global_clock() {
    let (t, errors, warnings) = run(r#"
module m(input logic clk, x);
  global clocking gck @(posedge clk); endclocking
  always @($global_clock) begin
    if ($rose_gclk(x) || $fell_gclk(x) || $stable_gclk(x) || $changed_gclk(x)) ;
    if ($past_gclk(x)) ;
  end
endmodule
"#);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(warnings.iter().all(|w| !w.contains("global_clock")), "{warnings:?}");
    assert!(!t.contains("_gclk"), "every call is rewritten: {t}");
    for f in ["\"$rose\"", "\"$fell\"", "\"$stable\"", "\"$changed\"", "\"$past\""] {
        assert!(t.contains(f), "{f}: {t}");
    }
    // Each names the clock as a posedge (code 1) clocking argument.
    assert_eq!(t.matches("$__xz_clocking_arg").count(), 5, "{t}");
}

#[test]
fn an_explicit_global_clock_argument_resolves() {
    let (t, errors, warnings) = run(r#"
module m(input logic clk, x);
  global clocking @(negedge clk); endclocking
  always @(negedge clk) if ($rose(x, @$global_clock)) ;
endmodule
"#);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(warnings.iter().all(|w| !w.contains("global_clock")), "{warnings:?}");
    assert!(!t.contains("$global_clock"), "{t}");
    assert!(t.contains("$__xz_clocking_arg"), "{t}");
}

#[test]
fn without_a_global_clocking_the_call_is_kept_with_a_warning() {
    let (t, errors, warnings) = run(r#"
module m(input logic clk, x);
  always @(posedge clk) if ($rose_gclk(x)) ;
endmodule
"#);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(t.contains("$rose_gclk"), "{t}");
    assert!(warnings.iter().any(|w| w.contains("global_clock")), "{warnings:?}");
}
