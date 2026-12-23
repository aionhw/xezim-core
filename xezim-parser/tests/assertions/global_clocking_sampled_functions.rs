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

#[test]
fn future_gclk_functions_carry_the_global_clock() {
    let (t, errors, warnings) = run(r#"
module m(input logic clk, x);
  global clocking gck @(posedge clk); endclocking
  a1: assert property (@($global_clock) $rising_gclk(x) |-> $future_gclk(x));
  a2: assert property (@($global_clock) $falling_gclk(x) or $steady_gclk(x) or $changing_gclk(x));
endmodule
"#);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(warnings.iter().all(|w| !w.contains("global_clock")), "{warnings:?}");
    for f in ["$rising_gclk", "$future_gclk", "$falling_gclk", "$steady_gclk", "$changing_gclk"] {
        assert!(t.contains(&format!("\"{f}\"")), "{f}: {t}");
    }
    assert_eq!(t.matches("$__xz_clocking_arg").count(), 5, "{t}");
}

#[test]
fn future_gclk_functions_cannot_be_nested() {
    let nested = |body: &str| {
        run(&format!(
            "module m(input logic clk, a, b);\n  global clocking @(posedge clk); endclocking\n  \
             a1: assert property (@(posedge clk) {body});\nendmodule\n"
        ))
        .1
    };
    let errors = nested("$future_gclk(a || $rising_gclk(b))");
    assert!(errors.iter().any(|e| e.contains("shall not be nested")), "{errors:?}");
    // Side by side, or around a past function, they are legal.
    assert!(nested("$future_gclk(a) || $rising_gclk(b)").is_empty());
    assert!(nested("$future_gclk(a || $past_gclk(b))").is_empty());
}
