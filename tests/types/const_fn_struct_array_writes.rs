//! IEEE 1800-2023 §13.4.3, §7.4.1, §7.2, §11.5.1: a variable of a constant
//! function whose type is a packed array of structures named by a typedef
//! (`r_t [2:0]`, or a typedef of it) has all of its elements, as a formal, a
//! local or the function's result. It was one element wide: a function read
//! 0 in the others, and a parameter set from a function that fills such an
//! array (`m[i] = '{…}`) was zeros.
//!
//! A function with a variable that the evaluator does not read as declared
//! (a signed member, a member with elements) is left to the run time.
//!
//! Every expected value agrees with the run-time value of Verilator 5.046,
//! but for two that follow §11.5.1 and §11.4.3 instead: it writes a part of
//! the array at an index that is x or out of range, and a step of a variable
//! with x bits gives it a known value there. It has no x or z for the tests
//! that are about them, which follow §6.11.2 and §7.2.1.

const TYPES: &str = "\
  typedef struct packed { logic v; logic [7:0] a; } r_t;
  typedef r_t [2:0] map_t;
  typedef r_t [0:2] up_t;
  typedef r_t [4:2] high_t;
  typedef r_t [-1:-3] below_t;
  typedef enum logic [1:0] { OFF, SLOW, FAST = 3 } mode_t;
  typedef struct packed { mode_t k; r_t r; logic [3:0] z; } n_t;
  typedef enum bit [1:0] { NO, ONE, ALL = 3 } two_t;
  typedef struct packed { bit [7:0] a; } bits_t;
  typedef bits_t [2:0] all_t;
  typedef struct packed { bit [3:0] b; logic [3:0] l; } mix_t;
  typedef mix_t [1:0] mixes_t;
  typedef struct packed { two_t e; bits_t n; mix_t m; logic v; } in_t;
  typedef in_t [0:1] ins_t;
  typedef bit [3:0] row_t [2];
  function automatic int twice(int n); return 2 * n; endfunction
  function automatic logic [3:0] high(mixes_t m); return m[1].b; endfunction
  function automatic mixes_t same(mixes_t m); return m; endfunction
  function automatic logic [3:0] low(mix_t k); return k.l; endfunction
  function automatic map_t next(map_t m); m[1] = m[0]; return m; endfunction
  function automatic logic [7:0] sum(r_t r); return r.a + r.v; endfunction
  function automatic r_t up(r_t r); return {r.v, r.a + 8'd1}; endfunction
  function automatic int bits(logic [7:0] m); return m[1] * 10 + m[2]; endfunction
  function automatic int ones(int n);
    logic [8:0] v; int c; v = n; c = 0;
    for (int i = 0; i < 9; i++) if (v[i]) c += 1;
    return c;
  endfunction
  function automatic int total(map_t m);
    int s; s = 0;
    for (int i = 0; i < 3; i++) if (m[i].v) s += m[i].a;
    return s;
  endfunction
";

fn elaborate(src: String) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(&[src.clone()], Some("top"), &[], &["top.sv".into()], &[])
        .unwrap_or_else(|e| panic!("{e}\n{src}"))
        .1
}

/// Check the parameters set from calls with 3 of functions that `cases` gives
/// (result type, body, value); `@` in a body is the result variable.
fn check(cases: &[(&str, &str, u128)]) {
    let cases = cases.iter().map(|(ty, body, want)| {
        let want = format!("{want:b}");
        [ty, "int n", body, "3", &want].map(String::from)
    });
    check_calls(&cases.collect::<Vec<_>>());
}

/// The same for calls with other formals and actuals. Each case is the result
/// type, the formals, the body, the actuals and the value's digits; the
/// functions are declared in a package, in the top module and in an instance.
fn check_calls(cases: &[[String; 5]]) {
    let mut functions = String::new();
    let mut calls = String::new();
    for (i, [ty, formals, body, actuals, _]) in cases.iter().enumerate() {
        let body = body.replace('@', &format!("f{i}"));
        functions += &format!("  function automatic {ty} f{i}({formals}); {body} endfunction\n");
        calls += &format!("  localparam {ty} L{i} = f{i}({actuals});\n");
    }
    for (scope, prefix, src) in [
        (
            "package",
            "",
            format!(
                "package p;\n{TYPES}{functions}endpackage\nmodule top; import p::*;\n{calls}endmodule\n"
            ),
        ),
        (
            "top module",
            "",
            format!("module top;\n{TYPES}{functions}{calls}endmodule\n"),
        ),
        (
            "instance",
            "u.",
            format!(
                "module kid;\n{TYPES}{functions}{calls}endmodule\nmodule top; kid u(); endmodule\n"
            ),
        ),
    ] {
        let m = elaborate(src);
        for (i, [ty, formals, body, actuals, want]) in cases.iter().enumerate() {
            let got = m.parameters.get(&format!("{prefix}L{i}"));
            let got = got.map(|v| v.to_bin_string()).unwrap_or_default();
            assert_eq!(
                got,
                format!("{want:0>0$}", got.len()),
                "{scope}: {ty} f({formals}); {body} with {actuals}"
            );
        }
    }
}

/// §10.9.2: a pattern for an element, with calls and conditions among its
/// items, in a descending, an ascending and a high range.
#[test]
fn patterns_for_an_element() {
    check(&[
        (
            "map_t",
            "map_t m; m = '0; m[n - 1] = '{v: n > 2, a: twice(n) + (n > 5 ? 1 : 2)}; return m;",
            0x4200000,
        ),
        (
            "map_t",
            "map_t m; m = '1; for (int k = 0; k < 2; k++) m[1 + k] = '{a: twice(8'(4 + k)), v: k == 1}; return m;",
            0x42811ff,
        ),
        (
            "n_t [1:0]",
            "n_t [1:0] m; for (int k = 0; k < 2; k++) m[k] = '{k: mode_t'(1 + k), r: {1'b1, 8'(twice(k))}, z: '1}; return m;",
            0x2817b00f,
        ),
        (
            "map_t",
            "map_t m; m = '1; m[1] = '{0, twice(n)}; return m;",
            0x7fc0dff,
        ),
        ("map_t", "@ = '0; @[1] = '{v: 1, a: sum(9'h1f0)};", 0x3e200),
        ("up_t", "@ = '1; @[0] = '{v: 1, a: n};", 0x40fffff),
        ("high_t", "@ = '1; @[4] = '{v: 0, a: n}; @[2] = 7;", 0xffe07),
    ]);
}

/// Whole elements, the variable in a copy, a fill, a concatenation, a slice,
/// a shift and `$bits`, and its members read.
#[test]
fn whole_variables() {
    check(&[
        (
            "map_t",
            "map_t m; map_t k; m = 27'h5a3c917; k = m; return k;",
            0x5a3c917,
        ),
        ("map_t", "map_t m; m = '1; return m;", 0x7ffffff),
        (
            "map_t",
            "map_t m = 27'h5a3c917; m = {m[0], m[2], m[1]}; return m;",
            0x45ed1e4,
        ),
        (
            "logic [17:0]",
            "map_t m; m = 27'h5a3c917; return m[2:1];",
            0x2d1e4,
        ),
        (
            "map_t",
            "map_t m; m = 27'h5a3c917; m = m << 4; return m;",
            0x23c9170,
        ),
        ("int", "map_t m; m = 0; return $bits(m);", 27),
        (
            "int",
            "map_t m; m = 27'h5a3c917; return m[2].v * 1000 + m[1].a;",
            1228,
        ),
        (
            "int",
            "map_t m; mode_t k; r_t r; m = 27'h5a3c917; k = FAST; r = m[k - 1]; return r.a;",
            0x68,
        ),
    ]);
}

/// The variable, or an element of it, passed to another function.
#[test]
fn arguments_and_results() {
    check(&[
        (
            "map_t",
            "map_t m; m = 27'h5a3c917; return next(m);",
            0x5a22f17,
        ),
        (
            "logic [7:0]",
            "map_t m; m = 27'h5a3c917; return sum(m[1]);",
            0xe5,
        ),
        ("map_t", "return next(next(27'h5a0ff));", 0x5feff),
        ("int", "map_t m; m = 27'h5a3c917; return total(m);", 355),
    ]);
}

/// A function that is given such an array by a parameter's value.
#[test]
fn an_argument_in_a_parameter_value() {
    let src = format!(
        "module top;\n{TYPES}
  localparam map_t M = 27'h5a3c917;
  localparam int A = total(M), B = total(27'h5a3c917), C = bits(M[0]);
  localparam map_t N = next(M);
endmodule
"
    );
    let m = elaborate(src);
    let value = |n: &str| m.parameters.get(n).and_then(|v| v.to_u64());
    assert_eq!(
        ["A", "B", "C", "N"].map(value),
        [Some(355), Some(355), Some(11), Some(0x5a22f17)]
    );
}

/// §10.9.1, §13.5: a pattern as the actual of such an array stands for all of
/// its elements, also for a function that does not read them.
#[test]
fn a_pattern_as_an_argument() {
    let calls = [
        ("seven('{default: '1})", 7),
        ("seven('{'{1, 2}, '{1, 3}, '{1, 4}})", 7),
        ("seven('{default: '0})", 7),
        ("seven(M)", 7),
        ("beside('{default: '1}, '{1, 6})", 6),
        ("total('{default: '1})", 765),
        ("total('{'{1, 2}, '{1, 3}, '{1, 4}})", 9),
        ("total('{2: '{1, 2}, 0: '{a: 9, v: 1}, default: '0})", 11),
        ("total('{default: '{1, W}})", 12),
        ("total('{default: '0})", 0),
        ("total(M)", 355),
        ("last('{'{1, 2}, '{1, 3}, '{1, 4}})", 2),
        ("last_up('{'{1, 2}, '{1, 3}, '{1, 4}})", 4),
    ];
    let functions = "
  function automatic int seven(map_t m); return 7; endfunction
  function automatic int beside(map_t m, r_t r); return r.a; endfunction
  function automatic int last(map_t m); return m[2].a; endfunction
  function automatic int last_up(up_t m); return m[2].a; endfunction
";
    let mut items = String::from("  localparam int W = 4;\n");
    for (i, (call, want)) in calls.iter().enumerate() {
        items += &format!(
            "  localparam int L{i} = {call};\n  if ({call} == {want}) begin : g{i} logic hit; end\n"
        );
    }
    let own = format!("{TYPES}{functions}  localparam map_t M = 27'h5a3c917;\n");
    for (prefix, src) in [
        (
            "",
            format!("package p;\n{own}endpackage\nmodule top; import p::*;\n{items}endmodule\n"),
        ),
        ("", format!("module top;\n{own}{items}endmodule\n")),
        (
            "u.",
            format!("module kid;\n{own}{items}endmodule\nmodule top; kid u(); endmodule\n"),
        ),
    ] {
        let m = elaborate(src.clone());
        for (i, (call, want)) in calls.iter().enumerate() {
            let got = m.parameters.get(&format!("{prefix}L{i}"));
            assert_eq!(got.and_then(|v| v.to_i64()), Some(*want), "{call} in {src}");
            let hit = m.signals.contains_key(&format!("{prefix}g{i}.hit"));
            assert!(hit, "if ({call}) in {src}");
        }
    }
}

/// §26.3: the formal's type is read in the function's package. The caller
/// does not see the parameter `N`, and has its own `zero` and `three`. In a
/// generate condition of an instance `$clog2(N)` has no value yet: the call is
/// evaluated as it was, right when it does not depend on the array.
#[test]
fn a_pattern_for_a_type_of_another_scope() {
    let formals = [
        ("r_t [$clog2(N)-1:0] m", ""),
        ("map_t m, logic [7:zero(1)] x = 0", ""),
        ("r_t [three(1)-1:0] m", ""),
        (
            "map_t m, logic [7:$clog2(N)-3] x = 0",
            "localparam int N = 16;",
        ),
    ];
    for (formal, own) in formals {
        let items = format!(
            "  function automatic int zero(int n); return 1; endfunction
  function automatic int three(int n); return 2; endfunction
  {own}
  localparam int A = p::used('{{'{{1, 2}}, '{{1, 3}}, '{{1, 4}}}}), B = p::seven('{{default: '1}});
  if (p::used('{{default: '1}}) == 765) begin : g logic hit; end
  if (p::seven('{{default: '1}}) == 7) begin : h logic hit; end
"
        );
        let src = format!(
            "package p;\n{TYPES}
  parameter int N = 8;
  function automatic int zero(int n); return 0; endfunction
  function automatic int three(int n); return 3; endfunction
  function automatic int used({formal});
    int s; s = 0;
    for (int i = 0; i < 3; i++) if (m[i].v) s += m[i].a;
    return s;
  endfunction
  function automatic int seven({formal}); return 7; endfunction
endpackage
module kid;\n{items}endmodule
module top;\n{items}  kid u ();\nendmodule
"
        );
        let m = elaborate(src.clone());
        for scope in ["", "u."] {
            let value = |n: &str| {
                m.parameters
                    .get(&format!("{scope}{n}"))
                    .and_then(|v| v.to_i64())
            };
            assert_eq!(
                ["A", "B"].map(value),
                [Some(9), Some(7)],
                "{scope} in {src}"
            );
            let hit = |n: &str| m.signals.contains_key(&format!("{scope}{n}.hit"));
            assert!(hit("h"), "generate if h of {scope} in {src}");
            let no_value = scope == "u." && formal.contains("$clog2");
            assert!(hit("g") || no_value, "generate if g of {scope} in {src}");
        }
    }
}

/// §23.9: a vector of a called function that has the name of the caller's
/// array is not one: its index selects a bit.
#[test]
fn a_vector_named_like_the_callers_array() {
    check(&[
        ("int", "map_t m; m = '0; m[0] = 2; return bits(m[0]);", 10),
        (
            "int",
            "map_t v; v = 27'h5a3c917; v[1] = 5; return ones(v[1]) * 100 + v[2].a;",
            304,
        ),
    ]);
}

/// §10.9.1, §13.4.3: a call in an item of a pattern for a whole variable or
/// for the result is evaluated with the types that the function sees. It gave
/// 0, or a wrong value for a formal that is a structure.
#[test]
fn a_call_in_a_pattern_item() {
    check(&[
        (
            "map_t",
            "map_t m = '{'{1, sum('{1, 8'd4})}, '{0, sum(9'd7)}, '0}; return m;",
            0x105 << 18 | 7 << 9,
        ),
        (
            "map_t",
            "map_t m = '{up('{1, 8'd4}), up(up(9'd7)), up('{v: 0, a: n})}; return m;",
            0x105 << 18 | 9 << 9 | 4,
        ),
        (
            "map_t",
            "return '{'{v: 0, a: sum('{v: 1, a: 8'd2})}, '0, up('{1, 8'd4})};",
            3 << 18 | 0x105,
        ),
        ("map_t", "@ = '{'0, up('{1, n}), '0};", 0x104 << 9),
        (
            "r_t",
            "map_t m; r_t r = '{1, sum('{1, 8'd4})}; m = '0; m[0] = r; return m[0];",
            0x105,
        ),
        (
            "int",
            "map_t m = '{'0, up('{1, n}), up('{1, 8'd4})}; return total(m);",
            9,
        ),
    ]);
}

/// §11.5.1: a write where the index is out of range or x has no effect.
/// Verilator has no x, and writes another element for a negative index.
#[test]
fn an_index_out_of_range() {
    check(&[
        (
            "map_t",
            "map_t m; int i; m = 27'h5a3c917; i = 3; m[i] = '1; m[i] = '{1, 2}; return m;",
            0x5a3c917,
        ),
        (
            "map_t",
            "map_t m; int i; m = 27'h5a3c917; i = -1; m[i] = '1; return m;",
            0x5a3c917,
        ),
        (
            "map_t",
            "map_t m; logic [1:0] k; m = 27'h5a3c917; k = 'x; m[k] = '0; return m;",
            0x5a3c917,
        ),
        (
            "map_t",
            "map_t m; logic [1:0] k; m = 27'h5a3c917; k = 2'bz1; m[k] = '0; m[2'b0x] = '{1, 2}; return m;",
            0x5a3c917,
        ),
    ]);
}

/// §11.5.1: every bit of an index counts, and its sign only when it is signed.
#[test]
fn an_index_wider_than_the_array_needs() {
    check(&[
        (
            "map_t",
            "map_t m; m = 27'h5a3c917; m[72'h100000000000000000] = '{1, 2}; return m;",
            0x5a3c917,
        ),
        (
            "map_t",
            "map_t m; logic [71:0] k; m = 27'h5a3c917; k = 72'h100000000000000001; m[k] = '0; return m;",
            0x5a3c917,
        ),
        (
            "map_t",
            "map_t m; logic [71:0] k; m = 27'h5a3c917; k = 1; m[k] = '{1, 2}; return m;",
            0x5a20517,
        ),
        (
            "below_t",
            "below_t m; logic [63:0] k; m = 27'h5a3c917; k = 64'hfffffffffffffffe; m[k] = '{1, 2}; return m;",
            0x5a3c917,
        ),
        (
            "below_t",
            "below_t m; logic signed [71:0] k; m = 27'h5a3c917; k = -2; m[k] = '{1, 2}; return m;",
            0x5a20517,
        ),
        (
            "below_t",
            "below_t m; int k; m = 27'h5a3c917; k = -2; m[k] = '{1, 2}; return m;",
            0x5a20517,
        ),
    ]);
}

/// §6.21: blocks may declare variables with one name, also a formal's. When
/// their types differ, in the bounds or the state too, the call is evaluated
/// as it was, here right; with one type it has the whole array.
#[test]
fn variables_with_one_name() {
    let mut wrong = Vec::new();
    for (formal, body, want) in [
        (
            "logic [3:0]",
            "if (m[2].v) begin logic [4:1] w; w = 4'b0010; if (!w[2]) return 1; end return 2;",
            2,
        ),
        (
            "int",
            "if (m[2].v) begin logic [31:0] w; w = 'x; w++; if (w !== 32'bx) return 1; end return 2;",
            2,
        ),
        (
            "int",
            "if (m[2].v) begin logic [4:1] k; k = 4'b0010; if (!k[2]) return 1; end\n\
             if (m[1].v) begin logic [3:0] k; k = 1; end return 2;",
            2,
        ),
        (
            "int",
            "if (m[1].v) begin logic [3:0] k; k = 1; end\n\
             if (m[2].v) begin logic [4:1] k; k = 4'b0010; if (!k[2]) return 1; end return 2;",
            2,
        ),
        (
            "int",
            "if (m[2].v) begin r_t k; k = '{1, 5}; if (k.a != 5) return 1; end\n\
             if (m[1].v) begin logic [8:0] k; k = 9'h1ff; if (k[8:1] != 255) return 1; end return 2;",
            2,
        ),
        (
            "logic [3:0]",
            "begin logic [3:0] w; w = 9; if (w[3]) return m[2].a; end return 2;",
            5,
        ),
        (
            "int",
            "int s; s = 0; for (int i = 0; i < 3; i++) s += m[i].a;\n\
             for (int i = 0; i < 3; i++) begin r_t k; k = m[i]; s += k.v; end\n\
             begin r_t k; k = m[2]; s += k.a; end return s;",
            20,
        ),
    ] {
        let src = format!(
            "package p;\n{TYPES}
  function automatic int f(map_t m, {formal} w); {body} endfunction
endpackage
module top;
  localparam int A = p::f({{9'h105, 9'h104, 9'h103}}, 3);
endmodule
"
        );
        let m = elaborate(src);
        let got = m.parameters.get("A").and_then(|v| v.to_i64());
        if got != Some(want) {
            wrong.push(format!("{got:?} for {want}: {formal} w; {body}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// §11.4.2, §11.4.3: a step keeps the width and the sign of a variable beside
/// such an array, and makes one with x bits x.
#[test]
fn a_step_of_another_variable() {
    check(&[
        (
            "int",
            "map_t m; logic [2:0] c; m = '0; c = 0; c--; m[1] = 1; return c + m[1];",
            8,
        ),
        (
            "int",
            "map_t m; int c; m = '0; c = -5; c++; m[1] = 1; return c / 2 < 0 ? m[1] : 0;",
            1,
        ),
        (
            "int",
            "map_t m; logic [71:0] w; m = '0; w = 0; w--; m[1] = 1; return 4 * w[71] + 2 * (w > 1) + m[1];",
            7,
        ),
        (
            "logic [71:0]",
            "map_t m; logic [71:0] w; m = '0; w = 72'h800000000000000000; w++; return w;",
            0x800000000000000001,
        ),
        (
            "logic [71:0]",
            "map_t m; logic [71:0] w; m = '0; w = 72'h800000000000000000; --w; return w;",
            0x7fffffffffffffffff,
        ),
        (
            "logic [71:0]",
            "map_t m; logic [71:0] w; m = '0; w = '1; ++w; return w;",
            0,
        ),
        (
            "logic [63:0]",
            "map_t m; longint w; m = '0; w = 64'h7fffffffffffffff; w++; return w;",
            0x8000000000000000,
        ),
        (
            "logic [63:0]",
            "map_t m; longint w; m = '0; w = 64'h8000000000000000; w--; return w;",
            0x7fffffffffffffff,
        ),
        (
            "int",
            "map_t m; int c; m = '0; c = 0;\n\
             for (logic [71:0] w = 72'h800000000000000001; w > 72'h7ffffffffffffffffe; w--) c++;\n\
             return c;",
            3,
        ),
        (
            "int",
            "map_t m; logic [3:0] w; m = '0; w = 4'b1x01; w++; return w === 4'bxxxx ? 1 : 2;",
            1,
        ),
        // §6.11.2: a two-state variable holds 0 for an x.
        ("int", "map_t m; int k; m = '0; k = 'x; k++; return k;", 1),
        (
            "int",
            "map_t m; bit [3:0] k; m = '0; k = 4'b1x01; --k; return k;",
            8,
        ),
        ("int", "map_t m; m = '0; @ = 'x; @++; return @;", 1),
    ]);
}

/// §6.11.2, §7.2.1: an x or z becomes 0 in a two-state variable, on every way
/// in, and in a two-state member of a structure that also has four-state ones,
/// when a pattern or an assignment writes the member.
#[test]
fn x_and_z_stored_in_two_state_bits() {
    check_x_and_z(
        "
    // Formals: a pattern, a plain value, a vector and an unpacked array.
    all_t | all_t m | return m; | '{'{a: '#}, '{8'h1#}, '{a: 2}} | 000000000001000000000010
    all_t | all_t m | return m; | 24'h##1#02 | 000000000001000000000010
    mixes_t | mixes_t m | return m; | '{'{b: '#, l: '#}, '{4'b1#01, 4'b1#01}} | 0000####10011#01
    logic [3:0] | bit [3:0] w, mixes_t m | return w; | 4'b1#01, 0 | 1001
    logic [3:0] | row_t w, mixes_t m | return w[1]; | '{0, 4'b1#01}, 0 | 1001
    // Initializers and whole variables.
    all_t | int n | all_t m = '#; return m; | 3 | 0
    all_t | int n | all_t m; m = '#; return m; | 3 | 0
    all_t | int n | all_t m; m = {8'h1#, 8'h##, 8'd2}; return m; | 3 | 000100000000000000000010
    logic [3:0] | int n | all_t m; bit [3:0] w; m = '0; w = 4'b1#01; return w; | 3 | 1001
    logic [1:0] | int n | all_t m; two_t e; m = '0; e = two_t'(2'b#1); return e; | 3 | 01
    logic [3:0] | int n | all_t m; bit [3:0] w; m = '0; w = 5; w ^= 4'b1#00; return w; | 3 | 1001
    // Elements, by a pattern and by a value.
    all_t | int n | all_t m; m = '1; m[1] = '{a: '#}; return m; | 3 | 111111110000000011111111
    all_t | int n | all_t m; m = '1; m[1] = 8'b##1; return m; | 3 | 111111110000000111111111
    mixes_t | int n | mixes_t m; m = '1; m[n - 2] = '{b: '#, l: '#}; return m; | 3 | 0000####11111111
    ins_t | int n | ins_t m; m = '0; m[0] = '{two_t'(2'b1#), '#, 8'h0#, '#}; return m; | 3 | 10000000000000#####0000000000000000000
    logic [3:0] | int n | all_t m; row_t w; m = '0; w[0] = '0; w[1] = 4'b1#01; return w[1]; | 3 | 1001
    // Members, bits and parts of another variable.
    mix_t | int n | mixes_t m; mix_t k; m = '0; k = '1; k.b = '#; k.l = '#; return k; | 3 | 0000####
    logic [3:0] | int n | all_t m; bit [3:0] w; m = '0; w = '1; w[1] = 1'b#; return w; | 3 | 1101
    logic [7:0] | int n | all_t m; bit [7:0] w; m = '0; w = '1; w[6:3] = 4'b1##0; return w; | 3 | 11000111
    logic [7:0] | int n | all_t m; bit [7:0] w; m = '0; w = '1; w[2 +: 3] = '#; return w; | 3 | 11100011
    // A loop variable, a step and the result.
    int | int n | all_t m; int c; m = '0; c = 0; for (bit [3:0] i = 4'b#001; i < 3; i++) c++; return c; | 3 | 10
    all_t | int n | return '#; | 3 | 0
    mixes_t | int n | return '{'{b: '#, l: '#}, 8'h1#}; | 3 | 0000####0001####
    two_t | all_t m | return two_t'(2'b1#); | 0 | 10
    bit [3:0] | all_t m | @ = '#; @++; | 0 | 0001
        ",
    );
}

/// §7.2.1: a structure with four-state members keeps x and z in all its bits
/// when it is written as a whole, and gives 0 for them when a two-state member
/// is read.
#[test]
fn x_and_z_read_from_two_state_members() {
    check_x_and_z(
        "
    logic [7:0] | int n | mixes_t m; m = '#; return m[1]; | 3 | ########
    logic [7:0] | int n | mixes_t m; m = '#; return {m[1].b, m[1].l}; | 3 | 0000####
    logic [7:0] | int n | mixes_t m; mix_t k; m = '#; k = m[n - 3]; return {k.b, k.l}; | 3 | 0000####
    logic [7:0] | mixes_t m, mix_t k | return {m[1].b, k.b}; | 16'h####, 8'h1# | 1
    logic [7:0] | mixes_t m, mix_t k | return {m[0].b, k.b}; | '{'0, 8'h##}, 8'h1# | 1
    // Selects of a member.
    logic [3:0] | int n | mixes_t m; m = '#; return {m[1].b[0], m[1].b[2:1], m[1].l[3]}; | 3 | 000#
    logic [1:0] | int n | mixes_t m; mix_t k; m = '0; k = '#; return {k.b[n - 1], k.l[n]}; | 3 | 0#
    // A nested structure, two-state or not, and an enumeration.
    logic [16:0] | int n | ins_t m; in_t k; m = '#; k = m[0]; return {k.n, k.n.a, m[1].v}; | 3 | 0000000000000000#
    logic [15:0] | int n | ins_t m; m = '#; return {m[1].m, m[1].m.b, m[1].m.l}; | 3 | ########0000####
    logic [3:0] | int n | ins_t m; in_t k; m = '#; k = '#; return {k.e, m[1].e}; | 3 | 0
    // In a condition, as an index and compared.
    int | int n | mixes_t m; m = '#; if (m[1].b == 0) return 1; return 2; | 3 | 1
    int | int n | mixes_t m; m = '#; return m[1].b < 3 ? 1 : 2; | 3 | 1
    int | int n | mixes_t m; logic [7:0] w; m = '#; w = 6; return w[m[1].b + 1]; | 3 | 1
    int | int n | mixes_t m; m = '1; m[0] = '#; m[m[0].b] = 8'h25; return m[0]; | 3 | 100101
    int | int n | mixes_t m; m = '#; return (m[1].b === 4'd0) + 2 * (m[1].l === 4'b####); | 3 | 11
    // Written as a whole, then in a member.
    logic [7:0] | int n | mixes_t m; mix_t k; m = '0; k = '#; k.b = 5; return {k.b, k.l}; | 3 | 0101####
    // Read as a whole, by the function, its caller and one without an array.
    mix_t | int n | mixes_t m; mix_t k; m = '0; k = '#; return k; | 3 | ########
    logic [3:0] | int n | mixes_t m; mix_t k; m = '0; k = '#; return low(k); | 3 | ####
    // A loop that starts at 0 and has a statement that is not evaluated.
    int | int n | mixes_t m; for (int unsigned i = '#; i < 1; i++) m = '{'0, '0}; return n; | 3 | 11
    // Through another function with such an array.
    logic [3:0] | int n | mixes_t m; m = '#; return high(m); | 3 | 0
    logic [3:0] | int n | mixes_t m; m = '#; m = same(m); return m[1].b; | 3 | 0
        ",
    );
}

/// Check cases (`check_calls`), one a line with ` | ` between the parts, with x
/// and with z for each `#`.
fn check_x_and_z(cases: &str) {
    let with = |digit| {
        let cases = cases.lines().map(str::trim);
        let cases = cases.filter(|case| !case.is_empty() && !case.starts_with("//"));
        cases.map(move |case| {
            let parts: Vec<_> = case.split(" | ").map(|s| s.replace('#', digit)).collect();
            parts.try_into().unwrap()
        })
    };
    check_calls(&with("x").chain(with("z")).collect::<Vec<_>>());
}
