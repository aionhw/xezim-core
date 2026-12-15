//! §7.2.1, §11.5.1, §13.4.3: a member select of a constant-function call
//! (`f().field`, `g(0).mid.s`) folds at elaboration by the function's
//! packed-struct return type, and a constant function may write a nested
//! member of its packed-struct return variable (`g.mid.u = ...`).
//!
//! Expected values were checked against the reference simulator.

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".into()],
        &[],
    )
    .unwrap_or_else(|e| panic!("{e}\n{src}"))
    .1
}

fn param(m: &xezim_core::ElaboratedModule, name: &str) -> Option<u64> {
    m.parameters.get(name).and_then(|v| v.to_u64())
}

const PKG: &str = "\
package q;
  typedef struct packed { logic signed [3:0] s; logic [1:0] u; } in_t;
  typedef struct packed { logic [2:0] hi; in_t mid; logic lo; } out_t;
  typedef struct packed { logic [2:0] node_id; logic [3:0] sub_node_id; } xpt_dest_t;
endpackage
";

/// A member select of a call result took the folded call as a plain literal
/// with no struct layout, so the member read 0.
#[test]
fn member_select_of_a_call_result_folds() {
    let src = format!(
        "{PKG}\nmodule top; import q::*;\n\
         function automatic xpt_dest_t f(); f.node_id = 3'b010; f.sub_node_id = 4'd11; endfunction\n\
         localparam logic [3:0] M1 = f().sub_node_id;\n\
         localparam logic [2:0] M2 = f().node_id;\nendmodule\n"
    );
    let m = elaborate(&src);
    assert_eq!(param(&m, "M1"), Some(11), "M1");
    assert_eq!(param(&m, "M2"), Some(2), "M2");
}

/// A nested member path selects through the inner struct, and a signed
/// member keeps its sign (`-3`, not `13`).
#[test]
fn nested_and_signed_member_selects_of_a_call_fold() {
    let src = format!(
        "{PKG}\nmodule top; import q::*;\n\
         function automatic out_t g(input int k);\n\
           g.hi = 3'd5; g.mid.s = -4'sd3 + k; g.mid.u = 2'd2; g.lo = 1'b1;\n\
         endfunction\n\
         localparam int A = g(0).mid.s;\n\
         localparam int B = g(1).mid.u;\n\
         localparam logic [2:0] C = g(0).hi;\n\
         localparam logic [5:0] E = g(2).mid;\nendmodule\n"
    );
    let m = elaborate(&src);
    assert_eq!(
        m.parameters.get("A").and_then(|v| v.to_i64()),
        Some(-3),
        "A"
    );
    assert_eq!(param(&m, "B"), Some(2), "B");
    assert_eq!(param(&m, "C"), Some(5), "C");
    assert_eq!(param(&m, "E"), Some(0b111110), "E");
}

/// A nested member write in the body (`h.mid.u = ...`) made the whole
/// function unfoldable: the struct parameter it initialised stayed 0, and so
/// did every member read from it.
#[test]
fn a_nested_member_write_in_the_body_still_folds() {
    for body in [
        "h.hi = 3'd5; h.mid.u = 2'd2;",
        "h.hi = 3'd5; h.mid.s = 4'd3;",
    ] {
        let src = format!(
            "{PKG}\nmodule top; import q::*;\n\
             function automatic out_t h(); h = '0; {body} endfunction\n\
             localparam out_t G = h();\n\
             localparam logic [2:0] C4 = G.hi;\nendmodule\n"
        );
        let m = elaborate(&src);
        assert_eq!(param(&m, "C4"), Some(5), "C4: {body}");
    }
}

#[test]
fn struct_assignment_patterns_provide_constant_function_results() {
    let m = elaborate(r#"
typedef struct packed { logic [15:0] hi, lo; } pair_t;
module child #(parameter int K = 2);
    function automatic pair_t make(input int n);
        make = '{lo: 16'(n + K), hi: 16'hdead};
    endfunction
    function automatic pair_t direct();
        return '{hi: 16'h1234, lo: 16'(K)};
    endfunction
    localparam pair_t P = make(8);
    localparam [15:0] L = P.lo;
    localparam pair_t Q = direct();
endmodule
module top;
    child #(4) u();
    localparam pair_t R = own();
    function automatic pair_t own();
        own = '{16'hbeef, 16'h0042};
    endfunction
endmodule
"#);
    assert_eq!(param(&m, "u.P"), Some(0xdead000c));
    assert_eq!(param(&m, "u.L"), Some(12));
    assert_eq!(param(&m, "u.Q"), Some(0x12340004));
    assert_eq!(param(&m, "R"), Some(0xbeef0042));
}
