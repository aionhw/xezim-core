//! IEEE 1800-2023 §6.16, §7.12, §11.2.1, §13.4.3: the localparams of an
//! instantiated module can call the built-in methods of a parameter and
//! constant functions that take arrays and strings.

fn parameter(name: &str) -> xezim_core::Value {
    let src = r#"package p;
  parameter string STR = "abc"; parameter int IA[3] = '{4, 5, 6};
  function automatic int sumf(input int a[3]); int s = 0; foreach (a[i]) s += a[i]; return s; endfunction
  function automatic int upto(input int a[3], int v); int n = 0;
    for (int i = 0; i < 3; i++) begin if (a[i] == v) break; n++; end return n; endfunction
  function automatic string rep(string s, int n); string r = ""; repeat (n) r = {r, s}; return r; endfunction
endpackage
module c #(parameter string S = "", parameter int A[3] = '{0, 0, 0});
  localparam int L = p::STR.len(), M = S.len(), T = A.sum(), U = p::IA.sum();
  localparam int X = p::sumf(A), Y = p::sumf(p::IA), W = p::upto(A, 3), R = p::rep(S, 3).len();
endmodule
module top; c #(.S("hello"), .A('{1, 2, 3})) u(); endmodule"#;
    let design = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["constants.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    design.parameters[name].clone()
}

#[test]
fn methods_of_parameters_fold() {
    for (name, want) in [("u.L", 3), ("u.M", 5), ("u.T", 6), ("u.U", 15)] {
        assert_eq!(parameter(name).to_u64(), Some(want), "{name}");
    }
}

#[test]
fn functions_with_array_and_string_formals_fold() {
    for (name, want) in [("u.X", 6), ("u.Y", 15), ("u.W", 2), ("u.R", 15)] {
        assert_eq!(parameter(name).to_u64(), Some(want), "{name}");
    }
}
