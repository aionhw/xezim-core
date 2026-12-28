//! §6.24.1, §6.20.3: a cast `T'(e)` to a type parameter of an instance casts
//! to the type the instance binds. The target stayed the bare name `T` when
//! the instance was inlined. Looked up after inlining, that name was no type
//! (the cast kept the operand's width and sign) or a type of the same name
//! declared in another scope.

use xezim_core::ast::expr::{ExprKind, Expression};

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    let mut m = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["t.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    m.materialize_pending();
    m
}

fn lhs_name(e: &Expression) -> String {
    match &e.kind {
        ExprKind::Ident(h) => {
            let names: Vec<_> = h.path.iter().map(|s| s.name.name.as_str()).collect();
            names.join(".")
        }
        _ => String::new(),
    }
}

/// The target of the cast on the right of `assign <lhs> = <cast>;`.
fn cast_target(m: &xezim_core::ElaboratedModule, lhs: &str) -> String {
    let ca = m
        .continuous_assigns
        .iter()
        .find(|ca| lhs_name(&ca.lhs_expr()) == lhs)
        .unwrap_or_else(|| panic!("no assignment to {lhs}"));
    let rhs = ca.rhs_expr();
    let ExprKind::SystemCall(call) = &rhs.kind else {
        panic!("{lhs}: the right side is no cast");
    };
    assert_eq!(call.name, "$__xz_named_cast", "{lhs}");
    lhs_name(&call.args[0])
}

/// Width of the type the cast assigned to `lhs` resizes to.
fn cast_width(m: &xezim_core::ElaboratedModule, lhs: &str) -> Option<u32> {
    m.typedefs.get(cast_target(m, lhs).as_str()).copied()
}

#[test]
fn header_and_body_type_parameters() {
    let m = elaborate(
        r#"
module sub #(parameter type T = shortint) (input logic [7:0] ub);
  localparam type L = logic [3:0];
  wire [63:0] a, b;
  assign a = T'(ub);
  assign b = L'(ub);
endmodule
module top;
  logic [7:0] ub;
  sub u0 (.ub);
  sub #(byte) u1 (.ub);
  sub #(.T(logic signed [11:0])) u2 (.ub);
endmodule
"#,
    );
    for (inst, w) in [("u0", 16), ("u1", 8), ("u2", 12)] {
        assert_eq!(cast_width(&m, &format!("{inst}.a")), Some(w), "{inst}");
        assert_eq!(cast_width(&m, &format!("{inst}.b")), Some(4), "{inst}");
    }
}

/// A type of the same name in the top module, in another module or in a
/// package that the instance never imports is not the parameter.
#[test]
fn same_named_types_of_other_scopes() {
    let m = elaborate(
        r#"
package p;
  typedef logic [2:0] data_t;
endpackage
module sub #(parameter type data_t = byte) (input logic [7:0] ub);
  wire [63:0] a;
  assign a = data_t'(ub);
endmodule
module oth;
  typedef logic [4:0] data_t;
  data_t q;
endmodule
module user;
  p::data_t q;
endmodule
module top;
  typedef logic [5:0] data_t;
  logic [7:0] ub;
  sub u (.ub);
  sub #(.data_t(logic [9:0])) v (.ub);
  oth o ();
  user w ();
  wire [63:0] t;
  assign t = data_t'(ub);
endmodule
"#,
    );
    assert_eq!(cast_width(&m, "u.a"), Some(8));
    assert_eq!(cast_width(&m, "v.a"), Some(10));
    // The top module's own cast keeps its own type.
    assert_eq!(cast_width(&m, "t"), Some(6));
}

/// The targets of the casts that are the whole right side of a continuous
/// assignment, by the name of the cast's operand.
fn casts_by_operand(m: &xezim_core::ElaboratedModule) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for ca in &m.continuous_assigns {
        if let ExprKind::SystemCall(call) = &ca.rhs_expr().kind
            && call.name == "$__xz_named_cast"
            && call.args.len() == 2
        {
            out.push((lhs_name(&call.args[1]), lhs_name(&call.args[0])));
        }
    }
    out
}

/// §23.3.2: a connection actual of a nested instance is an expression of the
/// instance that contains it, so a cast there to that instance's type
/// parameter or local type takes the instance's binding, by name or by
/// position.
#[test]
fn connection_actuals() {
    let m = elaborate(
        r#"
module sink (input logic [63:0] i, output logic [63:0] o);
  assign o = i;
endmodule
module sub #(parameter type T = shortint) ();
  localparam type L = logic [3:0];
  logic [7:0] x, y;
  wire [63:0] a, b;
  sink s0 (.i(T'(x)), .o(a));
  sink s1 (L'(y), b);
endmodule
module top;
  typedef logic [5:0] T;
  typedef logic [6:0] L;
  sub u0 ();
  sub #(byte) u1 ();
endmodule
"#,
    );
    let casts = casts_by_operand(&m);
    for (inst, w) in [("u0", 16), ("u1", 8)] {
        for (op, want) in [("x", w), ("y", 4)] {
            let operand = format!("{inst}.{op}");
            let target = casts
                .iter()
                .find(|(o, _)| *o == operand)
                .map(|(_, t)| t.clone())
                .unwrap_or_else(|| panic!("no cast of {operand}: {casts:?}"));
            assert_eq!(
                m.typedefs.get(target.as_str()).copied(),
                Some(want),
                "{operand} -> {target}"
            );
        }
    }
}
