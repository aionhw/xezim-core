//! IEEE 1800-2023 §23.3.3 / §7.2: connections to struct members must
//! reach the selected member's leaf storage, including §7.4 array elements.

use xezim_core::ast::expr::{ExprKind, Expression, HierRoot};

fn design(src: &str) -> xezim_core::elaborate::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["ports.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1
}

fn name(expr: &Expression) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(h) if h.path.iter().all(|s| s.selects.is_empty()) => Some(
            h.path
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join("."),
        ),
        _ => None,
    }
}

#[test]
fn output_connections_write_selected_member_leaves() {
    let src = r#"
typedef struct { real r; int n; } leaf_t;
typedef struct { leaf_t deep; } in_t;
typedef struct { in_t in; int c; } w_t;
module ch(input int x, output leaf_t o); assign o = '{x, 7}; endmodule
module wrapper;
  int x; w_t w, arr[2];
  ch a(.x(x), .o(w.in.deep));
  ch b(.x(x), .o(arr[1].in.deep));
endmodule
module top; wrapper w(); endmodule
"#;
    let model = design(src);
    let connections: Vec<_> = model
        .continuous_assigns
        .iter()
        .filter_map(|ca| Some((name(&ca.lhs_expr())?, name(&ca.rhs_expr())?)))
        .collect();
    for (actual, formal) in [("w.w.in.deep", "w.a.o"), ("w.arr[1].in.deep", "w.b.o")] {
        for member in ["r", "n"] {
            let pair = (format!("{actual}.{member}"), format!("{formal}.{member}"));
            assert!(
                connections.contains(&pair),
                "missing {pair:?}: {connections:?}"
            );
        }
        assert!(!connections.iter().any(|(lhs, _)| lhs == actual));
        assert!(model.signals[&format!("{actual}.r")].is_real);
    }
}

/// §11.5 / §23.3.3: a runtime selector must stay on one connection, not
/// be copied to each member or folded away by the constant-path expansion.
#[test]
fn runtime_output_selector_is_not_duplicated() {
    let src = r#"
typedef struct { int a; int b; } in_t;
typedef struct { in_t in; int c; } w_t;
module ch(input int x, output in_t o); assign o = '{x, 7}; endmodule
module top;
  int x, calls; w_t arr[2];
  function automatic int next_index(); calls++; return 1; endfunction
  ch u(.x(x), .o(arr[next_index()].in));
endmodule
"#;
    let model = design(src);
    let connections: Vec<_> = model
        .continuous_assigns
        .iter()
        .filter(|ca| name(&ca.rhs_expr()).as_deref() == Some("u.o"))
        .collect();
    assert_eq!(connections.len(), 1);
    let lhs0 = connections[0].lhs_expr();
    let ExprKind::MemberAccess(ma) = &lhs0.kind else {
        panic!("runtime member select was lost: {:?}", lhs0);
    };
    assert_eq!(ma.member.name, "in");
    let ExprKind::Index { expr: base, index } = &ma.expr.kind else {
        panic!("runtime array select was lost: {:?}", ma.expr);
    };
    assert_eq!(name(base).as_deref(), Some("arr"));
    let ExprKind::Call(cd) = &index.kind else {
        panic!("selector call was lost: {index:?}");
    };
    assert_eq!(name(&cd.func).as_deref(), Some("next_index"));
    assert!(cd.args.is_empty());
    assert!(
        !model
            .continuous_assigns
            .iter()
            .any(|ca| { matches!(name(&ca.rhs_expr()).as_deref(), Some("u.o.a" | "u.o.b")) })
    );
}

/// §23.3.3: a packed-struct member actual belongs to the parent scope. After
/// rewriting it folds into a dotted Ident, but the receiver must remain rooted
/// so a same-named declaration in the child cannot shadow the parent member.
#[test]
fn packed_member_actual_stays_parent_rooted() {
    let src = r#"
module leaf(input q); logic a = 0; endmodule
module top;
  struct packed { logic x; logic y; } a = 2;
  leaf u(.q(a.y));
endmodule
"#;
    let model = design(src);
    let actual = model
        .input_port_actuals
        .iter()
        .find(|port| port.formal().ends_with(".q"))
        .expect("input port actual");
    let ExprKind::Ident(hier) = &actual.actual().kind else {
        panic!("packed member actual was not retained as an identifier: {:?}", actual.actual());
    };
    assert_eq!(hier.root, Some(HierRoot::Root));
    assert_eq!(
        hier.path.iter().map(|seg| seg.name.name.as_str()).collect::<Vec<_>>(),
        ["a", "y"]
    );
}
