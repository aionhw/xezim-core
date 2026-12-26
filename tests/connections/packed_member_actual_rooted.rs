//! IEEE 1800-2017 §7.2.1, §23.3.3: a port connected to a member of a packed
//! structure is a part of the parent's variable. The member path was taken
//! for the name of a whole net, so the actual was not marked as the parent's,
//! and a child variable with the structure's name took its place.

use xezim_core::ast::expr::{ExprKind, Expression, HierRoot};

/// Whether `assign w = q` in the instance reads the parent's name, for `q`
/// connected to `actual`.
fn reads_the_parent(decl: &str, actual: &str) -> bool {
    let src = format!(
        "module child(input logic q); logic a = 0; logic w; assign w = q; endmodule
module tb; {decl} child u(.q({actual})); endmodule"
    );
    let (_, mut m) =
        xezim_core::parse_and_elaborate_multi(&[src], Some("tb"), &[], &["top.sv".into()], &[])
            .unwrap_or_else(|e| panic!("elaboration failed: {e}"));
    m.materialize_pending();
    m.continuous_assigns.iter().any(|ca| {
        let rhs = ca.rhs_expr();
        let mut e: &Expression = &rhs;
        while let ExprKind::Index { expr, .. } = &e.kind {
            e = expr;
        }
        matches!(&e.kind, ExprKind::Ident(h)
            if h.root == Some(HierRoot::Root) && h.path[0].name.name == "a")
    })
}

#[test]
fn a_packed_member_is_the_parents() {
    let s = "struct packed {logic x; struct packed {logic y;} n;} a;";
    assert!(reads_the_parent(s, "a.x"));
    assert!(reads_the_parent(s, "a.n.y"));
    assert!(reads_the_parent(
        "union packed {logic x; logic y;} a;",
        "a.y"
    ));
    assert!(reads_the_parent("logic [3:0] a;", "a[1]"));
}
