//! §23.3.3.3, §23.3.3.5: selects that a port connection makes of its actual.
//! Run-time values are pinned in xezim's tests.

use xezim_core::ast::expr::{ExprKind, Expression, NumberLiteral};

fn text(e: &Expression) -> String {
    match &e.kind {
        ExprKind::Ident(h) => {
            let names: Vec<_> = h.path.iter().map(|s| s.name.name.as_str()).collect();
            names.join(".")
        }
        ExprKind::Index { expr, index } => format!("{}[{}]", text(expr), text(index)),
        ExprKind::RangeSelect(r) => {
            format!("{}[{}:{}]", text(&r.expr), text(&r.left), text(&r.right))
        }
        ExprKind::Number(n) => match &**n {
            NumberLiteral::Integer { value, .. } => value.clone(),
            _ => "?".to_string(),
        },
        ExprKind::Paren(inner) => text(inner),
        _ => "?".to_string(),
    }
}

fn assigns(src: &str) -> Vec<(String, String)> {
    let mut m = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["t.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    let pending: Vec<_> = std::mem::take(&mut m.pending_cont_assign)
        .into_iter()
        .map(|p| p.materialize(&m.parameters))
        .collect();
    m.continuous_assigns
        .iter()
        .chain(&pending)
        .map(|ca| (text(&ca.lhs_expr()), text(&ca.rhs_expr())))
        .collect()
}

/// §11.5.1: a select of an inout port connected to a part-select names the
/// net's own bits; a select of a part-select is no lvalue.
#[test]
fn selects_of_an_inout_port_name_the_bits_of_the_part_select() {
    for (decl, actual, bit, range) in [
        ("wire [7:0] m;", "m[5:2]", "m[3]", "m[5:4]"),
        ("wire [7:0] m;", "m[2 +: 4]", "m[3]", "m[5:4]"),
        ("wire [7:0] m;", "m[5 -: 4]", "m[3]", "m[5:4]"),
        ("wire [0:7] m;", "m[2:5]", "m[4]", "m[2:3]"),
        ("wire [1:0][7:0] m;", "m[1][5:2]", "m[1][3]", "m[1][5:4]"),
        ("wire [7:0] m [2];", "m[1][5:2]", "m[1][3]", "m[1][5:4]"),
        (
            "wire [7:0] m [2][3];",
            "m[1][2][5:2]",
            "m[1][2][3]",
            "m[1][2][5:4]",
        ),
    ] {
        let got = assigns(&format!(
            "module c(input a, input [1:0] b, inout [3:0] p); assign p[1] = a; assign p[3:2] = b; endmodule
module top; reg a; reg [1:0] b; {decl} c u(.a(a), .b(b), .p({actual})); endmodule"
        ));
        for want in [(bit, "a"), (range, "b")] {
            assert!(
                got.iter().any(|(l, r)| (l.as_str(), r.as_str()) == want),
                "{decl} {actual}: no {want:?} in {got:?}"
            );
        }
    }
}

/// §11.5.1: so does an indexed select of the port, in the port's direction.
#[test]
fn indexed_selects_of_an_inout_port_name_the_bits_too() {
    for (port, select, want) in [
        ("[3:0]", "p[1 +: 2]", "m[4:3]"),
        ("[3:0]", "p[2 -: 2]", "m[4:3]"),
        ("[0:3]", "p[1 +: 2]", "m[4:3]"),
        ("[0:3]", "p[3 -: 2]", "m[3:2]"),
        ("[3:0]", "p[2 +: 1]", "m[4]"),
    ] {
        let got = assigns(&format!(
            "module c(input [1:0] b, inout {port} p); assign {select} = b; endmodule
module top; reg [1:0] b; wire [7:0] m; c u(.b(b), .p(m[5:2])); endmodule"
        ));
        assert!(
            got.iter().any(|(l, _)| l == want),
            "{port} {select}: no {want} in {got:?}"
        );
    }
}

/// §7.4.5: an element of an unpacked array of plain vectors is split one
/// slice per instance; a one-bit element goes to every instance whole.
#[test]
fn instance_arrays_split_an_unpacked_element() {
    for (decl, actual, bits) in [
        ("wire [3:0] q [2];", "q[1]", ["q[1][0]", "q[1][3]"]),
        (
            "logic [3:0] q [2][3];",
            "q[1][2]",
            ["q[1][2][0]", "q[1][2][3]"],
        ),
        ("wire q [2];", "q[1]", ["q[1]", "q[1]"]),
        (
            "typedef logic [0:3] row_t; row_t q [2];",
            "q[1]",
            ["q[1][3]", "q[1][0]"],
        ),
        (
            "typedef logic [7:4] row_t; row_t q [2];",
            "q[1]",
            ["q[1][4]", "q[1][7]"],
        ),
        (
            "typedef logic [3:0] row_t; row_t q [2];",
            "q[1]",
            ["q[1][0]", "q[1][3]"],
        ),
        (
            "typedef logic [0:3] row_t; row_t q;",
            "q",
            ["q[3]", "q[0]"],
        ),
    ] {
        let got = assigns(&format!(
            "module c(input var logic d); endmodule
module top; {decl} c u[3:0](.d({actual})); endmodule"
        ));
        for (i, bit) in [0, 3].into_iter().zip(bits) {
            let want = (format!("u[{i}].d"), bit.to_string());
            assert!(got.contains(&want), "{decl}: no {want:?} in {got:?}");
        }
    }
}
