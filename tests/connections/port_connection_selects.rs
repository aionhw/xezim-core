//! §23.3.3.3, §23.3.3.5: selects that a port connection makes of its actual.
//! Run-time values are pinned in xezim's tests.

use xezim_core::ast::expr::{BinaryOp, ExprKind, Expression, NumberLiteral, RangeKind};

fn text(e: &Expression) -> String {
    match &e.kind {
        ExprKind::Ident(h) => {
            let names: Vec<_> = h.path.iter().map(|s| s.name.name.as_str()).collect();
            names.join(".")
        }
        ExprKind::Index { expr, index } => format!("{}[{}]", text(expr), text(index)),
        ExprKind::MemberAccess(m) => format!("{}.{}", text(&m.expr), m.member.name),
        ExprKind::RangeSelect(r) => {
            let sep = match r.kind {
                RangeKind::Constant => ":",
                RangeKind::IndexedUp => " +: ",
                RangeKind::IndexedDown => " -: ",
            };
            format!(
                "{}[{}{sep}{}]",
                text(&r.expr),
                text(&r.left),
                text(&r.right)
            )
        }
        ExprKind::Concatenation(parts) => {
            let parts: Vec<_> = parts.iter().map(text).collect();
            format!("{{{}}}", parts.join(", "))
        }
        ExprKind::Number(n) => match &**n {
            NumberLiteral::Integer { value, .. } => value.clone(),
            _ => "?".to_string(),
        },
        ExprKind::Paren(inner) => text(inner),
        ExprKind::Binary { op, left, right } => {
            let op = match op {
                BinaryOp::Add => "+",
                BinaryOp::Eq => "==",
                _ => "?",
            };
            format!("({} {op} {})", text(left), text(right))
        }
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => format!(
            "({} ? {} : {})",
            text(condition),
            text(then_expr),
            text(else_expr)
        ),
        ExprKind::SystemCall(call) => {
            let args: Vec<_> = call.args.iter().map(text).collect();
            format!("{}({})", call.name, args.join(", "))
        }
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
        ("typedef logic [0:3] row_t; row_t q;", "q", ["q[3]", "q[0]"]),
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

/// §23.3.3.5, §11.5.1: an indexed part-select connected to an array of
/// instances is split one slice per instance, in its vector's direction. The
/// first and last of the four instances are checked.
#[test]
fn instance_arrays_split_an_indexed_part_select() {
    for (decl, actual, bits) in [
        ("wire [15:0] d;", "d[4 +: 4]", ["d[4]", "d[7]"]),
        ("wire [15:0] d;", "d[7 -: 4]", ["d[4]", "d[7]"]),
        ("wire [0:15] d;", "d[4 +: 4]", ["d[7]", "d[4]"]),
        ("wire [0:15] d;", "d[7 -: 4]", ["d[7]", "d[4]"]),
        ("wire [18:3] d;", "d[7 +: 4]", ["d[7]", "d[10]"]),
        ("wire [3:0][3:0] d;", "d[2 +: 1]", ["d[2][0]", "d[2][3]"]),
        ("wire [15:0] d [2];", "d[1][4 +: 4]", ["d[1][4]", "d[1][7]"]),
        (
            "parameter P = 5; wire [15:0] d;",
            "d[P*2 +: P-1]",
            ["d[10]", "d[13]"],
        ),
        (
            "wire [15:0] d; wire [2:0] s;",
            "d[s +: 4]",
            ["{d[s +: 4]}[0]", "{d[s +: 4]}[3]"],
        ),
        (
            "struct packed { logic [0:7] f; } d;",
            "d.f[2 +: 4]",
            ["d.f[5]", "d.f[2]"],
        ),
        ("wire [15:0] d;", "{d[9:8], d[4 +: 2]}", ["d[4]", "d[9]"]),
        // §11.6.1: a constant bound is evaluated at its own width.
        ("wire [15:0] d;", "d[(3'd7 + 3'd1) +: 4]", ["d[0]", "d[3]"]),
        (
            "wire [15:0] d;",
            "d[(3'd7 + 3'd4):(3'd7 + 3'd1)]",
            ["d[0]", "d[3]"],
        ),
        (
            "localparam logic [2:0] A = 7; wire [15:0] d;",
            "d[A * 3'd3 -: 4]",
            ["d[2]", "d[5]"],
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

/// §23.3.3.2: so is one connected to an output, whose slices stay lvalues.
#[test]
fn instance_arrays_split_an_indexed_part_select_of_an_output() {
    for (ports, decl, actual, bits) in [
        (
            "output logic q",
            "wire [7:0] m;",
            "m[2 +: 4]",
            ["m[2]", "m[5]"],
        ),
        (
            "output logic q",
            "wire [0:7] m;",
            "m[5 -: 4]",
            ["m[5]", "m[2]"],
        ),
        (
            "output logic [1:0] q",
            "wire [15:0] m;",
            "m[4 +: 8]",
            ["m[5:4]", "m[11:10]"],
        ),
        (
            "output logic q",
            "struct packed { logic [7:0] f; } m;",
            "m.f[2 +: 4]",
            ["m.f[2]", "m.f[5]"],
        ),
        // §7.4: a member's own direction, however its type is written.
        (
            "output logic q",
            "struct { logic [0:7] f; } m;",
            "m.f[2 +: 4]",
            ["m.f[5]", "m.f[2]"],
        ),
        (
            "output logic q",
            "typedef struct packed { logic [0:7] f; } s; struct packed { s [1:0] a; } m;",
            "m.a[1].f[5 -: 4]",
            ["m.a[1].f[5]", "m.a[1].f[2]"],
        ),
        (
            "output logic q",
            "typedef logic [0:7] row; struct { row f [2]; } m;",
            "m.f[1][2 +: 4]",
            ["m.f[1][5]", "m.f[1][2]"],
        ),
        // §7.2: a member is split whole, and by the elements of its array.
        (
            "output logic q",
            "struct packed { logic [0:3] f; logic [3:0] g; } m;",
            "m.f",
            ["m.f[3]", "m.f[0]"],
        ),
        (
            "output logic [1:0] q",
            "struct { logic [0:3][3:0] f; } m;",
            "m.f[1 +: 2]",
            ["m.f[2][1:0]", "m.f[1][3:2]"],
        ),
        (
            "output logic [3:0] q",
            "struct { logic [3:0] f [8]; } m;",
            "m.f[2 +: 4]",
            ["m.f[5]", "m.f[2]"],
        ),
        // §20.7: that of a name declared in another scope is asked for.
        (
            "output logic q",
            "n u();",
            "u.x[2 +: 4]",
            [
                "u.x[(($increment(u.x) == 1) ? 2 : 5)]",
                "u.x[(($increment(u.x) == 1) ? 5 : 2)]",
            ],
        ),
        (
            "output logic [1:0] q",
            "n u();",
            "u.x[2 +: 8]",
            [
                "u.x[(($increment(u.x) == 1) ? 2 : 8) +: 2]",
                "u.x[(($increment(u.x) == 1) ? 8 : 2) +: 2]",
            ],
        ),
        // §11.5.1: a base with a run-time value keeps its own width.
        (
            "output logic q",
            "wire [2:0] s; wire [15:0] m;",
            "m[s +: 4]",
            ["m[(s + 0)]", "m[(s + 3)]"],
        ),
        (
            "output logic q",
            "wire [2:0] s; wire [0:15] m;",
            "m[s +: 4]",
            ["m[(s + 3)]", "m[(s + 0)]"],
        ),
        (
            "output logic q",
            "wire [2:0] a, b; wire [15:0] m;",
            "m[a + b -: 4]",
            [
                "m[($__xz_size_cast($bits((a + b)), (a + b)) + fffffffffffffffd)]",
                "m[($__xz_size_cast($bits((a + b)), (a + b)) + 0)]",
            ],
        ),
        (
            "output logic [1:0] q",
            "wire s; wire [3:0][3:0] m;",
            "m[s +: 2]",
            ["m[(s + 0)][1:0]", "m[(s + 1)][3:2]"],
        ),
    ] {
        let got = assigns(&format!(
            "module c({ports}); assign q = '1; endmodule
module n; wire [15:0] x; endmodule
module top; {decl} c u[3:0](.q({actual})); endmodule"
        ));
        for (i, bit) in [0, 3].into_iter().zip(bits) {
            let source = format!("u[{i}].q");
            assert!(
                got.iter().any(|(l, r)| l == bit && *r == source),
                "{decl}: no {bit} = {source} in {got:?}"
            );
        }
    }
}

/// §7.4.6, §23.3.3.5: a slice of an unpacked array gives each instance one
/// element, left to left, when its elements are what the formal takes. A
/// formal of the slice's own shape takes it whole in every instance.
#[test]
fn instance_arrays_give_out_the_elements_of_an_unpacked_slice() {
    for (decl, actual, first, last) in [
        ("logic m [8];", "m[2 +: 4]", "m[5]", "m[2]"),
        ("logic m [8];", "m[5 -: 4]", "m[5]", "m[2]"),
        ("logic m [8];", "m[2:5]", "m[5]", "m[2]"),
        ("logic m [7:0];", "m[2 +: 4]", "m[2]", "m[5]"),
        ("logic m [2][8];", "m[1][2 +: 4]", "m[1][5]", "m[1][2]"),
        ("logic m [8];", "m[(3'd7 + 3'd1) +: 4]", "m[3]", "m[0]"),
        // §11.5.1: a base with a run-time value keeps its own width.
        (
            "logic m [8]; wire [2:0] s;",
            "m[s +: 4]",
            "m[(s + 3)]",
            "m[(s + 0)]",
        ),
        (
            "logic m [7:0]; wire [2:0] s;",
            "m[s +: 4]",
            "m[(s + 0)]",
            "m[(s + 3)]",
        ),
        (
            "logic m [8]; wire [2:0] a, b;",
            "m[a + b +: 4]",
            "m[($__xz_size_cast($bits((a + b)), (a + b)) + 3)]",
            "m[($__xz_size_cast($bits((a + b)), (a + b)) + 0)]",
        ),
    ] {
        let got = assigns(&format!(
            "module c(input var logic d); endmodule
module top; {decl} c u[3:0](.d({actual})); endmodule"
        ));
        for (i, element) in [(0, first), (3, last)] {
            let want = (format!("u[{i}].d"), element.to_string());
            assert!(
                got.contains(&want),
                "{decl} {actual}: no {want:?} in {got:?}"
            );
        }
    }
}

/// §6.6.1, §23.3.3.5: a slice of a net of another scope drives known bits of
/// it, in the net's direction, so its drivers resolve with the net's others.
#[test]
fn instance_arrays_share_a_net_of_another_scope() {
    for (dims, bit) in [("[15:0]", 2), ("[0:15]", 5)] {
        for direction in ["output", "inout"] {
            let drivers = |other: i32| {
                let got = assigns(&format!(
                    "module c({direction} wire q); assign q = 1'bz; endmodule
module n; wire {dims} x; endmodule
module top; n u(); c a[3:0](.q(u.x[2 +: 4])); assign u.x[{other}] = 1'b0; endmodule"
                ));
                got.iter().filter(|(l, _)| l == "u.x").count()
            };
            assert_eq!(drivers(bit), 1, "{direction} {dims}: one resolved driver");
            assert_eq!(drivers(9), 0, "{direction} {dims}: disjoint drivers");
        }
    }
}
