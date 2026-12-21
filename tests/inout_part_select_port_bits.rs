//! §23.3.3.3, §11.5.1: an inout port connected to a part-select of a net
//! (`.p(w[1:0])`, `.p(v[2:1])`, `.p(v[1+:2])`, `.p(v[2-:2])`) is those bits of
//! the net. A select of the port in the child names the net's own bits
//! (`p[0]` is `v[1]`, `p[1:0]` is `v[2:1]`), never a select of the
//! part-select (`v[2:1][0]`), which is no lvalue and drove nothing. The
//! simulated values of these designs match Icarus 13.0; xezim's tests pin
//! them at run time.
use xezim_core::ast::expr::{ExprKind, Expression, NumberLiteral, RangeKind};

const SRC: &str = r#"
module bit0(inout wire [1:0] p); assign p[0] = 1'b1; endmodule
module low2(inout wire [3:0] p); assign p[1:0] = 2'b01; endmodule
module leaf(inout wire x); assign x = 1'b0; endmodule
module gen2(inout wire [1:0] p);
  genvar i;
  for (i = 0; i < 2; i = i + 1) begin : g
    leaf l(.x(p[i]));
  end
endmodule
module deep(inout wire [7:0] q); assign q[0] = 1'b1; endmodule
module deep4(inout wire [3:0] q); assign q[0] = 1'b1; endmodule
module mid(inout wire [7:0] p); deep d(.q(p[7:0])); endmodule
module midw(inout wire [7:0] p); deep d(.q(p)); endmodule
module midl(inout wire [7:0] p); deep4 d(.q(p[3:0])); endmodule
module full4(inout wire [3:0] p); assign p[3:0] = 4'b1010; endmodule
module part2(inout wire [3:0] p); assign p[2:1] = 2'b10; endmodule
module up2(inout wire [3:0] p); assign p[0 +: 2] = 2'b01; endmodule
module down2(inout wire [3:0] p); assign p[3 -: 2] = 2'b10; endmodule
module upasc(inout wire [0:3] p); assign p[1 +: 2] = 2'b10; endmodule
module top;
  wire [1:0] w; wire [3:0] v, a, b; wire [0:3] c; wire [0:5] t; wire [5:0] d; wire [3:0] g;
  wire [7:0] n, nw, nl; wire [3:0] q; wire [7:0] k; wire [9:0] ne; wire [7:0] nf;
  wire [3:0] ng; wire [5:0] iu, id, ia;
  bit0 u1(.p(w[1:0]));
  bit0 u2(.p(v[2:1]));
  bit0 u3(.p(a[1+:2]));
  bit0 u4(.p(b[2-:2]));
  bit0 u5(.p(c[1:2]));
  bit0 u6(.p(t[1+:2]));
  low2 u7(.p(d[4:1]));
  gen2 u8(.p(g[3:2]));
  mid  u9(.p(n[7:0]));
  midw u11(.p(nw[7:0]));
  midl u12(.p(nl[7:0]));
  mid  u13(.p(ne[9:2]));
  full4 u14(.p(nf[5:2]));
  part2 u15(.p(ng[3:0]));
  assign ng[2] = 1'b0;
  up2   u16(.p(iu[5:2]));
  down2 u17(.p(id[5:2]));
  upasc u18(.p(ia[5:2]));
  bit0 u10(.p(q[5:4]));
  genvar j;
  for (j = 0; j < 2; j = j + 1) begin : gg
    bit0 u(.p(k[2*j+1 -: 2]));
  end
endmodule
"#;

fn elaborate() -> xezim_core::ElaboratedModule {
    let mut m = xezim_core::parse_and_elaborate_multi(
        &[SRC.to_string()],
        Some("top"),
        &[],
        &["t.v".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    m.materialize_pending();
    m
}

/// `e` as source text, for the forms these connections produce.
fn text(e: &Expression) -> String {
    match &e.kind {
        ExprKind::Ident(h) => h
            .path
            .iter()
            .map(|s| {
                let sel: String = s.selects.iter().map(|x| format!("[{}]", text(x))).collect();
                format!("{}{sel}", s.name.name)
            })
            .collect::<Vec<_>>()
            .join("."),
        ExprKind::Number(n) => match &**n {
            NumberLiteral::Integer { value, .. } => value.clone(),
            _ => "?".to_string(),
        },
        ExprKind::Paren(x) => text(x),
        ExprKind::Range(l, r) => format!("{}:{}", text(l), text(r)),
        ExprKind::Index { expr, index } => format!("{}[{}]", text(expr), text(index)),
        ExprKind::RangeSelect(r) => {
            let (expr, left, right) = (&r.expr, &r.left, &r.right);
            let op = match r.kind {
                RangeKind::Constant => ":",
                RangeKind::IndexedUp => "+:",
                RangeKind::IndexedDown => "-:",
            };
            format!("{}[{}{op}{}]", text(expr), text(left), text(right))
        }
        ExprKind::Concatenation(parts) => {
            let parts: Vec<_> = parts.iter().map(text).collect();
            format!("{{{}}}", parts.join(", "))
        }
        _ => "?".to_string(),
    }
}

/// `e` selects from a part-select (`v[2:1][0]`, `v[3:0][1:0]`).
fn selects_a_part_select(e: &Expression) -> bool {
    let mut base = match &e.kind {
        ExprKind::Index { expr, .. } => &**expr,
        ExprKind::RangeSelect(r) => &*r.expr,
        _ => return false,
    };
    while let ExprKind::Paren(x) = &base.kind {
        base = x;
    }
    matches!(base.kind, ExprKind::RangeSelect(_))
}

fn assigns(m: &xezim_core::ElaboratedModule) -> Vec<(String, String)> {
    m.continuous_assigns
        .iter()
        .map(|ca| (text(&ca.lhs_expr()), text(&ca.rhs_expr())))
        .collect()
}

/// §23.3.3.3, §11.5.1: a bit or a range the child drives through the port is
/// a driver of those bits of the parent net, for a range, an indexed
/// part-select and an ascending net, from the child's body, from a
/// generate-loop connection in the child, from a generate loop in the parent,
/// through a whole-range select of a port whose labels differ from the
/// actual's (`p[3:0]` over `.p(nf[5:2])` drives `nf[5:2]`), and through an
/// indexed part-select of the port, in the port's own direction (`p[0 +: 2]`
/// of a `[3:0] p` over `.p(iu[5:2])` drives `iu[3:2]`).
#[test]
fn selects_of_the_port_drive_the_bits_of_the_net() {
    let m = elaborate();
    let lhs: Vec<String> = assigns(&m).into_iter().map(|(l, _)| l).collect();
    for want in [
        "w[0]", "v[1]", "a[1]", "b[1]", "c[2]", "t[2]", "d[2:1]", "g[2]", "g[3]", "n[0]", "nw[0]",
        "nl[0]", "k[0]", "k[2]", "ne[2]", "nf[5:2]", "iu[3:2]", "id[5:4]", "ia[4:3]",
    ] {
        assert!(
            lhs.iter().any(|l| l == want),
            "no driver of {want} in {lhs:?}"
        );
    }
    // §6.5, §10.3.2: the child's `p[2:1]` and the parent's `ng[2]` are two
    // drivers of one net, resolved together into one driver of `ng`. A
    // concatenation on the left bypassed that, and `ng[2]` read 0, not x.
    assert!(lhs.iter().any(|l| l == "ng"), "ng unresolved in {lhs:?}");
    assert!(!lhs.iter().any(|l| l.starts_with('{')), "{lhs:?}");
    let stacked: Vec<_> = m
        .continuous_assigns
        .iter()
        .map(|ca| ca.lhs_expr())
        .filter(|l| selects_a_part_select(l))
        .map(|l| text(&l))
        .collect();
    // The out-of-range actual has no bits of `q` to name and keeps its form.
    assert_eq!(stacked, ["q[5:4][0]"]);
}

/// §11.5.1, §23.3.3.3: the bits of a part-select actual are contiguous, so a
/// range of the port is a part-select of the same net. A port passed down
/// again (`.q(p[7:0])`, `.q(p)`, `.q(p[3:0])`) keeps a part-select actual,
/// also when the labels of the port and the actual differ (`.p(ne[9:2])`).
#[test]
fn a_range_of_the_port_stays_a_part_select_of_the_net() {
    let m = elaborate();
    let all = assigns(&m);
    let actual = |port: &str| {
        all.iter()
            .find(|(l, _)| l == port)
            .map(|(_, r)| r.clone())
            .unwrap_or_else(|| panic!("no connection of {port} in {all:?}"))
    };
    assert_eq!(actual("u9.d.q"), "n[7:0]");
    assert_eq!(actual("u11.d.q"), "nw[7:0]");
    assert_eq!(actual("u12.d.q"), "nl[3:0]");
    assert_eq!(actual("u13.d.q"), "ne[9:2]");
}
