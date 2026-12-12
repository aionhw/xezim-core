//! §23.3.2.3, §23.3.2.4, §23.9: an implicit `.name` connection, and each
//! port a `.*` fills, connects the net of that name visible at the
//! instance. Inside a generate block that is the block's own net (or an
//! enclosing block's), which hides a same-named net of the module; the
//! connection named the module's net, or nothing when only the block
//! declared it. Run-time reads are pinned in xezim's
//! `tests/hierarchy/generate_implicit_port_connections.rs`.

use xezim_core::ast::expr::{ExprKind, Expression};

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    let mut m = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    m.materialize_pending();
    m
}

fn text(e: &Expression) -> String {
    match &e.kind {
        ExprKind::Ident(h) => h
            .path
            .iter()
            .map(|s| s.name.name.as_str())
            .collect::<Vec<_>>()
            .join("."),
        ExprKind::Paren(inner) => text(inner),
        // A net with several drivers reads their resolution (§6.6.1).
        ExprKind::SystemCall { name, args } if name == "$__wres" => {
            let mut drivers: Vec<_> = args.iter().map(text).collect();
            drivers.sort();
            drivers.join("|")
        }
        _ => "?".to_string(),
    }
}

/// Every port connection of the design as `(lhs, rhs)` text.
fn connections(m: &xezim_core::ElaboratedModule) -> Vec<(String, String)> {
    m.continuous_assigns
        .iter()
        .map(|ca| (text(&ca.lhs_expr()), text(&ca.rhs_expr())))
        .collect()
}

const SRC: &str = r#"
module drv (output logic o);
  initial o = 1;
endmodule
module rd (input logic o);
endmodule
module top;
  wire o;
  if (1) begin : gi
    wire o;
    drv u(.o);
  end
  for (genvar k = 0; k < 2; k++) begin : g
    wire o;
    drv u(.*);
  end
  if (1) begin : outer
    wire o;
    if (1) begin : inner
      rd r(.o);
    end
    if (1) begin : inner2
      wire o;
      rd r(.*);
    end
  end
  case (1)
    1: begin : gc
      drv u(.o);
    end
  endcase
  drv ut(.o);
endmodule
"#;

#[test]
fn implicit_connections_in_generate_blocks_name_the_block_net() {
    let m = elaborate(SRC);
    let pairs = connections(&m);
    for pair in [
        ("gi.o", "gi.u.o"),
        ("g[0].o", "g[0].u.o"),
        ("g[1].o", "g[1].u.o"),
        ("outer.inner.r.o", "outer.o"),
        ("outer.inner2.r.o", "outer.inner2.o"),
        // The `case` block declares no `o`: its instance drives the module's.
        ("o", "gc.u.o|ut.o"),
    ] {
        let pair = (pair.0.to_string(), pair.1.to_string());
        assert!(pairs.contains(&pair), "missing {pair:?} in {pairs:?}");
    }
    // Only the `case` block's instance and the module's own connect the
    // module's `o`.
    let module_o: Vec<_> = pairs.iter().filter(|(l, r)| l == "o" || r == "o").collect();
    assert_eq!(
        module_o.len(),
        1,
        "instances connected to the module's o: {module_o:?}"
    );
}
