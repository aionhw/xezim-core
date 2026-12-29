//! IEEE 1800-2023 §28.13, §28.14, §28.15: a switch passes the strength of
//! what drives it. A supply terminal conducted nothing (the far terminal
//! read high-impedance), a pull or weak driver was boosted to strong
//! through a `tran`, and a MOS switch boosted its data terminal's pull to
//! strong (a resistive MOS left it at pull instead of weak).

use xezim_core::ElaboratedModule;

fn elaborate(src: &str) -> ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["t.sv".to_string()],
        &[],
    )
    .map(|(_, mut m)| {
        m.materialize_pending();
        m
    })
    .expect("elaborates")
}

/// The strengths `(s0, s1)` of the drivers of `net`.
fn strengths(m: &ElaboratedModule, net: &str) -> Vec<(u8, u8)> {
    m.strength_drivers
        .get(net)
        .map(|ds| ds.iter().map(|d| (d.s0, d.s1)).collect())
        .unwrap_or_default()
}

#[test]
fn supply_pull_and_weak_terminals_conduct_at_their_strength() {
    let m = elaborate(
        "module top;
           supply1 p;
           wire d, a, b, c, e;
           assign (pull1, pull0) d = 1'b1;
           tran (p, a);
           rtran (p, b);
           tran (d, c);
           rtran (d, e);
         endmodule",
    );
    // §28.13: supply through a tran is strong, which needs no record;
    // §28.14: through an rtran it is pull.
    assert!(m.signals.contains_key("a") && strengths(&m, "a").is_empty(), "a: {:?}", strengths(&m, "a"));
    assert!(strengths(&m, "b").contains(&(5, 5)), "b: {:?}", strengths(&m, "b"));
    // A pull driver keeps its strength through a tran, reduces to weak
    // through an rtran.
    assert!(strengths(&m, "c").contains(&(5, 5)), "c: {:?}", strengths(&m, "c"));
    assert!(strengths(&m, "e").contains(&(3, 3)), "e: {:?}", strengths(&m, "e"));
}

#[test]
fn a_mos_switch_passes_its_data_strength() {
    let m = elaborate(
        "module top;
           supply1 p;
           wire d, a, b, c, e;
           pullup (d);
           nmos (a, d, 1'b1);
           rnmos (b, d, 1'b1);
           nmos (c, p, 1'b1);
           rnmos (e, p, 1'b1);
         endmodule",
    );
    assert!(strengths(&m, "a").contains(&(5, 5)), "a: {:?}", strengths(&m, "a"));
    assert!(strengths(&m, "b").contains(&(3, 3)), "b: {:?}", strengths(&m, "b"));
    assert!(strengths(&m, "c").contains(&(6, 6)), "c: {:?}", strengths(&m, "c"));
    assert!(strengths(&m, "e").contains(&(5, 5)), "e: {:?}", strengths(&m, "e"));
}

#[test]
fn a_strong_mos_output_is_a_plain_tristate() {
    let m = elaborate(
        "module top;
           reg d, c;
           wire s, a, b, e;
           assign s = d;
           nmos (a, d, c);
           pmos (b, s, c);
           cmos (e, s, c, ~c);
         endmodule",
    );
    // §28.7: the control stays apart from the data, so that an unknown
    // control is `L` or `H`, and no strength marker is left on the driver.
    for net in ["a", "b", "e"] {
        let ds = &m.strength_drivers[net];
        assert!(ds.len() == 1 && ds[0].ctl.is_some() && (ds[0].s0, ds[0].s1) == (6, 6), "{net}");
        let ca = m
            .continuous_assigns
            .iter()
            .find(|ca| ca.lhs_ident_name().as_deref() == Some(net))
            .expect("driven");
        assert!(
            matches!(ca.rhs_expr().kind, xezim_core::ast::expr::ExprKind::Conditional { .. }),
            "{net}: {:?}",
            ca.rhs_expr().kind
        );
    }
}

#[test]
fn strength_follows_chains_of_switches_and_ports() {
    let m = elaborate(
        "module pass (output o, input d); nmos (o, d, 1'b1); endmodule
         module top;
           wire d, a, b, t1, t2, c, e, o, s, f, g;
           nmos (b, a, 1'b1);
           nmos (a, d, 1'b1);
           pullup (d);
           tran (t1, t2);
           tran (d, t1);
           nmos (c, t2, 1'b1);
           pass u (o, d);
           assign s = 1'b1;
           pulldown (f);
           nmos (f, s, 1'b1);
           nmos (g, f, 1'b1);
         endmodule",
    );
    // Through two MOS switches, whatever their order in the source.
    assert!(strengths(&m, "a").contains(&(5, 5)), "a: {:?}", strengths(&m, "a"));
    assert!(strengths(&m, "b").contains(&(5, 5)), "b: {:?}", strengths(&m, "b"));
    // Through two bidirectional switches, the far one first, then a MOS.
    assert!(strengths(&m, "t2").contains(&(5, 5)), "t2: {:?}", strengths(&m, "t2"));
    assert!(strengths(&m, "c").contains(&(5, 5)), "c: {:?}", strengths(&m, "c"));
    // Through an input port.
    assert!(strengths(&m, "u.o").contains(&(5, 5)), "u.o: {:?}", strengths(&m, "u.o"));
    // A strong MOS switch overrides the pulldown on its output, so the
    // switch that reads it passes a strong value.
    assert!(strengths(&m, "g").contains(&(6, 6)), "g: {:?}", strengths(&m, "g"));
}

#[test]
fn a_trireg_charge_is_no_driver_of_its_own_net() {
    let m = elaborate(
        "module top;
           reg d;
           trireg (large) t;
           wire b;
           assign (weak0, weak1) t = d;
           tran (t, b);
         endmodule",
    );
    // §6.6.4: the weak driver overrides the charge, which is the last entry
    // and the only one at its level.
    assert_eq!(strengths(&m, "t"), [(3, 3), (4, 4)]);
    assert_eq!(strengths(&m, "b").iter().filter(|s| **s == (4, 4)).count(), 1);
}
