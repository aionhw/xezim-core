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
    // §28.13: supply through a tran conducts (recorded at the supply
    // terminal's strength; the resolved value is strong); §28.14: through
    // an rtran it is pull.
    assert!(strengths(&m, "a").contains(&(7, 7)), "a: {:?}", strengths(&m, "a"));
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
