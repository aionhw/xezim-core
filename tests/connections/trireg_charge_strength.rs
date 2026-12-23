//! IEEE 1800-2023 §6.3.2.1, §6.6.4: the charge strength of a trireg
//! declaration is the strength of the value it stores. Every trireg stored
//! its value as a medium charge, and one with a driver of pull strength
//! stored none.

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

/// The strengths `(s0, s1)` of the drivers of `net`, its charge last.
fn strengths(m: &ElaboratedModule, net: &str) -> Vec<(u8, u8)> {
    m.strength_drivers[net]
        .iter()
        .map(|d| (d.s0, d.s1))
        .collect()
}

#[test]
fn a_trireg_stores_its_value_at_its_declared_charge_strength() {
    let m = elaborate(
        "module sub(input d, en);
           trireg (large) t;
           bufif1 (t, d, en);
         endmodule
         module top;
           reg d, en;
           trireg (small) s;
           trireg (medium) m;
           trireg (large) l;
           trireg n;
           bufif1 (s, d, en);
           bufif1 (m, d, en);
           bufif1 (l, d, en);
           bufif1 (n, d, en);
           sub u(d, en);
         endmodule",
    );
    for (net, charge) in [("s", 1), ("m", 2), ("l", 4), ("n", 2), ("u.t", 4)] {
        assert_eq!(strengths(&m, net), [(6, 6), (charge, charge)], "{net}");
    }
}

#[test]
fn a_trireg_driven_at_pull_strength_stores_a_charge() {
    let m = elaborate(
        "module top;
           reg d, en;
           trireg t;
           assign (pull0, pull1) t = en ? d : 1'bz;
         endmodule",
    );
    assert_eq!(strengths(&m, "t"), [(5, 5), (2, 2)]);
}
