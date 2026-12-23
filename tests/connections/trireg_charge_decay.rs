//! IEEE 1800-2023 §28.16.2: the third delay of a trireg declaration is the
//! charge decay time, not a turn-off delay. It was taken as a turn-off delay
//! and the charge never decayed.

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

/// `(rise, fall, turn-off)` of each continuous assignment to `net`.
fn delays_of(m: &ElaboratedModule, net: &str) -> Vec<(u64, Option<u64>, Option<u64>)> {
    m.continuous_assigns
        .iter()
        .filter(|ca| ca.lhs_ident_name().as_deref() == Some(net))
        .map(|ca| (ca.delay(), ca.delay_fall(), ca.delay_off()))
        .collect()
}

#[test]
fn each_bit_of_a_decaying_trireg_gets_a_decay_flag() {
    let m = elaborate(
        "module top;
           reg d, en;
           trireg (large) #(0, 0, 50) cap;
           trireg [1:0] #(0, 0, 7) v;
           bufif1 (cap, d, en);
           assign v = en ? {2{d}} : 2'bz;
         endmodule",
    );
    // A flag rises the decay time after the drivers turn off and falls at
    // once when one drives the bit again.
    assert_eq!(delays_of(&m, "cap$decay0"), [(50, Some(0), None)]);
    assert_eq!(delays_of(&m, "v$decay0"), [(7, Some(0), None)]);
    assert_eq!(delays_of(&m, "v$decay1"), [(7, Some(0), None)]);
    assert!(
        delays_of(&m, "cap").iter().all(|d| d.2.is_none()),
        "{:?}",
        delays_of(&m, "cap")
    );
}

#[test]
fn the_third_delay_of_a_trireg_is_no_turn_off_delay() {
    let m = elaborate(
        "module top;
           reg d, en;
           trireg #(2, 3, 5) b;
           wire #(2, 3, 5) w;
           bufif1 (b, d, en);
           bufif1 (w, d, en);
         endmodule",
    );
    let b: Vec<_> = m
        .continuous_assigns
        .iter()
        .filter(|ca| ca.lhs_ident_name().is_some_and(|n| n.starts_with('b')))
        .map(|ca| ca.delay_off())
        .collect();
    assert!(!b.is_empty() && b.iter().all(Option::is_none), "{b:?}");
    assert_eq!(delays_of(&m, "b$decay0"), [(3, Some(0), None)], "5 less the delay to x");
    assert!(
        delays_of(&m, "w").iter().any(|d| d.2 == Some(5)),
        "{:?}",
        delays_of(&m, "w")
    );
}
