//! IEEE 1800-2023 §28.8, §28.14 (Table 28-8): a resistive bidirectional
//! switch (`rtran`, `rtranif0`, `rtranif1`) reduces the strength of the value
//! it passes, so a strong value arrives at the other terminal as a pull. The
//! resistive switches were merged with `tran` into one net and passed the
//! value strong.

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

/// The drivers of `net`, in debug form.
fn drivers_of(m: &ElaboratedModule, net: &str) -> Vec<String> {
    m.continuous_assigns
        .iter()
        .map(|ca| format!("{ca:?}"))
        .filter(|d| d.contains(&format!("name: \"{net}\"")))
        .collect()
}

/// A driver at pull strength: `$__pull(value, code)`, or the fold
/// `$__sres(width, code, control, data)` it becomes, with the pull code
/// (strength 5 on both sides, `5 * 8 + 5`).
fn at_pull(driver: &str) -> bool {
    driver.contains("name: \"$__pull\"")
        || (driver.contains("name: \"$__sres\"") && driver.contains("value: \"00101101\""))
}

#[test]
fn resistive_bidirectional_switches_pass_a_strong_value_at_pull() {
    let m = elaborate(
        "module top;
           reg en = 1, dis = 0;
           wire a, b, c, d, e, f, g, h;
           assign b = 1'b1;
           assign d = 1'b1;
           assign f = 1'b1;
           assign h = 1'b1;
           rtran    (a, b);
           rtranif1 (c, d, en);
           rtranif0 (e, f, dis);
           tran     (g, h);
         endmodule",
    );
    for net in ["a", "c", "e"] {
        let d = drivers_of(&m, net);
        assert!(!d.is_empty(), "{net} has no driver");
        assert!(d.iter().all(|d| at_pull(d)), "{net} is not driven at pull strength: {d:?}");
    }
    // The driven terminal keeps its own strong driver.
    for net in ["b", "d", "f"] {
        let d = drivers_of(&m, net);
        assert!(!d.is_empty(), "{net} has no driver");
        assert!(d.iter().all(|d| !at_pull(d)), "{net} lost its strong drive: {d:?}");
    }
}

#[test]
fn resistive_switch_beside_a_tran_keeps_its_reduction() {
    // `x` reaches `y` through a `tran` (no reduction) and `z` through an
    // `rtran` (reduced): the merged `tran` net must not swallow the `rtran`.
    let m = elaborate(
        "module top;
           wire x, y, z;
           assign x = 1'b1;
           tran  (x, y);
           rtran (y, z);
         endmodule",
    );
    let d = drivers_of(&m, "z");
    assert!(!d.is_empty(), "z has no driver");
    assert!(d.iter().all(|d| at_pull(d)), "z is not driven at pull strength: {d:?}");
}
