//! IEEE 1800-2023 §28.14 (Table 28-8): a resistive MOS switch (`rnmos`, `rpmos`, `rcmos`)
//! reduces the strength of the value it passes, so a strong data value
//! leaves it as a pull. The resistive switches were lowered like `nmos`,
//! `pmos` and `cmos`, driving their output strong.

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

/// A driver at pull strength: `$__pull(value, code)`, or the switch fold
/// `$__sres(width, code, control, data)` it becomes, with the pull code
/// (strength 5 on both sides, `5 * 8 + 5`).
fn at_pull(driver: &str) -> bool {
    driver.contains("name: \"$__pull\"")
        || (driver.contains("name: \"$__sres\"") && driver.contains("value: \"00101101\""))
}

#[test]
fn resistive_mos_switches_drive_at_pull_strength() {
    let m = elaborate(
        "module top;
           reg d = 0, g = 0, h = 1;
           wire on, op, oc, n, p, c;
           rnmos rn (on, d, h);
           rpmos rp (op, d, g);
           rcmos rc (oc, d, h, g);
           nmos  nn (n, d, h);
           pmos  pp (p, d, g);
           cmos  cc (c, d, h, g);
         endmodule",
    );
    for net in ["on", "op", "oc"] {
        let d = drivers_of(&m, net);
        assert_eq!(d.len(), 1, "{net}: {d:?}");
        assert!(at_pull(&d[0]), "{net} is not driven at pull strength: {}", d[0]);
    }
    for net in ["n", "p", "c"] {
        let d = drivers_of(&m, net);
        assert_eq!(d.len(), 1, "{net}: {d:?}");
        assert!(!at_pull(&d[0]), "{net} lost its strong drive: {}", d[0]);
    }
}
