//! IEEE 1800-2023 §28.8, §28.16: the delay list of a `tranif0`/`tranif1`
//! is `#(turn-on, turn-off)`. It was dropped at elaboration, so the switch
//! conducted and opened in the time step its control changed. The control
//! now reaches the switch through a hidden net driven with the turn-on
//! delay on the conducting edge and the turn-off delay on the other.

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

#[test]
fn a_tranif_delay_reaches_a_hidden_control_net() {
    let m = elaborate(
        "`timescale 1ns/1ns
         module top;
           wire a, b, c;
           logic ctl, da;
           assign a = da;
           tranif1 #(5, 2) g(a, b, ctl);
           tranif0 #(1, 4) h(a, c, ctl);
         endmodule",
    );
    let drivers: Vec<String> = m
        .continuous_assigns
        .iter()
        .map(|ca| format!("{ca:?}"))
        .collect();
    // tranif1 #(5, 2): rise (turn-on) 5, fall (turn-off) 2.
    assert!(
        drivers
            .iter()
            .any(|d| d.contains("$tranctl") && d.contains("delay: 5")),
        "no delayed control net: {drivers:?}"
    );
    // tranif0 #(1, 4): the conducting edge is the fall, so rise is the
    // turn-off (4) and fall the turn-on (1).
    assert!(
        drivers
            .iter()
            .any(|d| d.contains("$tranctl") && d.contains("delay: 4")),
        "no swapped delayed control net: {drivers:?}"
    );
}
