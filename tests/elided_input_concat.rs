//! §11.4.12, §23.3.3.2: a constant select of an input port connected to a
//! concatenation reads the net behind it also when the port's own net is left
//! out (`set_port_elision`, as in a run without waveforms or VPI). A binary of
//! its own, because the switch is process-wide.

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".into()],
        &[],
    )
    .unwrap_or_else(|e| panic!("{e}\n{src}"))
    .1
}

/// The length of the median assign of an `n`-bit bus that goes bit by bit
/// through two levels of hierarchy.
fn median_assign(n: usize) -> usize {
    let bits = |net: &str| {
        let parts: Vec<String> = (0..n).rev().map(|i| format!("{net}[{i}]")).collect();
        format!("{{{}}}", parts.join(", "))
    };
    let gates: String = (0..n)
        .map(|i| format!("not g{i}(y[{i}], a[{i}]);\n"))
        .collect();
    let (m, a, w) = (n - 1, bits("a"), bits("w"));
    let e = elaborate(&format!(
        "module leaf(input [{m}:0] a, output [{m}:0] y);\n{gates}endmodule\n\
         module mid(input [{m}:0] a, output [{m}:0] y); leaf u(.a({a}), .y(y)); endmodule\n\
         module top; wire [{m}:0] w, y; mid u(.a({w}), .y(y)); endmodule\n"
    ));
    assert_eq!(e.elided_port_count, 2, "both `a` ports are left out");
    let mut sizes: Vec<usize> = e
        .pending_cont_assign
        .iter()
        .map(|p| format!("{:?}", p.materialize_ref(&e.parameters)).len())
        .collect();
    assert!(sizes.len() >= n, "{} assigns", sizes.len());
    sizes.sort_unstable();
    sizes[sizes.len() / 2]
}

#[test]
fn a_select_of_an_elided_port_does_not_copy_the_concatenation() {
    xezim_core::elaborate::set_port_elision(true);
    let (small, large) = (median_assign(16), median_assign(64));
    // Longer names and line numbers only.
    assert!(
        large < small + small / 4,
        "16 bits: {small}, 64 bits: {large}"
    );
}
