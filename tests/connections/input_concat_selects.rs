//! §11.4.12, §23.3.3.2: a constant select of an input port connected to a
//! concatenation reads the net behind it. The whole concatenation was copied
//! under every select, so a netlist's bus of N bits took N * N parts, and that
//! again at each level of hierarchy it went through.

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

/// `{nm[n-1], .., nm[0]}`
fn bits(nm: &str, n: usize) -> String {
    let parts: Vec<String> = (0..n).rev().map(|i| format!("{nm}[{i}]")).collect();
    format!("{{{}}}", parts.join(", "))
}

/// The assigns below `top`, gates included, as text, longest last.
fn gate_inputs(src: &str) -> Vec<String> {
    let m = elaborate(src);
    let mut out: Vec<String> = m
        .pending_cont_assign
        .iter()
        .map(|p| format!("{:?}", p.materialize_ref(&m.parameters)))
        .collect();
    out.sort_by_key(|s| s.len());
    out
}

/// A bus of `n` bits through two levels of hierarchy, connected as `actual`.
fn bus(n: usize, decls: &str, actual: &str) -> String {
    let gates: String = (0..n)
        .map(|i| format!("not g{i}(y[{i}], a[{i}]);\n"))
        .collect();
    let inner = bits("a", n);
    let m = n - 1;
    format!(
        "module leaf(input [{m}:0] a, output [{m}:0] y);\n{gates}endmodule\n\
         module mid(input [{m}:0] a, output [{m}:0] y); leaf u(.a({inner}), .y(y)); endmodule\n\
         module top; {decls} wire [{m}:0] y; mid u(.a({actual}), .y(y)); endmodule\n"
    )
}

/// The largest expression does not grow with the width of the bus.
#[test]
fn a_select_does_not_copy_the_concatenation() {
    let longest = |n: usize| {
        let half = n / 2;
        let by_bit = bus(n, &format!("wire [{}:0] w;", n - 1), &bits("w", n));
        let mixed = bus(
            n,
            &format!("wire [{}:0] v; wire [0:{}] x;", half - 1, half - 2),
            "{v, {x, 1'b0}}",
        );
        [by_bit, mixed].map(|src| {
            let inputs = gate_inputs(&src);
            assert!(inputs.len() >= n, "{} assigns", inputs.len());
            inputs[inputs.len() / 2].len()
        })
    };
    let (small, large) = (longest(16), longest(64));
    for (s, l) in small.iter().zip(large) {
        // Longer names and line numbers only.
        assert!(l < s + s / 4, "16 bits: {s}, 64 bits: {l}");
    }
}
