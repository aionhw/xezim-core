//! §27.4: a generate loop has as many iterations as its header gives, in the
//! top module and in an instance. An instance's loop stopped at 10000
//! iterations without a message, and the top module's was an error there.
//! A loop that repeats a genvar value or never ends is an error in both.

use std::fmt::Write;

fn elaborate(src: &str) -> Result<xezim_core::ElaboratedModule, String> {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".into()],
        &[],
    )
    .map(|(_, m)| m)
}

/// The iterations of loop `g`, each of which declares a net `n`.
fn iterations(m: &xezim_core::ElaboratedModule) -> usize {
    m.signals
        .iter()
        .filter(|(name, _)| name.contains("g[") && name.ends_with("].n"))
        .count()
}

/// `body` as the top module, and as a module instantiated in it.
fn both(params: &str, body: &str) -> [String; 2] {
    let mut child = String::new();
    write!(child, "module sub #({params}) (); {body} endmodule\n").unwrap();
    [
        format!("module top #({params}) (); {body} endmodule\n"),
        format!("{child}module top; sub u(); endmodule\n"),
    ]
}

#[test]
fn a_loop_over_10000_iterations_is_complete() {
    for src in both(
        "parameter N = 10003",
        "for (genvar i = 0; i < N; i++) begin : g wire n; end",
    ) {
        let m = elaborate(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
        assert_eq!(iterations(&m), 10003, "{src}");
    }
}

/// A bound that is a localparam of the body, and steps that skip or descend.
#[test]
fn a_loop_ends_where_its_condition_does() {
    for (header, n) in [
        ("i = 1; i != L; i++", 12000),
        ("i = 12000; i >= 0; i--", 12001),
        ("i = 0; i < 3 * L; i += 3", 12001),
        ("i = 1; i < 1 << 20; i = i * 2", 20),
    ] {
        let body = format!(
            "localparam L = 12001; \
             for (genvar i = {header}) begin : g wire [i:i] n; end"
        )
        .replace("i = i = ", "i = ");
        for src in both("parameter P = 1", &body) {
            let m = elaborate(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
            assert_eq!(iterations(&m), n, "{src}");
        }
    }
}

#[test]
fn a_repeated_genvar_value_is_an_error() {
    for src in both(
        "parameter P = 1",
        "wire [7:0] w; for (genvar i = 0; i < 8; i = (i + 1) % 5) begin : g assign w[i] = 1; end",
    ) {
        let e = elaborate(&src)
            .err()
            .unwrap_or_else(|| panic!("accepted: {src}"));
        assert!(e.contains("repeats the value") && e.contains("'i'"), "{e}");
    }
}

#[test]
fn an_endless_loop_is_an_error() {
    for src in both(
        "parameter P = 1",
        "wire w; for (genvar i = 0; i >= 0; i++) begin : g assign w = 1; end",
    ) {
        let e = elaborate(&src)
            .err()
            .unwrap_or_else(|| panic!("accepted: {src}"));
        assert!(e.contains("without its condition becoming false"), "{e}");
    }
}
