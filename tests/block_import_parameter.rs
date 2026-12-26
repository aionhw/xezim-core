//! IEEE 1800-2017 §26.3: a parameter that a block imports has the package's
//! value there. Only a module's import registers the parameter in the module
//! under its bare name, so the package-scope pass has to name the package in
//! such a reference. It was left bare, and read as 0 or x when run.

/// The top's procedures after elaboration, as text.
fn procedures(body: &str) -> String {
    let src = format!(
        "package p; parameter int PP = 12; endpackage\n\
         module top; int v; {body} endmodule\n"
    );
    let (_, m) = xezim_core::parse_and_elaborate_multi(
        &[src.clone()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .unwrap_or_else(|e| panic!("{e}\n{src}"));
    m.initial_blocks.iter().map(|b| format!("{:?}", b.stmt)).collect()
}

#[test]
fn a_parameter_imported_in_a_block_names_its_package() {
    for body in [
        "initial begin v = p::PP; end",
        "initial begin import p::PP; v = PP; end",
        "initial begin import p::*; v = PP; end",
        "initial begin import p::PP; begin v = PP; end end",
        "initial begin import p::PP; bit [PP-1:0] w; w = '1; end",
    ] {
        let text = procedures(body);
        // A `p::` prefix is a scoped path segment.
        assert!(text.contains("scoped: true"), "`{body}`: {text}");
    }
}

#[test]
fn a_nearer_declaration_hides_the_imported_parameter() {
    let text = procedures("initial begin import p::*; begin int PP; v = PP; end end");
    assert!(!text.contains("scoped: true"), "{text}");
}
