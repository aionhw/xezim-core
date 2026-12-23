//! IEEE 1800-2023 §6.20.1: a block-scope `localparam` is a constant only in
//! its own scope. A variable a nested block declares with the same name hides
//! it there, so writing that variable is legal; after the nested block the
//! name is the constant again.

fn elaborate(src: &str) -> Result<xezim_core::ElaboratedModule, String> {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .map(|(_, m)| m)
    .map_err(|e| e.to_string())
}

#[test]
fn nested_variable_hides_block_localparam() {
    let src = "module top; initial begin localparam int N = 1; begin int N; N = 2; end end endmodule";
    elaborate(src).expect("a nested variable named like the localparam is writable");
}

#[test]
fn block_localparam_stays_constant_after_nested_shadow() {
    let src = "module top; initial begin localparam int N = 1; begin int N; N = 2; end N = 3; end endmodule";
    let err = elaborate(src).err().expect("the outer write must still be rejected");
    assert!(err.contains("Illegal write to constant identifier 'N'"), "{err}");
}
