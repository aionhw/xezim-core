//! §27.4: each loop-generate iteration implicitly declares a localparam
//! of the genvar's name and value in its block, referenceable by
//! hierarchical name (`b[1].g`). Elaboration registered no such
//! parameter, so the name resolved to nothing and read 0.

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".into()],
        &[],
    )
    .map(|(_, m)| m)
    .unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn param(m: &xezim_core::ElaboratedModule, name: &str) -> u64 {
    m.parameters
        .get(name)
        .unwrap_or_else(|| panic!("no parameter {name}: {:?}", m.parameters.keys()))
        .to_u64()
        .unwrap_or_else(|| panic!("parameter {name} is not a plain integer"))
}

#[test]
fn a_named_loop_block_registers_its_implicit_localparam() {
    let m = elaborate(
        "module top; genvar i; \
         for (i = 3; i < 5; i = i + 1) begin : b end endmodule",
    );
    assert_eq!(param(&m, "b[3].i"), 3);
    assert_eq!(param(&m, "b[4].i"), 4);
}

#[test]
fn an_unnamed_loop_block_registers_its_implicit_localparam() {
    let m = elaborate(
        "module top; \
         for (genvar g = 0; g < 2; g = g + 1) begin wire w; end endmodule",
    );
    assert_eq!(param(&m, "genblk1[0].g"), 0);
    assert_eq!(param(&m, "genblk1[1].g"), 1);
}

#[test]
fn nested_and_instantiated_loop_blocks_register_theirs() {
    let m = elaborate(
        "module child; genvar g; \
           for (g = 0; g < 2; g = g + 1) begin : b end endmodule \
         module top; genvar i, j; \
           for (i = 0; i < 2; i = i + 1) begin : b \
             for (j = 0; j < 2; j = j + 1) begin : c wire w; end \
           end \
           child u(); endmodule",
    );
    assert_eq!(param(&m, "b[1].i"), 1);
    assert_eq!(param(&m, "b[1].c[0].j"), 0);
    assert_eq!(param(&m, "b[0].c[1].j"), 1);
    assert_eq!(param(&m, "u.b[1].g"), 1);
}

#[test]
fn a_loop_inside_a_conditional_block_registers_its_implicit_localparam() {
    let m = elaborate(
        "module top; genvar g; \
         if (1) begin : a \
           for (g = 0; g < 2; g = g + 1) begin : b end \
         end endmodule",
    );
    assert_eq!(param(&m, "a.b[0].g"), 0);
    assert_eq!(param(&m, "a.b[1].g"), 1);
}
