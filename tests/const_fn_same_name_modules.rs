//! §13.4.3: a constant-function call resolves to the declaration of the
//! module that makes the call.
//!
//! `ElaboratedModule::functions` is keyed by the BARE function name across the
//! whole design and `insert_if_absent_with` keeps the FIRST registration, so
//! two modules that each declare a helper of the same name shared one body.
//! verilog-axi's `axi_interconnect` and `axi_apb_bridge` both declare
//! `calcBaseAddrs`; the bridge's `parameter BASE_ADDR_INT = BASE_ADDR ?
//! BASE_ADDR : calcBaseAddrs(0)` folded through the interconnect's body, whose
//! `M_COUNT`/`M_REGIONS` the bridge does not declare. The replication count
//! was then 0, the folded literal 1 bit wide, and the whole 128-bit APB
//! address map collapsed to a 32-bit zero — every APB slave decoded to region
//! 0 and the FPGA bypass bus never acknowledged a write.

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(&[src.to_string()], Some("top"), &[], &["top.sv".into()], &[])
        .unwrap_or_else(|e| panic!("{e}\n{src}"))
        .1
}

/// The FIRST instance's helper must not be used to fold the second module's.
#[test]
fn same_named_helper_uses_the_calling_modules_own_body() {
    let src = "\
module other ();
    function automatic [64-1:0] calcBaseAddrs(input [31:0] d);
        integer i;
        begin
            calcBaseAddrs = 64'd0;
            for (i = 0; i < 2; i = i + 1) calcBaseAddrs[i*32+:32] = 32'hBAD0_0000 + i;
        end
    endfunction
    localparam [63:0] Q = calcBaseAddrs(0);
endmodule

module child #(parameter integer COUNT = 4) ();
    function automatic [COUNT*32-1:0] calcBaseAddrs(input [31:0] d);
        integer i;
        begin
            calcBaseAddrs = {COUNT*32{1'b0}};
            for (i = 0; i < COUNT; i = i + 1) calcBaseAddrs[i*32+:32] = 32'h1000 * (i + 1);
        end
    endfunction
    localparam [COUNT*32-1:0] BASE = calcBaseAddrs(0);
endmodule

module top;
    other u_other ();
    child #(.COUNT(4)) u_child ();
endmodule
";
    let m = elaborate(src);
    // `other` folded through its own body.
    assert_eq!(
        m.parameters.get("u_other.Q").and_then(|v| v.to_u64()),
        Some(0xBAD0_0001_BAD0_0000),
        "u_other.Q: {src}"
    );
    // `child` folded through ITS body: 0x1000, 0x2000, 0x3000, 0x4000 from LSB.
    let base = m.parameters.get("u_child.BASE").unwrap_or_else(|| {
        panic!("u_child.BASE missing; keys: {:?}", m.parameters.keys().collect::<Vec<_>>())
    });
    assert_eq!(base.width, 128, "u_child.BASE width");
    let words: Vec<Option<u64>> = (0..4)
        .map(|i| base.range_select(i * 32 + 31, i * 32).to_u64())
        .collect();
    assert_eq!(
        words,
        vec![Some(0x1000), Some(0x2000), Some(0x3000), Some(0x4000)],
        "u_child.BASE words: {src}"
    );
}
