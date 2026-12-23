//! §14.3, §25.3: the clocking event of a clocking block may be a member of
//! an interface port (`@(posedge tif.clk)`). The parser kept only the first
//! name component and the instance rewrite mapped it to the connected
//! interface instance itself, so the block's clock was `i0`, not
//! `i0.clk`, and `@(cb)` / `##n` never returned. Run-time behaviour is
//! pinned in xezim's tests.

const SRC: &str = r#"
interface ifc (input logic clk);
  logic d;
endinterface
module prg (ifc tif);
  default clocking cb @(posedge tif.clk);
  endclocking
  clocking cn @(negedge tif.clk);
  endclocking
endmodule
module dclk;
  logic clk = 0;
  ifc i0 (clk);
  prg p0 (i0);
endmodule
"#;

#[test]
fn clocking_event_on_interface_port_member_resolves_to_member() {
    let (_, mut m) = xezim_core::parse_and_elaborate_multi(
        &[SRC.to_string()],
        Some("dclk"),
        &[],
        &["dclk.sv".to_string()],
        &[],
    )
    .expect("elaborate");
    m.materialize_pending();
    let clk_of = |cb: &str| {
        m.clocking_blocks
            .get(cb)
            .unwrap_or_else(|| panic!("clocking block {cb}: {:?}", m.clocking_blocks.keys().collect::<Vec<_>>()))
            .clock_signal
            .as_ref()
            .map(|i| i.name.clone())
    };
    assert_eq!(clk_of("p0.cb").as_deref(), Some("i0.clk"));
    assert_eq!(clk_of("p0.cn").as_deref(), Some("i0.clk"));
}
