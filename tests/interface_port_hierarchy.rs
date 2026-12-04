//! Hierarchical interface-port aliases survive elaboration (§25.3 / §23.8).
use xezim_core::elaborate::interface_ports;

#[test]
fn interface_ports_without_bodies_retain_their_connections() {
    let source = r#"
interface bus_if; logic [8:0] state; modport slv(output state); endinterface
module regs(bus_if.slv bus); endmodule
module bridge(interface bus); regs u_regs(bus); endmodule
module top;
 bus_if b[2]();
 for(genvar g=0;g<2;g++) begin: bank
   bridge u_bridge(b[g].slv);
 end
endmodule
"#;
    let (_, design) = xezim_core::parse_and_elaborate_multi(
        &[source.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate");
    for i in 0..2 {
        let formal = format!("bank[{i}].u_bridge.u_regs.bus");
        let name = format!("{formal}.state");
        assert!(design.interface_port_aliases.contains_key(&formal));
        assert_eq!(
            interface_ports::resolve(&name, &design.interface_port_aliases, "top"),
            format!("b[{i}].state")
        );
    }
}

#[test]
fn interface_port_aliases_keep_element_bindings_and_name_boundaries() {
    let mut aliases = xezim_core::hasher::HashMap::default();
    aliases.insert("u.bus".into(), "physical".into());
    aliases.insert("u.bus[0]".into(), "physical[3]".into());
    aliases.insert("v.port".into(), "u.bus[0]".into());
    for (name, expected) in [
        ("u.bus.state", "physical.state"),
        ("top.u.bus[0].state", "physical[3].state"),
        ("v.port.words[2]", "physical[3].words[2]"),
        ("u.buss.state", "u.buss.state"),
        ("u.busy", "u.busy"),
    ] {
        assert_eq!(interface_ports::resolve(name, &aliases, "top"), expected);
    }
    aliases.insert("physical".into(), "u.bus".into());
    assert!(!interface_ports::resolve("u.bus.state", &aliases, "top").is_empty());
}

#[test]
fn modport_member_access_rejects_omitted_signal_and_allows_declared_ones() {
    let bad_read = r#"
interface bus_if;
  logic clk = 0;
  logic [7:0] data;
  modport mp (output data);
endinterface
module consumer(bus_if.mp b);
  logic x;
  assign x = b.clk;
endmodule
module top;
  bus_if u_if();
  consumer u_c(u_if.mp);
endmodule
"#;
    let err = xezim_core::parse_and_elaborate_multi(
        &[bad_read.to_string()],
        Some("top"),
        &[],
        &["bad_read.sv".to_string()],
        &[],
    )
    .expect_err("reading b.clk omitted from modport must fail elaboration");
    assert!(err.contains("b.clk"), "unexpected error: {err}");

    let bad_write = r#"
interface bus_if;
  logic clk = 0;
  logic [7:0] data;
  modport mp (output data);
endinterface
module consumer(bus_if.mp b);
  initial b.clk = 1'b1;
endmodule
module top;
  bus_if u_if();
  consumer u_c(u_if.mp);
endmodule
"#;
    let err_w = xezim_core::parse_and_elaborate_multi(
        &[bad_write.to_string()],
        Some("top"),
        &[],
        &["bad_write.sv".to_string()],
        &[],
    )
    .expect_err("writing b.clk omitted from modport must fail elaboration");
    assert!(err_w.contains("b.clk"), "unexpected error: {err_w}");

    let good = r#"
interface bus_if;
  logic clk = 0;
  logic [7:0] data;
  modport mp (output data);
endinterface
module consumer(bus_if.mp b);
  assign b.data = 8'h55;
endmodule
module top;
  bus_if u_if();
  consumer u_c(u_if.mp);
endmodule
"#;
    xezim_core::parse_and_elaborate_multi(
        &[good.to_string()],
        Some("top"),
        &[],
        &["good.sv".to_string()],
        &[],
    )
    .expect("declared modport member write must elaborate cleanly");

    // §25.5.4 / §25.7: interface parameters remain readable through a modport.
    let good_param = r#"
interface bus_if #(parameter int W = 8);
  logic clk = 0;
  logic [W-1:0] data;
  modport mp (output data);
endinterface
module consumer(bus_if.mp b);
  logic [7:0] w;
  assign w = b.W;
  assign b.data = w;
endmodule
module top;
  bus_if u_if();
  consumer u_c(u_if.mp);
endmodule
"#;
    xezim_core::parse_and_elaborate_multi(
        &[good_param.to_string()],
        Some("top"),
        &[],
        &["good_param.sv".to_string()],
        &[],
    )
    .expect("reading interface parameter through modport must elaborate cleanly");
}
