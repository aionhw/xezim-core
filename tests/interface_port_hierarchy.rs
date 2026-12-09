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

/// §23.9: a subroutine's formal, or a local, named like an interface port
/// hides it, so `b.field` of a struct formal `b` is not a modport member access.
/// The member check still applies to the port itself inside the subroutine.
#[test]
fn modport_member_check_skips_names_a_subroutine_declares() {
    let elab = |body: &str| {
        let src = format!(
            r#"
interface bus_if; logic a; logic hidden; modport mp (input a); endinterface
module m(bus_if.mp b);
  typedef struct packed {{ logic [3:0] field; }} s_t;
  {body}
endmodule
module top; bus_if i(); m u(i); endmodule
"#
        );
        xezim_core::parse_and_elaborate_multi(&[src], Some("top"), &[], &["t.sv".into()], &[])
    };
    elab("function automatic logic [3:0] f(s_t b); return b.field; endfunction")
        .expect("a struct formal named like the port");
    elab("task automatic t(input s_t b, output logic [3:0] o); o = b.field; endtask")
        .expect("a task formal named like the port");
    elab("function logic [3:0] f; input s_t b; f = b.field; endfunction")
        .expect("a non-ANSI formal named like the port");
    elab("function automatic logic [3:0] f(); s_t b; b = '0; return b.field; endfunction")
        .expect("a local named like the port");
    elab("logic [3:0] o; initial begin s_t b; b = '0; o = b.field; end")
        .expect("a block local named like the port");
    let err = elab("function automatic logic f(); return b.hidden; endfunction")
        .expect_err("the port's own member outside the modport");
    assert!(err.contains("b.hidden"), "unexpected error: {err}");
}
