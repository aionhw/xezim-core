//! IEEE 1800-2017 §23.2.2.3, §25.5: an interface port takes no direction,
//! so one that follows an `output` port in an ANSI list is not an output.
//! It inherited the direction, and two such ports bound to one interface
//! instance were reported as multiple continuous drivers of it.

const SRC: &str = r#"
interface ifc;
  logic [7:0] a, b, c;
  modport pa (output a);
  modport pb (output b);
endinterface
module sub (
  output logic done,
  ifc.pa x,
  ifc.pb y,
  ifc z
);
  assign x.a = 8'h11;
  assign y.b = 8'h22;
  assign z.c = 8'h33;
  assign done = 1'b1;
endmodule
module top;
  ifc i ();
  logic done;
  sub u (.done(done), .x(i), .y(i), .z(i));
endmodule
"#;

#[test]
fn interface_ports_after_an_output_port_elaborate() {
    xezim_core::parse_and_elaborate_multi(
        &[SRC.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .unwrap_or_else(|e| panic!("elaboration failed: {e}"));
}

