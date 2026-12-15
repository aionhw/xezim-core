//! A.1.4, §23.4, §25.3: an interface declared inside a module
//! (`non_port_module_item ::= interface_declaration`) is parsed, hoisted as an
//! interface definition, and instantiated in that module; a header default of
//! a nested interface or module may name the enclosing module's parameters.

use xezim_core::value::Value;

fn elaborate(src: &str) -> xezim_core::elaborate::ElaboratedModule {
    let (_, m) = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .unwrap_or_else(|e| panic!("elaboration failed: {e}"));
    m
}

#[test]
fn nested_interface_is_an_interface_with_outer_parameter_default() {
    let m = elaborate(
        "\
module outer #(int P = 7);
  interface inner_if #(int ID = P) (input bit clk);
    logic [7:0] d;
    function int get_id(); return ID; endfunction
  endinterface
  bit clk;
  inner_if u_if(clk);
  inner_if #(.ID(3)) v_if(clk);
endmodule
module top; outer o7 (); outer #(9) o9 (); endmodule
",
    );
    assert!(m.interfaces.contains("inner_if"), "interfaces: {:?}", m.interfaces);
    let get = |k: &str| m.parameters.get(k).and_then(Value::to_u64);
    assert_eq!(get("o7.u_if.ID"), Some(7));
    assert_eq!(get("o9.u_if.ID"), Some(9));
    assert_eq!(get("o7.v_if.ID"), Some(3));
    assert_eq!(get("o9.v_if.ID"), Some(3));
}

#[test]
fn nested_module_header_default_reads_outer_parameter() {
    let m = elaborate(
        "\
module outer #(int P = 7);
  module inner #(int ID = P + 1) ();
  endmodule
  inner u ();
endmodule
module top; outer #(9) o (); endmodule
",
    );
    assert_eq!(m.parameters.get("o.u.ID").and_then(Value::to_u64), Some(10));
}
