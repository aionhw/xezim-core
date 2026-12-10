//! IEEE 1800-2023 §23.5: a definition written `module m(.*);` takes its ports
//! from the `extern module m(...);` prototype of the same name.
//!
//! The prototype was skipped through its `;`, and the `(.*)` header then hit
//! a parse error ("expected identifier, found Star"). The prototype's port
//! list is now kept by name and the `(.*)` header takes it.

fn elaborate(src: &str, top: &str) -> Result<xezim_core::elaborate::ElaboratedModule, String> {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some(top),
        &[],
        &["extern.sv".to_string()],
        &[],
    )
    .map(|r| r.1)
}

#[test]
fn module_takes_the_ports_of_its_prototype() {
    let elab = elaborate(
        r#"extern module m(input a, output b);
module m(.*);
  assign b = ~a;
endmodule
module top;
  logic x = 1, y;
  m u(.a(x), .b(y));
endmodule"#,
        "top",
    )
    .expect("elaborate");
    assert!(
        elab.signals.contains_key("u.a") && elab.signals.contains_key("u.b"),
        "the instance has the prototype's ports"
    );
}

#[test]
fn interface_takes_the_ports_of_its_prototype() {
    let elab = elaborate(
        r#"extern interface bus(input logic clk);
interface bus(.*);
  logic d;
endinterface
module top;
  logic c;
  bus i(.clk(c));
endmodule"#,
        "top",
    )
    .expect("elaborate");
    assert!(elab.signals.contains_key("i.clk"), "the interface has the prototype's port");
}

#[test]
fn wildcard_header_without_a_prototype_is_an_error() {
    let err = elaborate(
        r#"module m(.*);
endmodule
module top; m u(); endmodule"#,
        "top",
    )
    .err()
    .expect("a (.*) header with no prototype must not elaborate");
    assert!(
        err.contains("needs a preceding extern declaration"),
        "the error names the missing prototype: {err}"
    );
}

#[test]
fn an_explicit_port_list_after_a_prototype_is_unchanged() {
    elaborate(
        r#"extern module m(input a, output b);
module m(input a, output b);
  assign b = ~a;
endmodule
module top;
  logic x = 1, y;
  m u(.a(x), .b(y));
endmodule"#,
        "top",
    )
    .expect("elaborate");
}
