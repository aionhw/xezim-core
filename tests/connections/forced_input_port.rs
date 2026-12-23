//! §10.6.2, §23.3.3: an input port that a `force` or `release` names keeps
//! its own storage, fed from its actual, when a variable is on either side,
//! so the force reaches the instance alone and not the signal connected to
//! it. A port that joins two nets stays merged (§23.3.3.7).
use xezim_core::elaborate::ElaboratedModule;

fn elaborate(source: String) -> ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(&[source], Some("top"), &[], &["top.sv".to_string()], &[])
        .expect("elaborate")
        .1
}

fn design(top_body: &str, child_body: &str) -> ElaboratedModule {
    elaborate(format!(
        "module child(input logic c, input logic d, output logic o, input logic [3:0] v);
  {child_body}
endmodule
module top; logic clk, en, out; logic [3:0] bus;
  child u(.c(clk), .d(en), .o(out), .v(bus));
  {top_body}
endmodule"
    ))
}

/// Whether the formal is merged into its actual's storage.
fn merged(design: &ElaboratedModule, formal: &str) -> bool {
    design.port_aliases.get(formal).is_some()
}

#[test]
fn a_forced_input_port_keeps_its_own_storage() {
    let d = design("initial begin force u.c = 0; release top.u.v[1]; end", "");
    assert!(!merged(&d, "u.c"));
    assert!(!merged(&d, "u.v"));
    // An input port that no force names is still merged.
    assert!(merged(&d, "u.d"));
}

#[test]
fn a_force_inside_the_instance_keeps_its_own_port() {
    let d = design("", "initial force c = 1;");
    assert!(!merged(&d, "u.c"));
    assert!(merged(&d, "u.d"));
}

#[test]
fn a_forced_output_port_is_still_merged() {
    let d = design("initial force u.o = 1;", "assign o = c;");
    assert!(merged(&d, "u.o"));
}

#[test]
fn a_force_through_a_generate_block_keeps_the_port() {
    let d = elaborate(
        "module child(input logic c, input logic d);
endmodule
module top; logic clk, en;
  for (genvar i = 0; i < 2; i++) begin : g
    child u(.c(clk), .d(en));
  end
  initial force g[0].u.c = 0;
endmodule"
            .to_string(),
    );
    assert!(!merged(&d, "g[0].u.c"));
    assert!(merged(&d, "g[0].u.d"));
}

#[test]
fn a_force_in_a_class_task_keeps_the_port() {
    let d = design(
        "class C; task t(); force top.u.c = 0; endtask endclass
  initial begin C k = new; k.t(); end",
        "",
    );
    assert!(!merged(&d, "u.c"));
    assert!(merged(&d, "u.d"));
}

#[test]
fn a_force_in_a_package_class_task_keeps_the_port() {
    let d = elaborate(
        "package p; class D; task t(); force top.u.c = 0; endtask endclass endpackage
module child(input logic c, input logic d);
endmodule
module top; logic clk, en;
  child u(.c(clk), .d(en));
  initial begin p::D k = new; k.t(); end
endmodule"
            .to_string(),
    );
    assert!(!merged(&d, "u.c"));
    assert!(merged(&d, "u.d"));
}

#[test]
fn a_forced_escaped_input_port_keeps_its_own_storage() {
    let d = elaborate(
        "module child(input logic \\c[0] , input logic \\d[1] );
endmodule
module top; logic clk, en;
  child u(.\\c[0] (clk), .\\d[1] (en));
  initial force u.\\c[0] = 0;
endmodule"
            .to_string(),
    );
    assert!(!merged(&d, "u.c[0]"));
    assert!(merged(&d, "u.d[1]"));
}

#[test]
fn a_forced_input_port_on_a_net_stays_merged() {
    let d = elaborate(
        "module child(input logic c, input logic d);
endmodule
module top; logic clk; wire w, en;
  assign w = clk;
  child u(.c(w), .d(en));
  initial force u.c = 0;
endmodule"
            .to_string(),
    );
    assert!(merged(&d, "u.c"));
    assert!(merged(&d, "u.d"));
}
