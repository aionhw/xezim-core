//! IEEE 1800-2023 §13.4.3, §26.3: the actuals of a constant function call are
//! evaluated in the calling scope, so a package parameter that the calling
//! module imports (`vbits(NA)` under `import p::*`, or `import p::NA`) is
//! read there. In an instance whose parent does not import the package, the
//! instance's parameter map holds the parameter only as `p::NA`, the call's
//! actual was not a constant, and the dimension it sized was one bit wide.

use xezim_core::ElaboratedModule;

fn elaborate(source: &str) -> ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[source.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .unwrap_or_else(|e| panic!("{e}\n{source}"))
    .1
}

fn width(design: &ElaboratedModule, name: &str) -> u32 {
    design
        .signals
        .get(name)
        .unwrap_or_else(|| panic!("no signal {name}"))
        .width
}

#[test]
fn constant_function_actual_reads_a_parameter_the_instance_imports() {
    let design = elaborate(
        "\
package util_pkg;
  function automatic integer vbits(integer value);
    return (value == 1) ? 1 : $clog2(value);
  endfunction
  parameter int NA = 9;
  parameter int NB = 17;
endpackage
package cfg_pkg;
  typedef enum int { A, B, C, D, E, F, G, H, I, NumIdx } idx_e;
  parameter int NumAgents = int'(NumIdx);
endpackage
module m_body ();
  import util_pkg::*;
  logic [vbits(NA)-1:0] a;
  logic [util_pkg::vbits(NA)-1:0] b;
  logic [vbits(NA + 8)-1:0] c;
  typedef logic [vbits(NB)-1:0] t_t;
  t_t d;
endmodule
module m_hdr import cfg_pkg::*; #(parameter int P = 0) ();
  import util_pkg::vbits;
  logic [vbits(NumAgents)-1:0] idx;
endmodule
module m_item ();
  import util_pkg::vbits;
  import util_pkg::NB;
  logic [vbits(NB)-1:0] a;
endmodule
module m_port import util_pkg::*; (input logic [vbits(NA)-1:0] i);
endmodule
module m_gen ();
  import util_pkg::*;
  if (vbits(NA) == 4) begin : g4
    logic ok;
  end
endmodule
module top;
  logic [3:0] x;
  m_port up (.i(x));
  m_gen ug ();
  m_body ub ();
  m_hdr uh0 ();
  m_hdr #(.P(5)) uh1 ();
  m_item ui ();
endmodule
",
    );
    for (name, want) in [
        ("ub.a", 4),
        ("ub.b", 4),
        ("ub.c", 5),
        ("ub.d", 5),
        ("uh0.idx", 4),
        ("uh1.idx", 4),
        ("ui.a", 5),
        ("up.i", 4),
    ] {
        assert_eq!(width(&design, name), want, "{name}");
    }
    // §27.5: the generate condition `vbits(NA) == 4` holds.
    assert!(design.signals.contains_key("ug.g4.ok"));
}

#[test]
fn constant_function_actual_reads_each_instance_own_import() {
    // The same bare name from two packages: each module reads its own.
    let design = elaborate(
        "\
package pa;
  function automatic integer vbits(integer value);
    return (value == 1) ? 1 : $clog2(value);
  endfunction
  parameter int N = 9;
endpackage
package pb;
  parameter int N = 40;
endpackage
module ma (); import pa::*; logic [vbits(N)-1:0] a; endmodule
module mb (); import pa::vbits; import pb::*; logic [vbits(N)-1:0] b; endmodule
module top; ma ua (); mb ub (); endmodule
",
    );
    assert_eq!(width(&design, "ua.a"), 4);
    assert_eq!(width(&design, "ub.b"), 6);
}
