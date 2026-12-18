//! IEEE 1800-2023 §38.34: a deposit on a net holds until a driver's value
//! changes, so each net a continuous assignment drives whole keeps its
//! driver's value in a stage of its own.

use xezim_core::elaborate::{set_vpi_net_drivers, vpi_net_drivers};

/// Nets with a stage (`<net>$vpidrv<k>`), sorted.
fn staged_nets(src: &str) -> Vec<String> {
    struct Guard(bool);
    impl Drop for Guard {
        fn drop(&mut self) {
            set_vpi_net_drivers(self.0);
        }
    }
    let _guard = Guard(vpi_net_drivers());
    set_vpi_net_drivers(true);
    let model = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["stages.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    let mut nets: Vec<_> = model
        .signals
        .keys()
        .filter_map(|k| Some(k.split_once("$vpidrv")?.0.to_string()))
        .collect();
    nets.sort();
    nets
}

/// §10.3.2: the nets of a concatenated target, nested or beside a select.
#[test]
fn each_net_of_a_concatenated_target_has_a_stage() {
    let src = "module top(input logic q, input logic [1:0] i);
                 wire a, b, c, d, e, f; wire [1:0] v;
                 assign {b, a} = i;
                 assign {d, {c}} = {q, 1'bz};
                 assign {v[1], e} = {q, 1'bz};
                 assign f = q;
               endmodule";
    assert_eq!(staged_nets(src), ["a", "b", "c", "d", "e"]);
}

/// §23.3.3.2: an output port connected to a concatenation.
#[test]
fn a_concatenated_output_connection_has_stages() {
    let src = "module ch(input logic q, output logic [1:0] y); always_comb y = {q, 1'bz}; endmodule
               module top(input logic q); wire a, b; ch u(.q(q), .y({b, a})); endmodule";
    assert_eq!(staged_nets(src), ["a", "b"]);
}

/// §23.3.3.5: an element of an instance array connects to a whole net of the
/// concatenation, not to bit 0 of it.
#[test]
fn an_instance_array_element_drives_the_whole_net_it_connects_to() {
    let src = "module pad(inout wire io, input wire i, t); assign io = t ? 1'bz : i; endmodule
               module top(input logic [1:0] i, t);
                 wire a, b; pad u[1:0](.io({b, a}), .i(i), .t(t));
               endmodule";
    assert_eq!(staged_nets(src), ["a", "b"]);

    // Two bits an element: whole nets, and a select where an element takes
    // part of one (`w[1:0]`, `w[2]`), which has no stage.
    let src = "module pads(inout wire [1:0] io, input wire [1:0] i, input wire t);
                 assign io = t ? 2'bz : i;
               endmodule
               module top(input logic [7:0] i, input logic t);
                 wire a, b, c; wire [1:0] v; wire [2:0] w;
                 pads u[3:0](.io({c, v, b, a, w}), .i(i), .t(t));
               endmodule";
    assert_eq!(staged_nets(src), ["a", "b", "c"]);
}
