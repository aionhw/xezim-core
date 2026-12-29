//! IEEE 1800-2017 §28.3.5/§28.3.6: an array of gate instances expands to
//! one instance per element. A terminal expression whose bit length equals
//! the one-bit single-instance terminal is connected to every instance (a
//! scalar input is broadcast, not zero-extended); an expression with one
//! bit per instance gives each instance its part-select. §28.3.4: an array
//! of instances shall be named. §28.3.5: one identifier carries one range.

use xezim_core::ElaboratedModule;

fn elaborate(source: &str) -> ElaboratedModule {
    let (_, mut model) = xezim_core::parse_and_elaborate_multi(
        &[source.to_string()],
        Some("top"),
        &[],
        &["gate-array.sv".to_string()],
        &[],
    )
    .expect("elaborate");
    model.materialize_pending();
    model
}

#[test]
fn gate_array_expands_to_one_driver_per_element() {
    // Scalar inputs broadcast to all four nand instances; the vector
    // output is sliced per element, so elaboration yields four drivers
    // (the discarded-range lowering yielded one whole-vector driver,
    // which zero-extended the scalars and drove o=1110 for i=j=1).
    let model = elaborate(
        "module top; wire [1:4] o; logic i = 1, j = 1; \
         nand #2 na[1:4] (o, i, j); endmodule",
    );
    assert_eq!(model.continuous_assigns.len(), 4, "{:?}", model.continuous_assigns);
}

#[test]
fn gate_array_in_child_module_expands() {
    let model = elaborate(
        "module child(output wire [3:0] o, input logic i, j); \
         nand g[3:0] (o, i, j); endmodule \
         module top; wire [3:0] o; child c(o, 1'b1, 1'b1); endmodule",
    );
    // Four per-element gate drivers plus the three port connections.
    assert_eq!(model.continuous_assigns.len(), 7, "{:?}", model.continuous_assigns);
}

#[test]
fn unnamed_gate_array_is_rejected() {
    let r = xezim_core::parse(
        "module top; wire [3:0] o; logic i, j; nand #2 [0:3] (o, i, j); endmodule",
    );
    assert!(
        r.errors.iter().any(|e| e.message.contains("28.3.4")),
        "{:?}",
        r.errors
    );
}

/// §7.4.1: the slices of an array use the range of the vector's
/// typedef.
#[test]
fn gate_array_reads_the_range_of_a_typedef() {
    use xezim_core::ast::expr::ExprKind;
    let model = elaborate(
        "module top; typedef logic [7:4] t; t in; wire t o; buf b[3:0] (o, in); endmodule",
    );
    let mut bits: Vec<i64> = model
        .continuous_assigns
        .iter()
        .filter_map(|ca| match &ca.as_full()?.lhs.kind {
            ExprKind::Index { index, .. } => xezim_core::elaborate::const_eval_i64_with_params(index, None),
            _ => None,
        })
        .collect();
    bits.sort_unstable();
    assert_eq!(bits, [4, 5, 6, 7], "{:?}", model.continuous_assigns);
}

#[test]
fn reused_gate_array_name_is_rejected() {
    let r = xezim_core::parse(
        "module top; wire o; logic i, j; \
         nand #2 tt[0:3] (o, i, j), tt[4:7] (o, i, j); endmodule",
    );
    assert!(
        r.errors.iter().any(|e| e.message.contains("28.3.5")),
        "{:?}",
        r.errors
    );
}

/// §28.8: an array of `tran` switches joins its two vectors, at the
/// top and in a child.
#[test]
fn tran_array_joins_its_vectors() {
    let body = "wire [3:0] a, b; reg [3:0] d; assign a = d; tran t[3:0] (a, b); endmodule";
    for (source, net) in [
        (format!("module top; {body}"), "b"),
        (format!("module child; {body} module top; child c(); endmodule"), "c.b"),
    ] {
        let model = elaborate(&source);
        assert!(
            model.continuous_assigns.iter().any(|ca| ca.lhs_ident_name().as_deref() == Some(net)),
            "{net}: {:?}",
            model.continuous_assigns
        );
    }
}

/// §28.3.5, §28.8: each switch of an array between concatenations of
/// nets joins its own two nets, at the top and in a child.
#[test]
fn tran_array_joins_the_nets_of_a_concatenation() {
    let body = "wire a0, a1, b0, b1; reg d; assign a0 = d; assign a1 = ~d; \
                tran t[1:0] ({a1, a0}, {b1, b0}); endmodule";
    for (source, scope) in [
        (format!("module top; {body}"), ""),
        (format!("module child; {body} module top; child c(); endmodule"), "c."),
    ] {
        let model = elaborate(&source);
        for (from, to) in [("a0", "b0"), ("a1", "b1")] {
            assert!(
                model.continuous_assigns.iter().any(|ca| {
                    ca.lhs_ident_name().is_some_and(|n| n == format!("{scope}{to}"))
                        && ca.rhs_ident_name().is_some_and(|n| n == format!("{scope}{from}"))
                }),
                "{scope}{to}: {:?}",
                model.continuous_assigns
            );
        }
    }
}
