//! §10.3.3, §4.9.1: an explicit zero delay on a continuous assignment, a
//! net declaration assignment or a gate is not the absence of a delay. One
//! delay applies to every transition, so `#0` reaches the simulator as
//! `#(0, 0)`: a zero rise delay and a zero fall delay.

use xezim_core::ast::expr::ExprKind;
use xezim_core::elaborate::{
    ContinuousAssignment, ElaboratedModule, is_delay_stage_net, set_vpi_net_drivers,
    vpi_net_drivers,
};

fn elab(src: &str) -> ElaboratedModule {
    let (_, mut m) = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate");
    m.materialize_pending();
    m
}

fn assign_to<'a>(m: &'a ElaboratedModule, name: &str) -> &'a ContinuousAssignment {
    m.continuous_assigns
        .iter()
        .find(|ca| ca.lhs_ident_name().as_deref() == Some(name))
        .unwrap_or_else(|| panic!("no continuous assign drives {name}"))
}

/// (rise, fall, turn-off, primitive fall) of the assignment driving `name`.
fn delays(m: &ElaboratedModule, name: &str) -> (u64, Option<u64>, Option<u64>, Option<u64>) {
    let ca = assign_to(m, name);
    (
        ca.delay(),
        ca.delay_fall(),
        ca.delay_off(),
        ca.gate_delay_fall(),
    )
}

#[test]
fn explicit_zero_delay_keeps_a_zero_fall_delay() {
    let m = elab(
        r#"
`timescale 1ns/1ps
module sub #(parameter real T = 1.0) (input x);
  wire p;
  assign #(T) p = x;
endmodule
module top;
  reg x;
  wire a, b, d, e, f, g;
  assign #0 a = x;
  assign #(0.0) b = x;
  wire #0 c0 = x;
  buf #0 (d, x);
  assign e = x;
  assign #(0, 5) f = x;
  assign #(0, 0, 0) g = x;
  wire #0 nd;
  assign nd = x;
  sub #(.T(0.0)) u0 (.x(x));
  sub u1 (.x(x));
endmodule
"#,
    );
    assert_eq!(delays(&m, "a"), (0, Some(0), None, None));
    assert_eq!(delays(&m, "b"), (0, Some(0), None, None));
    assert_eq!(delays(&m, "c0"), (0, Some(0), None, None));
    assert_eq!(delays(&m, "d"), (0, None, None, Some(0)));
    assert_eq!(delays(&m, "u0.p"), (0, Some(0), None, None));
    // No delay, a nonzero delay, and the forms that name a fall delay keep
    // what they had.
    assert_eq!(delays(&m, "e"), (0, None, None, None));
    assert_eq!(delays(&m, "u1.p"), (1000, None, None, None));
    assert_eq!(delays(&m, "f"), (0, Some(5000), None, None));
    assert_eq!(delays(&m, "g"), (0, Some(0), Some(0), None));
    // §6.7.1: an all-zero NET delay is still none.
    assert_eq!(delays(&m, "nd"), (0, None, None, None));
}

/// §10.3.3: a continuous assignment to a user-defined nettype may carry one
/// delay value, and `#0` is one value even though it elaborates as `#(0, 0)`.
#[test]
fn explicit_zero_delay_on_a_user_nettype_is_one_delay() {
    let src = r#"
function automatic real rsum(input real d[]);
  rsum = 0.0;
  foreach (d[k]) rsum += d[k];
endfunction
nettype real rn with rsum;
module top;
  rn r;
  real x;
  assign #0 r = x;
endmodule
"#;
    elab(src);
    let two = src.replace("assign #0 r", "assign #(0, 0) r");
    let err = xezim_core::parse_and_elaborate_multi(
        &[two],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .err()
    .expect("two delays on a user nettype are rejected");
    assert!(err.contains("at most one delay value"), "{err}");
}

/// §28.4, §28.7: a tristate primitive with a zero delay on a net with other
/// drivers gets a driver net for its value and one for its control, with the
/// same delays, and the net resolves them as the primitive does, so an
/// unknown control still drives `L` or `H`.
#[test]
fn a_zero_delay_tristate_primitive_keeps_its_control() {
    let m = elab(
        r#"
module top;
  reg c, d;
  wire [3:0] u;
  bufif1 #0 (u[1], d, c);
  bufif0 #0 (u[1], d, c);
  assign #0 u[3] = d;
endmodule
"#,
    );
    for drv in ["u$drv0", "u$drv1"] {
        assert_eq!(delays(&m, &format!("{drv}c")), delays(&m, drv));
        assert_eq!(delays(&m, drv), (0, None, None, Some(0)));
    }
    // The fold resolves each control with its value.
    let net = format!("{:?}", assign_to(&m, "u").rhs_expr());
    assert!(
        net.contains("$__sres") || net.contains("$__wres_tri"),
        "{net}"
    );
    assert!(net.contains("u$drv0c") && net.contains("u$drv1c"), "{net}");
}

/// Calls of the resolution function `f` that have at least one driver.
fn driven_resolutions(m: &ElaboratedModule, f: &str) -> usize {
    m.continuous_assigns
        .iter()
        .filter(|ca| {
            let rhs = ca.rhs_expr();
            let ExprKind::Call(cd) = &rhs.kind else {
                return false;
            };
            matches!(&cd.func.kind, ExprKind::Ident(h) if h.path.last().is_some_and(|s| s.name.name == f))
                && cd
                    .args
                    .iter()
                    .any(|a| matches!(&a.kind, ExprKind::AssignmentPattern(items) if !items.is_empty()))
        })
        .count()
}

/// §6.6.7, §7.6: `assign #0` to a whole unpacked array of a user-defined
/// nettype drives each element, as the same assignment without a delay
/// does: a copy of an array, of a slice, and of a port in a module below.
#[test]
fn explicit_zero_delay_to_a_resolved_array_drives_each_element() {
    let src = r#"
function automatic real rs(input real d[]);
  rs = 0.0;
  foreach (d[k]) rs += d[k];
endfunction
nettype real rr with rs;
module sub(output rr o[0:1], input rr i[0:1]);
  assign o = i;
endmodule
module top;
  rr a[0:1], b[0:1], c[0:1], d[0:1];
  real r0, r1;
  assign a[0] = r0;
  assign a[1] = r1;
  assign b = a;
  assign c = a[0:1];
  sub u (.o(d), .i(a));
endmodule
"#;
    let undelayed = driven_resolutions(&elab(src), "rs");
    for target in ["b", "c", "o"] {
        let zero = src.replace(
            &format!("assign {target} "),
            &format!("assign #0 {target} "),
        );
        assert_eq!(
            driven_resolutions(&elab(&zero), "rs"),
            undelayed,
            "assign #0 {target}"
        );
    }
}

/// §38.34, §4.9.1: with VPI net drivers on, a net with an explicit zero
/// delay takes a stage, as an undelayed one does, so a deposit holds until
/// the driver's value changes. The stage takes the value at once and the
/// `#0` stays on the assignment from the stage to the net. Another delay
/// keeps the assignment as it is.
#[test]
fn explicit_zero_delay_net_takes_a_vpi_driver_stage() {
    struct Guard(bool);
    impl Drop for Guard {
        fn drop(&mut self) {
            set_vpi_net_drivers(self.0);
        }
    }
    let _guard = Guard(vpi_net_drivers());
    set_vpi_net_drivers(true);
    let m = elab(
        r#"
module top;
  reg a, b;
  wire w, u;
  wire [3:0] y;
  assign #0 w = a & b;
  assign #1 u = a & b;
  assign #0 y = {4{a & b}};
endmodule
"#,
    );
    let mut stages: Vec<(String, String)> = m
        .signals
        .keys()
        .filter_map(|k| Some((k.split_once("$vpidrv")?.0.to_string(), k.to_string())))
        .collect();
    stages.sort();
    let nets: Vec<&str> = stages.iter().map(|(n, _)| n.as_str()).collect();
    assert_eq!(nets, ["w", "y"]);
    for (net, stage) in &stages {
        assert_eq!(delays(&m, stage), (0, None, None, None), "{stage}");
        assert_eq!(delays(&m, net), (0, Some(0), None, None), "{net}");
    }
}

/// §28.4, §28.7: the driver nets of a zero-delay tristate primitive, its
/// control's included, are stages, not design objects: dumps, scope listings
/// and toggle coverage leave them out.
#[test]
fn zero_delay_tristate_driver_nets_are_stages() {
    let m = elab(
        r#"
module top;
  reg a, b, c, d;
  wire u;
  wire #2 n;
  bufif1 #0 (u, a, c);
  bufif1 #0 (u, b, d);
  bufif1 #0 (n, a, c);
  bufif1 #0 (n, b, d);
endmodule
"#,
    );
    let drivers: Vec<String> = m
        .signals
        .keys()
        .filter(|k| k.contains("$drv"))
        .map(|k| k.to_string())
        .collect();
    assert!(drivers.iter().any(|k| k.ends_with('c')), "{drivers:?}");
    for k in &drivers {
        assert!(is_delay_stage_net(k), "{k}");
    }
}

/// §7.4.2, §10.3.3: an element of an array of nets has no signal of its own,
/// but the stage of a delayed driver of one is a signal of the element's
/// width, so the resolver that reads the stage follows it.
#[test]
fn delayed_drivers_of_an_array_element_take_declared_stages() {
    let m = elab(
        r#"
module top;
  reg a, b, c;
  wire w[0:3];
  wire [3:0] v[0:1][2:0];
  wire g[0:1];
  assign #0 w[1] = a;
  assign w[1] = b;
  assign #3 v[1][2] = {4{a}};
  assign #0 v[1][2] = {4{b}};
  bufif1 #0 (g[0], a, c);
  bufif1 (g[0], b, c);
endmodule
"#,
    );
    let mut stages: Vec<(&str, u32)> = m
        .signals
        .iter()
        .filter(|(k, _)| k.contains("$drv"))
        .map(|(k, s)| (k.as_ref(), s.width))
        .collect();
    stages.sort();
    assert_eq!(
        stages,
        [
            ("g[0]$drv0", 1),
            ("g[0]$drv0c", 1),
            ("v[1][2]$drv0", 4),
            ("v[1][2]$drv1", 4),
            ("w[1]$drv0", 1),
        ]
    );
}
