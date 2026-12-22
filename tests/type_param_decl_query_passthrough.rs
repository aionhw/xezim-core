//! §6.20.3, §23.10: a type parameter's actual is a type of the instantiating
//! scope. `mid #(.T(logic [$bits(a)-1:0]))` passes T on to `inner #(.T(T))`;
//! the `$bits(a)` was left in the type and evaluated again in mid's scope,
//! where `a` is not declared, so inner's T was one bit wide.

fn width(src: &str, name: &str) -> Option<u32> {
    let mut m = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["t.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    m.materialize_pending();
    m.signals.get(name).map(|s| s.width)
}

const LEVELS: &str = r#"
module inner #(parameter type T = logic) (input T i, output T o);
  T v;
  assign o = i;
endmodule
module mid #(parameter type T = logic) (input T i, output T o);
  T v;
  inner #(.T(T)) u (.i(i), .o(o));
endmodule
"#;

#[test]
fn bits_of_a_variable_reaches_the_grandchild() {
    let src = format!(
        "{LEVELS}
module top;
  logic [7:0] a, b;
  mid #(.T(logic [$bits(a)-1:0])) m (.i(a), .o(b));
endmodule
"
    );
    assert_eq!(width(&src, "m.v"), Some(8));
    assert_eq!(width(&src, "m.u.v"), Some(8));
}

#[test]
fn bits_of_a_concatenation_reaches_the_grandchild() {
    let src = format!(
        "{LEVELS}
module top;
  logic       x;
  logic [2:0] y;
  logic [63:0] z;
  logic [67:0] q;
  mid #(.T(logic [$bits({{x, y, z}})-1:0])) m (.i({{x, y, z}}), .o(q));
endmodule
"
    );
    assert_eq!(width(&src, "m.u.v"), Some(68));
}

#[test]
fn size_of_an_unpacked_array_reaches_the_grandchild() {
    let src = format!(
        "{LEVELS}
module top;
  logic [3:0] arr [0:5];
  logic [5:0] p, q;
  mid #(.T(logic [$size(arr)-1:0])) m (.i(p), .o(q));
endmodule
"
    );
    assert_eq!(width(&src, "m.u.v"), Some(6));
}

#[test]
fn a_parameter_actual_still_folds() {
    let src = format!(
        "{LEVELS}
module top #(parameter int W = 12);
  logic [W-1:0] p, q;
  mid #(.T(logic [W-1:0])) m (.i(p), .o(q));
endmodule
"
    );
    assert_eq!(width(&src, "m.u.v"), Some(12));
}

/// `$bits` of the instantiating module's own type parameter, passed through
/// a module to its child.
#[test]
fn bits_of_a_type_parameter_reaches_the_grandchild() {
    let src = format!(
        "{LEVELS}
module cdc #(parameter type chan_t = logic) (input chan_t i, output chan_t o);
  mid #(.T(logic [$bits(chan_t)-1:0])) m (.i(i), .o(o));
endmodule
module top;
  typedef struct packed {{ logic [3:0] id; logic [31:0] addr; }} aw_t;
  aw_t a, b;
  cdc #(.chan_t(aw_t)) c (.i(a), .o(b));
endmodule
"
    );
    assert_eq!(width(&src, "c.m.v"), Some(36));
    assert_eq!(width(&src, "c.m.u.v"), Some(36));
}
