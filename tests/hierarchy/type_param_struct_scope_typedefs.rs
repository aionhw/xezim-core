//! §6.20.3, §23.9: a type parameter's actual is a type of the instantiating
//! scope. A struct member typed by a typedef of that scope (`data_t data;`)
//! or sized with `$bits` of one (`logic [$bits(id_t)-1:0] id;`) means that
//! scope's type, but the member was looked up again in the child, where the
//! parent's typedef names are hidden while it is inlined: it fell to a
//! default width, so the child's `T` was the wrong size.

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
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
    m
}

fn width(m: &xezim_core::ElaboratedModule, name: &str) -> u32 {
    m.signals
        .get(name)
        .unwrap_or_else(|| panic!("no signal {name}"))
        .width
}

#[test]
fn member_typed_by_a_parent_typedef() {
    let m = elaborate(
        r#"
module leaf #(parameter type T = logic) ();
  T v;
  localparam int D = $bits(v.data);
endmodule
module top;
  typedef logic [19:0] data_t;
  typedef struct packed { data_t data; logic v; } pkt_t;
  leaf #(.T(pkt_t)) u ();
endmodule
"#,
    );
    assert_eq!(width(&m, "u.v"), 21);
    // The member keeps the parent's 20-bit type (it was 32 in the child).
    assert_eq!(m.parameters.get("u.D").and_then(|v| v.to_i64()), Some(20));
}

#[test]
fn member_sized_by_bits_of_a_parent_typedef_and_nested_struct() {
    let m = elaborate(
        r#"
module leaf #(parameter type T = logic) ();
  T v;
  localparam int I = $bits(v.id), B = $bits(v.bp);
endmodule
module top;
  typedef logic [3:0] id_t;
  typedef struct packed { logic [31:0] tgt; logic [11:0] hist; } bp_t;
  typedef struct packed { logic [$bits(id_t)-1:0] id; bp_t bp; logic [2:0] fu; } ent_t;
  leaf #(.T(ent_t)) u ();
endmodule
"#,
    );
    assert_eq!(width(&m, "u.v"), 51);
    let p = |k: &str| m.parameters.get(k).and_then(|v| v.to_i64());
    assert_eq!((p("u.I"), p("u.B")), (Some(4), Some(44)));
}
