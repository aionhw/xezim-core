//! IEEE 1800-2017 §6.20.3: a type parameter's actual is a type of the
//! instantiating scope, and its members keep the meaning they have there.
//! `sub #(.data_t(s_t))`, with `s_t` a struct whose member is typed by the
//! parent's own type parameter `data_t`, read that member inside `sub` as
//! `sub`'s `data_t`, which is `s_t` itself, and elaboration recursed until
//! the stack overflowed.

#[test]
fn struct_actual_member_named_like_the_child_type_parameter() {
    let source = r#"
module sub #(parameter type data_t = logic) (output data_t data_o);
  initial #1 data_o = '1;
endmodule
module t #(parameter type data_t = logic [3:0]);
  typedef struct packed { data_t a; logic [3:0] m; } s_t;
  s_t e;
  sub #(.data_t(s_t)) u (.data_o(e));
  typedef struct packed { logic [1:0] p; struct packed { data_t q; } n; } nest_t;
  nest_t f;
  sub #(.data_t(nest_t)) v (.data_o(f));
endmodule
"#;
    let (_, m) = xezim_core::parse_and_elaborate_multi(
        &[source.into()],
        Some("t"),
        &[],
        &["t.sv".into()],
        &[],
    )
    .expect("elaborate the struct type actual");
    assert_eq!(m.signals.get("e").map(|s| s.width), Some(8));
    assert_eq!(m.signals.get("u.data_o").map(|s| s.width), Some(8));
    assert_eq!(m.signals.get("f").map(|s| s.width), Some(6));
    assert_eq!(m.signals.get("v.data_o").map(|s| s.width), Some(6));
}
