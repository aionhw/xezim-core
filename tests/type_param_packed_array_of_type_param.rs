//! §6.20.3, §7.4.1: `localparam type rt_t = id_t [DEPTH-1:0]` with `id_t` a
//! type parameter is a packed array of `DEPTH` `id_t` elements, in the
//! parameter port list and in the body alike. Its value was resolved through
//! `id_t` to the bound type and the `[DEPTH-1:0]` was lost, so with `id_t` 4
//! bits wide and DEPTH = 16 the type was 4 bits wide instead of 64. Expected
//! widths match Verilator.

const SRC: &str = r#"
typedef struct packed { logic [1:0] a; logic [2:0] b; } s_t;
typedef enum logic [2:0] { E0, E1, E2 } e_t;
module demux #(
  parameter type id_t = logic,
  localparam int DEPTH = (1 << $bits(id_t)),
  localparam type rt_t = id_t [DEPTH-1:0]
) (input id_t id, input rt_t rt, output id_t sel);
  assign sel = rt[int'(id)];
endmodule
module demux2 #(parameter type id_t = logic, parameter int DEPTH = 4)
  (input id_t [DEPTH-1:0] rt);
  localparam type rt_t = id_t [DEPTH-1:0];
  rt_t local_rt;
endmodule
module dflt #(parameter type id_t = logic [3:0], localparam type rt_t = id_t [15:0])
  (input rt_t rt);
  localparam type bt_t = id_t [7:0];
  bt_t local_bt;
endmodule
module two #(parameter type id_t = logic, parameter int A = 2, parameter int B = 2,
             localparam type rt_t = id_t [A-1:0][B-1:0]) (input rt_t rt);
  localparam type bt_t = id_t [B-1:0][A-1:0];
  bt_t local_bt;
endmodule
module elem #(parameter type id_t = logic, localparam type rt_t = id_t [2:0]) (input rt_t rt);
endmodule
module top;
  typedef logic [3:0] id_t;
  id_t [15:0] rt; id_t sel;
  demux #(.id_t(id_t)) u(.id(4'd8), .rt(rt), .sel(sel));
  demux2 #(.id_t(id_t), .DEPTH(16)) v(.rt(rt));
  dflt d(.rt(rt));
  two #(.id_t(id_t), .A(4), .B(2)) t(.rt(32'h0));
  elem #(.id_t(s_t)) es(.rt(15'h0));
  elem #(.id_t(e_t)) ee(.rt(9'h0));
endmodule
"#;

fn widths(names: &[&str]) -> Vec<Option<u32>> {
    let mut m = xezim_core::parse_and_elaborate_multi(
        &[SRC.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    m.materialize_pending();
    names
        .iter()
        .map(|n| m.signals.get(*n).map(|s| s.width))
        .collect()
}

#[test]
fn packed_array_of_a_type_parameter_keeps_its_dimensions() {
    let rows: &[(&str, u32)] = &[
        // Header localparam type, the element type overridden.
        ("u.rt", 64),
        // Body localparam type, element type and depth overridden.
        ("v.local_rt", 64),
        // The element type left at its default, header and body.
        ("d.rt", 64),
        ("d.local_bt", 32),
        // Two packed dimensions, header and body.
        ("t.rt", 32),
        ("t.local_bt", 32),
        // A packed struct and an enum element type.
        ("es.rt", 15),
        ("ee.rt", 9),
    ];
    let names: Vec<&str> = rows.iter().map(|(n, _)| *n).collect();
    for ((name, want), got) in rows.iter().zip(widths(&names)) {
        assert_eq!(got, Some(*want), "{name}");
    }
}

/// §20.7: the array queries of such a type see its dimension outermost.
#[test]
fn array_queries_see_the_outer_dimension() {
    let src = r#"
module q #(parameter type id_t = logic [3:0], parameter int D = 8,
           localparam type rt_t = id_t [D-1:0]);
  localparam type bt_t = id_t [D/2-1:0];
  localparam int L = $left(rt_t), S = $size(rt_t), N = $dimensions(rt_t);
  localparam int BL = $left(bt_t), BS = $size(bt_t);
endmodule
module top;
  typedef logic [5:0] w_t;
  typedef w_t [1:0] ww_t;
  q #(.id_t(w_t), .D(4)) b();
  q #(.id_t(ww_t)) c();
endmodule
"#;
    let m = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    let get = |k: &str| m.parameters.get(k).and_then(xezim_core::Value::to_u64);
    for (inst, want) in [("b", [3, 4, 2, 1, 2]), ("c", [7, 8, 3, 3, 4])] {
        for (name, w) in ["L", "S", "N", "BL", "BS"].iter().zip(want) {
            assert_eq!(get(&format!("{inst}.{name}")), Some(w), "{inst}.{name}");
        }
    }
}
