//! IEEE 1800-2023 §3.12.1, §6.18, §7.4.2 and §35.5.6.

use xezim_core::ast::{
    decl::{DPIProto, FunctionPort},
    types::{DataType, UnpackedDimension},
};
use xezim_core::elaborate::{const_eval_i64_with_params, normalize_unpacked_dims};

#[test]
fn dpi_ports_inherit_the_array_shape_of_the_declaring_scope() {
    let source = r#"
typedef real Row[3];
typedef int B;
typedef B Scalar;
typedef Row UnitRow;
UnitRow unit_row;
import "DPI-C" function Scalar unit_fn(input Scalar s, input UnitRow r, input Row shadowed);
package p;
  typedef real Row[4];
  import "DPI-C" task pkg_fn(output Row r);
endpackage
module child #(parameter int Count=5);
  typedef real Row[Count];
  Row v;
  import "DPI-C" task child_fn(inout Row r);
endmodule
module top;
  localparam int Count=1;
  typedef int B[2];
  typedef real Row[6];
  Row v;
  p::Row pkg_row;
  child u();
  if (1) begin : g
    typedef bit [2:0] Word;
    import "DPI-C" task gen_scalar(input Word v);
  end
  import "DPI-C" task top_fn(input Row r);
  import "DPI-C" task qualified_fn(input p::Row r);
endmodule
"#;
    let (_, m) = xezim_core::parse_and_elaborate_multi(
        &[source.into()],
        Some("top"),
        &[],
        &["scope.sv".into()],
        &[],
    )
    .unwrap();
    let DPIProto::Function(f) = &m.dpi_imports["unit_fn"].proto else {
        panic!()
    };
    for dt in [&f.return_type, &f.ports[0].data_type] {
        assert!(matches!(dt, DataType::TypeReference { name, .. } if name.qualified() == "Scalar"));
    }
    assert!(f.ports[0].dimensions.is_empty());
    assert!(matches!(f.ports[2].data_type, DataType::Real { .. }));
    assert_eq!(f.ports[2].dimensions.len(), 1);
    let DPIProto::Task(t) = &m.dpi_imports["gen_scalar"].proto else {
        panic!()
    };
    assert!(
        matches!(&t.ports[0].data_type, DataType::TypeReference { name, .. } if name.qualified() == "Word")
    );
    assert!(t.ports[0].dimensions.is_empty());
    for (name, variable, index) in [
        ("unit_fn", "unit_row", 1),
        ("top_fn", "v", 0),
        ("child_fn", "u.v", 0),
        ("p::pkg_fn", "pkg_row", 0),
        ("qualified_fn", "pkg_row", 0),
    ] {
        let port = match &m.dpi_imports[name].proto {
            DPIProto::Function(f) => &f.ports[index],
            DPIProto::Task(t) => &t.ports[index],
        };
        assert!(matches!(port.data_type, DataType::Real { .. }), "{name}");
        let dims = normalize_unpacked_dims(&port.dimensions, &m.parameters, &m.typedef_types);
        let bounds: Vec<_> = dims
            .iter()
            .map(|d| {
                let eval = |e| const_eval_i64_with_params(e, Some(&m.parameters)).unwrap();
                match d {
                    xezim_core::ast::types::UnpackedDimension::Range { left, right, .. } => {
                        (eval(left), eval(right))
                    }
                    xezim_core::ast::types::UnpackedDimension::Expression { expr, .. } => {
                        (0, eval(expr) - 1)
                    }
                    _ => panic!("{name}: {d:?}"),
                }
            })
            .collect();
        let &(left, right, _) = m
            .arrays
            .get(variable)
            .unwrap_or_else(|| panic!("{variable}"));
        assert_eq!(bounds, [(left, right)], "{name}");
    }
}

#[test]
fn unit_dpi_bounds_use_the_folded_packed_struct_width() {
    let declarations = r#"
localparam int W = 8;
typedef struct packed { bit [W-1:0] a; bit [W-1:0] b; } Packed;
localparam int N = ($bits(Packed) / 8) + 1;
typedef int Row[N];
"#;
    let body = "module top; Row row = '{10, 20, 30}; endmodule";
    for (formal, array) in [("int", false), ("Row", true)] {
        let source =
            format!("{declarations} import \"DPI-C\" function int f(input {formal} x); {body}");
        let (_, m) = xezim_core::parse_and_elaborate_multi(
            &[source],
            Some("top"),
            &[],
            &["bounds.sv".into()],
            &[],
        )
        .unwrap();
        assert_eq!(m.typedefs.get("Packed"), Some(&16));
        assert_eq!(m.parameters["N"].to_u64(), Some(3));
        assert_eq!(m.arrays["row"], (0, 2, 32));
        let DPIProto::Function(f) = &m.dpi_imports["f"].proto else {
            panic!()
        };
        if array {
            let [xezim_core::ast::types::UnpackedDimension::Expression { expr, .. }] =
                f.ports[0].dimensions.as_slice()
            else {
                panic!(
                    "expected the typedef dimension: {:?}",
                    f.ports[0].dimensions
                );
            };
            assert_eq!(const_eval_i64_with_params(expr, None), Some(3));
        } else {
            assert!(f.ports[0].dimensions.is_empty());
        }
    }
}

#[test]
fn unit_dpi_struct_member_uses_its_declaring_typedef() {
    let source = r#"
localparam int W = 8;
typedef struct packed { bit [W-1:0] a, b; } Packed;
localparam int N = $bits(Packed) / 8;
typedef int E[N];
typedef struct { E a; int b; } S;
typedef S Alias;
import "DPI-C" function int read_s(input Alias s);
function int write_s(input Alias s);
  return s.a[0] + 10 * s.a[1] + 100 * s.b;
endfunction
export "DPI-C" function write_s;
module top;
  localparam int N = 4;
  typedef int E[4];
  S obj = '{'{1, 2}, 3};
endmodule
"#;
    let (_, m) = xezim_core::parse_and_elaborate_multi(
        &[source.into()],
        Some("top"),
        &[],
        &["member.sv".into()],
        &[],
    )
    .unwrap();
    let DPIProto::Function(f) = &m.dpi_imports["read_s"].proto else {
        panic!()
    };
    for port in [&f.ports[0], &m.dpi_export_ports["write_s"][0]] {
        assert!(
            matches!(&port.data_type, DataType::TypeReference { name, .. } if name.qualified() == "$unit::Alias")
        );
    }
    assert_typedef_port(&m.functions.get("write_s").unwrap().ports[0], "Alias");
    let DataType::Struct(s) = &m.typedef_types["$unit::S"] else {
        panic!()
    };
    assert!(
        matches!(&s.members[0].data_type, DataType::TypeReference { name, .. } if name.qualified() == "$unit::E")
    );
    for (name, size) in [("$unit::E", 2), ("E", 4)] {
        let [xezim_core::ast::types::UnpackedDimension::Expression { expr, .. }] =
            m.typedef_unpacked_dims[name].as_slice()
        else {
            panic!("expected the typedef dimension for {name}");
        };
        assert_eq!(const_eval_i64_with_params(expr, None), Some(size));
    }
}

fn elaborate(source: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[source.into()],
        Some("top"),
        &[],
        &["dpi.sv".into()],
        &[],
    )
    .unwrap()
    .1
}

fn assert_typedef_port(port: &FunctionPort, key: &str) {
    assert!(
        matches!(&port.data_type, DataType::TypeReference { name, .. } if name.qualified() == key)
    );
    assert!(port.dimensions.is_empty());
}

fn sizes(dims: &[UnpackedDimension]) -> Vec<i64> {
    dims.iter()
        .map(|dim| match dim {
            UnpackedDimension::Expression { expr, .. } => {
                const_eval_i64_with_params(expr, None).unwrap()
            }
            _ => panic!("expected a fixed size: {dim:?}"),
        })
        .collect()
}

#[test]
fn child_dpi_array_aliases_keep_the_struct_member_type() {
    let m = elaborate(
        r#"
module child;
  typedef int pair_t[2];
  typedef struct { pair_t a; int b; } S;
  typedef S row_t[2];
  typedef row_t alias_t;
  typedef alias_t grid_t[3];
  import "DPI-C" function int read_row(input alias_t v);
  import "DPI-C" function int read_grid(input grid_t v[4]);
  function int write_grid(input grid_t v[4]); return v[3][2][1].a[1]; endfunction
  export "DPI-C" function write_grid;
endmodule
module top; child u(); endmodule
"#,
    );
    let DataType::Struct(s) = &m.typedef_types["u.S"] else {
        panic!("expected the child struct");
    };
    assert!(
        matches!(&s.members[0].data_type, DataType::TypeReference { name, .. } if name.qualified() == "u.pair_t")
    );
    assert_eq!(sizes(&m.typedef_unpacked_dims["u.pair_t"]), [2]);
    for (name, expected) in [("read_row", &[2][..]), ("read_grid", &[4, 3, 2][..])] {
        let DPIProto::Function(f) = &m.dpi_imports[name].proto else {
            panic!("expected a function");
        };
        let port = &f.ports[0];
        assert!(
            matches!(&port.data_type, DataType::TypeReference { name, .. } if name.qualified() == "u.S")
        );
        assert_eq!(sizes(&port.dimensions), expected);
    }
    let port = &m.dpi_export_ports["u.write_grid"][0];
    assert!(
        matches!(&port.data_type, DataType::TypeReference { name, .. } if name.qualified() == "u.S")
    );
    assert_eq!(sizes(&port.dimensions), [4, 3, 2]);
}

#[test]
fn unit_dpi_bounds_use_the_width_of_unit_storage() {
    let m = elaborate(
        r#"
logic [63:0] unit_bus;
localparam int N = $bits(unit_bus) / 8;
typedef int arr_t[N];
typedef struct { arr_t a; int b; } S;
import "DPI-C" function int read_arr(input arr_t v);
import "DPI-C" function int read_s(input S v);
module top; S v; endmodule
"#,
    );
    let DPIProto::Function(arr) = &m.dpi_imports["read_arr"].proto else {
        panic!("expected a function");
    };
    let DPIProto::Function(s) = &m.dpi_imports["read_s"].proto else {
        panic!("expected a function");
    };
    assert_eq!(sizes(&arr.ports[0].dimensions), [8]);
    assert_typedef_port(&s.ports[0], "$unit::S");
    assert_eq!(sizes(&m.typedef_unpacked_dims["$unit::arr_t"]), [8]);
}

#[test]
fn same_name_dpi_exports_lower_ports_in_their_own_scopes() {
    let m = elaborate(
        r#"
typedef int U[5];
function int f(input U v); return v[4]; endfunction
export "DPI-C" unit_f = function f;
module child;
  typedef int U[3];
  function int f(input U v); return v[2]; endfunction
  export "DPI-C" child_f = function f;
endmodule
module unshadowed; endmodule
module top;
  typedef int U[2];
  function int f(input U v); return v[1]; endfunction
  export "DPI-C" top_f = function f;
  child u();
  unshadowed b();
endmodule
"#,
    );
    for (key, c_name, size) in [
        ("f", "top_f", 2),
        ("u.f", "child_f", 3),
        ("b.f", "unit_f", 5),
    ] {
        let index = m.dpi_exports.iter().position(|name| name == key).unwrap();
        assert_eq!(m.dpi_export_c_names[index], c_name);
        let port = &m.dpi_export_ports[key][0];
        assert!(matches!(port.data_type, DataType::IntegerAtom { .. }));
        assert_eq!(sizes(&port.dimensions), [size]);
    }
    assert_typedef_port(&m.functions.get("f").unwrap().ports[0], "U");
    assert_typedef_port(&m.functions.get("u.f").unwrap().ports[0], "u.U");
}

#[test]
fn unexported_local_subroutine_is_not_exported_by_unit_dpi_export() {
    let m = elaborate(
        r#"
typedef int U[5];
function int f(input U v); return v[0] + v[4]; endfunction
export "DPI-C" unit_f = function f;
module local_only;
  typedef int pair_t[2];
  function automatic pair_t f(input int x);
    return '{x, x + 1};
  endfunction
  pair_t out;
  initial out = f(5);
endmodule
module unshadowed; endmodule
module top;
  local_only h();
  unshadowed b();
endmodule
"#,
    );
    assert!(
        !m.dpi_exports.iter().any(|name| name == "h.f"),
        "unexported local function must not inherit $unit DPI export"
    );
    let index = m
        .dpi_exports
        .iter()
        .position(|name| name == "b.f")
        .expect("unshadowed instance should keep $unit DPI export");
    assert_eq!(m.dpi_export_c_names[index], "unit_f");
    assert_eq!(sizes(&m.dpi_export_ports["b.f"][0].dimensions), [5]);
}

#[test]
fn lone_shadowed_top_keeps_unit_dpi_export_under_unit_scope() {
    let m = elaborate(
        r#"
typedef int U[5];
function int f(input U v); return v[0] + v[4]; endfunction
export "DPI-C" unit_f = function f;
module top;
  typedef int pair_t[2];
  function automatic pair_t f(input int x);
    return '{x, x + 1};
  endfunction
  pair_t out;
  initial out = f(5);
endmodule
"#,
    );
    assert!(!m.dpi_exports.iter().any(|name| name == "f"));
    let index = m
        .dpi_exports
        .iter()
        .position(|name| name == "$unit::f")
        .expect("shadowed $unit DPI export should remain registered under $unit::");
    assert_eq!(m.dpi_export_c_names[index], "unit_f");
    assert!(m.functions.get("$unit::f").is_some());
    assert_eq!(sizes(&m.dpi_export_ports["$unit::f"][0].dimensions), [5]);
}

#[test]
fn lone_shadowed_top_registers_unit_typedef_aliases_for_struct_and_enum_exports() {
    let m = elaborate(
        r#"
typedef int pair_t[2];
typedef struct { int a; int b; } S;
typedef S srow_t[2];
typedef enum int { E0 = 10, E1 = 20 } E;
typedef E erow_t[2];
typedef struct { pair_t p; int q; } G;
function automatic int fs(input srow_t v); return v[0].a + v[1].b; endfunction
function automatic int fe(input erow_t v); return int'(v[0]) + int'(v[1]); endfunction
function automatic int fg(input G g); return g.p[0] + g.p[1] + g.q; endfunction
export "DPI-C" unit_fs = function fs;
export "DPI-C" unit_fe = function fe;
export "DPI-C" unit_fg = function fg;
module top;
  typedef int pair_t[4];
  function automatic int fs(input int x); return x + 1; endfunction
  function automatic int fe(input int x); return x + 2; endfunction
  function automatic int fg(input int x); return x + 3; endfunction
  int r;
  initial r = fs(1) + fe(1) + fg(1);
endmodule
"#,
    );
    for (key, c_name, td_key) in [
        ("$unit::fs", "unit_fs", "$unit::S"),
        ("$unit::fe", "unit_fe", "$unit::E"),
        ("$unit::fg", "unit_fg", "$unit::G"),
    ] {
        let index = m
            .dpi_exports
            .iter()
            .position(|name| name == key)
            .expect("shadowed $unit DPI export should remain registered");
        assert_eq!(m.dpi_export_c_names[index], c_name);
        assert!(m.typedef_types.contains_key(td_key));
    }
    assert_eq!(sizes(&m.typedef_unpacked_dims["$unit::pair_t"]), [2]);
}

#[test]
fn multitop_shadowed_unit_export_keeps_unit_parameter_values() {
    let m = xezim_core::parse_and_elaborate_multi(
        &[r#"
localparam int UK = 30;
typedef int U[3];
function automatic int f(input U v); return v[0] + v[2] + UK; endfunction
export "DPI-C" unit_f = function f;
module top_a;
  localparam int UK = 700;
  function automatic int f(input int x); return x + UK; endfunction
  int a;
  initial a = f(1);
endmodule
module top_b;
  function automatic int f(input int x); return x + 2; endfunction
  int b;
  initial b = f(1);
endmodule
"#
        .into()],
        None,
        &[],
        &["dpi.sv".into()],
        &[],
    )
    .unwrap()
    .1;
    assert!(m.dpi_exports.iter().any(|name| name == "$unit::f"));
    assert_eq!(
        m.parameters.get("$unit::UK").and_then(|v| v.to_u64()),
        Some(30)
    );
}

#[test]
fn shadowed_unit_export_params_evaluate_in_unit_scope() {
    let mt = xezim_core::parse_and_elaborate_multi(
        &[r#"
localparam type T = shortint;
localparam int W = $bits(T);
typedef int U[3];
function automatic int f(input U v); return v[0] + v[2] + W; endfunction
export "DPI-C" unit_f = function f;
module top_a;
  function automatic int f(input int x); return x + 1; endfunction
  int a;
  initial a = f(1);
endmodule
module top_b;
  function automatic int f(input int x); return x + 2; endfunction
  int b;
  initial b = f(1);
endmodule
"#
        .into()],
        None,
        &[],
        &["dpi.sv".into()],
        &[],
    )
    .unwrap()
    .1;
    assert_eq!(
        mt.parameters.get("$unit::W").and_then(|v| v.to_u64()),
        Some(16)
    );

    let st = elaborate(
        r#"
localparam type T = shortint;
localparam int W = $bits(T);
localparam int A2D[2][3] = '{'{1, 2, 3}, '{4, 5, 6}};
localparam int A3D[2][2][2] = '{'{'{1, 2}, '{3, 4}}, '{'{5, 6}, '{7, 8}}};
localparam int R1D[3:1] = '{10, 20, 30};
function automatic int cf(input int x); return x + 11; endfunction
localparam int KC = cf(4);
typedef int U[2];
function automatic int f(input U v);
  return v[0] + v[1] + W + KC + A2D[1][2] + A3D[1][1][0] + R1D[3];
endfunction
export "DPI-C" unit_f = function f;
module top;
  typedef byte T;
  function automatic int cf(input int x); return x + 1000; endfunction
  function automatic int f(input int x); return x + $bits(T) + cf(1); endfunction
  int r;
  initial r = f(1);
endmodule
"#,
    );
    assert_eq!(
        st.parameters.get("$unit::W").and_then(|v| v.to_u64()),
        Some(16)
    );
    assert_eq!(
        st.parameters.get("$unit::KC").and_then(|v| v.to_u64()),
        Some(15)
    );
    assert!(st.arrays_2d.contains_key("$unit::A2D"));
    assert!(st.arrays_nd.contains_key("$unit::A3D"));
    assert!(st.descending_arrays.contains("$unit::R1D"));
    assert_eq!(
        st.unpacked_decl_dims
            .get("$unit::R1D")
            .map(|s| s.as_slice()),
        Some([(3, 1)].as_slice())
    );
    assert_eq!(
        st.parameters
            .get("$unit::A2D[1][2]")
            .and_then(|v| v.to_u64()),
        Some(6)
    );
    assert_eq!(
        st.parameters
            .get("$unit::A3D[1][1][0]")
            .and_then(|v| v.to_u64()),
        Some(7)
    );
    assert!(st.signals.contains_key("$unit::A2D[1][2]"));
    assert!(st.signals.contains_key("$unit::A3D[1][1][0]"));
}
