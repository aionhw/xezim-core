//! §6.20.2, §7.4, §10.9.1: unpacked-array parameters with more than 4096
//! elements must keep their values in every dimension and initialization form.

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .unwrap_or_else(|e| panic!("{e}\n{src}"))
    .1
}

fn diagnostics(src: &str) -> Vec<String> {
    xezim_core::elab_diag_capture_begin();
    xezim_core::elab_diag_reset_counts();
    let _ = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    );
    xezim_core::elab_diag_capture_take()
}

#[test]
fn large_unpacked_array_parameters_keep_all_elements() {
    let src = r#"
package p;
  localparam logic [7:0] ROM [0:4999] = '{0: 8'h11, 4999: 8'h22, default: 8'h33};
endpackage
module sub #(parameter int T [5000] = '{default: 1}) ();
  localparam int T0 = T[0];
  localparam int T4999 = T[4999];
endmodule
module top;
  typedef int big_t [5000];
  function automatic big_t fill();
    for (int i = 0; i < 5000; i++) fill[i] = i + 1;
    return fill;
  endfunction
  localparam int A [4096] = '{default: 7};
  localparam int B [4097] = '{default: 7};
  localparam big_t F = fill();
  localparam int E = B[3];
  localparam [7:0] P0 = p::ROM[0];
  localparam [7:0] P1 = p::ROM[1];
  localparam [7:0] P4999 = p::ROM[4999];
  sub #(.T('{default: 4})) u ();
endmodule
"#;
    let m = elaborate(src);
    let get = |k: &str| m.parameters.get(k).and_then(|v| v.to_u64());
    assert_eq!(get("A[0]"), Some(7));
    assert_eq!(get("A[4095]"), Some(7));
    assert_eq!(get("B[0]"), Some(7));
    assert_eq!(get("B[4096]"), Some(7));
    assert_eq!(get("E"), Some(7));
    assert_eq!(get("F[0]"), Some(1));
    assert_eq!(get("F[4999]"), Some(5000));
    assert_eq!(get("P0"), Some(0x11));
    assert_eq!(get("P1"), Some(0x33));
    assert_eq!(get("P4999"), Some(0x22));
    assert_eq!(get("u.T0"), Some(4));
    assert_eq!(get("u.T4999"), Some(4));
    assert_eq!(m.arrays["B"], (0, 4096, 32));
    assert_eq!(m.arrays["p::ROM"], (0, 4999, 8));
}

#[test]
fn large_unpacked_array_parameters_work_in_every_dimension() {
    let src = r#"
module top;
  localparam int M1 [70][70] = '{default: 7};
  localparam int M2 [4097][2] = '{default: 7};
  localparam int M3 [2][4097] = '{default: 7};
  localparam int M2_00 = M2[0][0];
  localparam int M2_41 = M2[4096][1];
  localparam int M3_00 = M3[0][0];
  localparam int M3_14 = M3[1][4096];
endmodule
"#;
    let m = elaborate(src);
    let get = |k: &str| m.parameters.get(k).and_then(|v| v.to_u64());
    assert_eq!(get("M1[0][0]"), Some(7));
    assert_eq!(get("M1[69][69]"), Some(7));
    assert_eq!(get("M2_00"), Some(7));
    assert_eq!(get("M2_41"), Some(7));
    assert_eq!(get("M3_00"), Some(7));
    assert_eq!(get("M3_14"), Some(7));
}

#[test]
fn oversized_dimension_reports_full_shape_and_limit() {
    let diags = diagnostics(
        r#"
module top;
  localparam int M [2][65537] = '{default: 7};
endmodule
"#,
    );
    let msg = diags
        .iter()
        .find(|d| d.contains("unpacked parameter array 'M'"))
        .unwrap_or_else(|| panic!("missing oversized-dimension diagnostic: {diags:?}"));
    for expected in [
        "[xezim][warning]",
        "[0:1][0:65536]",
        "65537 elements in dimension 1",
        "per-dimension materialization limit of 65536",
        "§6.20.2",
        "§7.4",
        "§10.9.1",
        "its elements are not loaded",
    ] {
        assert!(msg.contains(expected), "missing '{expected}' in:\n{msg}");
    }
}

#[test]
fn excessive_total_elements_reports_product_limit() {
    let diags = diagnostics(
        r#"
module top;
  localparam int M [1024][1024][2] = '{default: 7};
endmodule
"#,
    );
    let msg = diags
        .iter()
        .find(|d| d.contains("unpacked parameter array 'M'"))
        .unwrap_or_else(|| panic!("missing total-element diagnostic: {diags:?}"));
    for expected in [
        "[xezim][warning]",
        "[0:1023][0:1023][0:1]",
        "2097152 elements in total",
        "materialization limit of 1048576",
        "§6.20.2",
        "its elements are not loaded",
    ] {
        assert!(msg.contains(expected), "missing '{expected}' in:\n{msg}");
    }
}

#[test]
fn per_dimension_limit_accepts_exact_boundary() {
    let diags = diagnostics(
        r#"
module top;
  localparam int M [65536] = '{default: 7};
  localparam int M0 = M[0];
  localparam int Mlast = M[65535];
endmodule
"#,
    );
    assert!(
        !diags.iter().any(|d| d.contains("unpacked parameter array")),
        "unexpected diagnostic: {diags:?}"
    );
    let m = elaborate("module top; localparam int M [65536] = '{default: 7}; endmodule");
    assert_eq!(
        m.parameters.get("M[65535]").and_then(|v| v.to_u64()),
        Some(7)
    );
}
