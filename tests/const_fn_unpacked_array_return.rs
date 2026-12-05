//! §13.4.3 + §6.20.2: constant functions returning unpacked-array typedefs and
//! parameters/localparams whose unpacked dimensions come from a typedef alias.
//!
//! Covers:
//! 1. Constant function returning an unpacked-array typedef via assignment
//!    pattern (`return '{...}`), local array variable (`return a`), and
//!    indexed function-name assignment (`fname[i] = ...`).
//! 2. Module/instance `localparam`/`parameter` whose unpacked dimensions live
//!    on a `typedef` (fixed or parameter-derived bounds), initialized by an
//!    assignment pattern or a constant function call.
//! 3. Passing such a typedef-array `localparam` into a child instance's
//!    unpacked-array parameter and branching on `LW[i] < DW` in a generate
//!    loop (both as explicit sources and when adopted from a `-y` library).

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(&[src.to_string()], Some("top"), &[], &["top.sv".into()], &[])
        .unwrap_or_else(|e| panic!("{e}\n{src}"))
        .1
}

#[test]
fn const_fn_unpacked_array_return_forms() {
    let src = "\
module top;
  typedef int links_t [1:0];
  function automatic links_t f_pat();
    return '{64, 32};
  endfunction
  function automatic links_t f_var();
    links_t a;
    a[0] = 32;
    a[1] = 64;
    return a;
  endfunction
  function automatic links_t f_name();
    f_name[0] = 32;
    f_name[1] = 64;
  endfunction
  localparam links_t L_DIRECT = '{64, 32};
  localparam links_t L_PAT = f_pat();
  localparam links_t L_VAR = f_var();
  localparam links_t L_NAME = f_name();
endmodule
";
    let m = elaborate(src);
    for prefix in ["L_DIRECT", "L_PAT", "L_VAR", "L_NAME"] {
        assert_eq!(
            m.parameters.get(&format!("{prefix}[0]")).and_then(|v| v.to_u64()),
            Some(32),
            "{prefix}[0]"
        );
        assert_eq!(
            m.parameters.get(&format!("{prefix}[1]")).and_then(|v| v.to_u64()),
            Some(64),
            "{prefix}[1]"
        );
    }
}

#[test]
fn param_derived_typedef_array_const_fn_controls_generate_branch() {
    let child = "\
module arrgen #(parameter int NSRC = 1, parameter int DW = 32,
                parameter int LW [NSRC-1:0] = '{default: 0});
  for (genvar i = 0; i < NSRC; i++) begin : g
    if (LW[i] < DW) begin : g_up
      wire [63:0] w_up;
    end else begin : g_no
      wire [31:0] w_no;
    end
  end
endmodule
";
    let mid = "\
module arrfn #(parameter int NSRC = 1, parameter int DW = 32);
  localparam int MIN1 = NSRC < 1 ? 1 : NSRC;
  typedef int links_t [MIN1-1:0];
  function automatic links_t f_links();
    for (integer i = 0; i < MIN1; i++) begin
      if (DW > 32) f_links[i] = 64;
      else f_links[i] = 32;
    end
  endfunction
  localparam links_t LW = f_links();
  arrgen #(.NSRC(NSRC), .DW(DW), .LW(LW)) u();
endmodule
";
    let top = "\
module top;
  arrfn #(.NSRC(1), .DW(32)) u_inst();
endmodule
";
    let full = format!("{child}{mid}{top}");
    let m = elaborate(&full);
    assert_eq!(
        m.parameters.get("u_inst.LW[0]").and_then(|v| v.to_u64()),
        Some(32),
        "u_inst.LW[0] in instance context"
    );
    assert_eq!(
        m.parameters.get("u_inst.u.LW[0]").and_then(|v| v.to_u64()),
        Some(32),
        "u_inst.u.LW[0] forwarded to child"
    );
    assert!(
        m.signals.contains_key("u_inst.u.g[0].g_no.w_no"),
        "expected g_no branch when LW[0] == DW == 32"
    );
    assert!(
        !m.signals.contains_key("u_inst.u.g[0].g_up.w_up"),
        "unexpected g_up branch when LW[0] == DW == 32"
    );

    // Same hierarchy when `arrfn` and `arrgen` are adopted from a `-y` library.
    let dir = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("const_fn_unpacked_array_return_lib");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("arrgen.sv"), child).unwrap();
    std::fs::write(dir.join("arrfn.sv"), mid).unwrap();
    xezim_core::set_library_cli(xezim_core::LibraryCli {
        lib_dirs: vec![dir.display().to_string()],
        ..Default::default()
    });
    let m_lib = elaborate(top);
    xezim_core::set_library_cli(xezim_core::LibraryCli::default());
    assert_eq!(
        m_lib.parameters.get("u_inst.LW[0]").and_then(|v| v.to_u64()),
        Some(32)
    );
    assert!(m_lib.signals.contains_key("u_inst.u.g[0].g_no.w_no"));
    assert!(!m_lib.signals.contains_key("u_inst.u.g[0].g_up.w_up"));
}

#[test]
fn const_fn_2d_packed_array_typedef_indexed_return() {
    let src = "\
module xpt #(parameter int N0 = 0, parameter int N1 = 1, parameter int N2 = 1,
             parameter int N5 = 1, parameter int N6 = 1);
  localparam int TOTAL = N0 + N1 + N2 + N5 + N6;
  localparam int DEST_W = 7;
  typedef int subids1_t [0:0];
  function automatic subids1_t f_sub0(); f_sub0[0] = 0; endfunction
  function automatic subids1_t f_sub1(); f_sub1[0] = 1; endfunction
  localparam subids1_t SUB1 = f_sub0();
  localparam subids1_t SUB2 = f_sub1();
  localparam subids1_t SUB5 = f_sub0();
  localparam subids1_t SUB6 = f_sub1();

  typedef bit [TOTAL-1:0][DEST_W-1:0] slc_dests_t;
  function automatic slc_dests_t f_slc_dest();
    for (integer i = 0; i < N1; i++)
      f_slc_dest[i] = {3'b001, 4'(SUB1[i])};
    for (integer i = 0; i < N2; i++)
      f_slc_dest[i + N1] = {3'b010, 4'(SUB2[i])};
    for (integer i = 0; i < N5; i++)
      f_slc_dest[i + N1 + N2] = {3'b101, 4'(SUB5[i])};
    for (integer i = 0; i < N6; i++)
      f_slc_dest[i + N1 + N2 + N5] = {3'b110, 4'(SUB6[i])};
  endfunction
  localparam [TOTAL-1:0][DEST_W-1:0] SLICE_DESTS = f_slc_dest();
endmodule

module top;
  xpt #(.N0(0), .N1(1), .N2(1), .N5(1), .N6(1)) u_xpt();
endmodule
";
    let m = elaborate(src);
    // Elements: [0]=7'h10, [1]=7'h21, [2]=7'h50, [3]=7'h61
    // Packed 28-bit vector: (0x61 << 21) | (0x50 << 14) | (0x21 << 7) | 0x10 = 0x0c341090
    let got = m
        .parameters
        .get("u_xpt.SLICE_DESTS")
        .and_then(|v| v.to_u64());
    let want = (0x61u64 << 21) | (0x50u64 << 14) | (0x21u64 << 7) | 0x10u64;
    assert_eq!(got, Some(want), "SLICE_DESTS={got:#x?} want={want:#x}");
}
