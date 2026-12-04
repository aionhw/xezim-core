//! §26.3 + §23.3.2: a module adopted from a `-y`/`-v` library file that
//! wildcard-imports a package whose typedef name another package also declares
//! keeps the importing package's type.
//!
//! The colliding-name qualification pass ran on the explicit sources only,
//! before library resolution. An adopted module kept the bare typedef name,
//! which the design-wide hoisted type table no longer holds (the primary pass
//! renamed both declarations to `pkg::name`), so the port silently fell back
//! to 32 bits. The identical module as an ordinary source resolved correctly.
//!
//! Fixed by replaying the primary pass's captured collision info on each
//! adopted definition before `scope_tree::adopt`. A genuinely ambiguous
//! reference (wildcard imports of BOTH packages) must still error — checked
//! here so a fix that merely silenced the diagnostic would not pass.
//!
//! One test, since the library list is process-wide.

fn elaborate(src: &str, libdir: &std::path::Path) -> Result<xezim_core::ElaboratedModule, String> {
    xezim_core::set_library_cli(xezim_core::LibraryCli {
        lib_dirs: vec![libdir.display().to_string()],
        ..Default::default()
    });
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".into()],
        &[],
    )
    .map(|(_, m)| m)
}

const PKGS: &str = "\
package p1;
  typedef struct packed { logic [72:0] x; } flit_t;
endpackage
package p2;
  typedef struct packed { logic [72:0] x; } flit_t;
endpackage
";

const TOP: &str = "\
module top;
  wire [72:0] w;
  dut u(.o(w));
endmodule
";

#[test]
fn adopted_module_keeps_importing_package_type() {
    let dir =
        std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("adopted_colliding_pkg_types");
    std::fs::create_dir_all(&dir).unwrap();
    let dut = "module dut import p1::*;\n  (output wire flit_t o);\n  assign o = '1;\nendmodule\n";
    std::fs::write(dir.join("dut.sv"), dut).unwrap();
    let src = format!("{PKGS}{TOP}");

    // Adopted from the -y directory: the port keeps p1's 73-bit struct.
    let m = elaborate(&src, &dir).expect("elaborate with library");
    assert_eq!(
        m.signals.get("u.o").expect("instance port signal").width,
        73,
        "adopted port took the bare-name fallback"
    );

    // The identical module as an ordinary source: the same width.
    xezim_core::set_library_cli(xezim_core::LibraryCli::default());
    let src2 = format!("{PKGS}{dut}{TOP}");
    let m2 =
        xezim_core::parse_and_elaborate_multi(&[src2], Some("top"), &[], &["top.sv".into()], &[])
            .map(|(_, m)| m)
            .expect("elaborate as source");
    assert_eq!(m2.signals.get("u.o").unwrap().width, 73);

    // A wildcard import of BOTH colliding packages is genuinely ambiguous
    // (§26.3) and must still be reported when the module comes from a library.
    let dir2 = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("adopted_colliding_pkg_types_ambig");
    std::fs::create_dir_all(&dir2).unwrap();
    std::fs::write(
        dir2.join("dut.sv"),
        "module dut import p1::*; import p2::*;\n  (output wire flit_t o);\n  assign o = '1;\nendmodule\n",
    )
    .unwrap();
    let err = elaborate(&src, &dir2).expect_err("ambiguous import");
    assert!(
        err.contains("more than one wildcard-imported package"),
        "{err}"
    );
    xezim_core::set_library_cli(xezim_core::LibraryCli::default());
}
