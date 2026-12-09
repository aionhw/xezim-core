//! IEEE 1800-2023 §7.2, §7.3, §26.3: a package variable of an UNPACKED struct
//! type, made visible by a wildcard import, is stored member-wise like any
//! other unpacked struct; it gets no packed bit layout.
//!
//! The wildcard import registered a packed layout for it. A member write
//! through the imported name (`sv.x = 6`) then became a splice into the
//! whole-variable signal, while every read uses the member signals, so the
//! write was lost. A packed struct and an unpacked union keep their layout.

const SRC: &str = r#"package pkg;
  typedef struct { int x; int y; } st_t;
  typedef struct packed { logic [7:0] hi; logic [7:0] lo; } pst_t;
  typedef union { int i; int j; } un_t;
  st_t sv = '{5, 3};
  pst_t psv = 16'h0503;
  un_t uv;
endpackage
module top;
  import pkg::*;
  initial begin
    sv.x = 6;
    psv.hi = 8'd6;
    uv.i = 1;
  end
endmodule"#;

fn design() -> xezim_core::elaborate::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[SRC.to_string()],
        Some("top"),
        &[],
        &["wildcard.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1
}

#[test]
fn unpacked_struct_has_no_packed_layout() {
    let elab = design();
    assert!(
        !elab.packed_struct_fields.contains_key("sv"),
        "an unpacked struct must not be given a packed layout"
    );
}

#[test]
fn unpacked_struct_keeps_its_members() {
    let elab = design();
    assert!(
        elab.struct_members.contains_key("sv"),
        "the unpacked struct's members are registered"
    );
    assert!(elab.signals.contains_key("sv.x") && elab.signals.contains_key("sv.y"));
}

#[test]
fn packed_struct_and_union_keep_their_layout() {
    let elab = design();
    assert!(elab.packed_struct_fields.contains_key("psv"));
    assert!(elab.packed_struct_fields.contains_key("uv"));
}
