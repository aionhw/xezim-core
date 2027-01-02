//! IEEE 1800-2023 §26.3: "A wildcard import allows all identifiers
//! declared within a package to be imported provided the identifier is
//! not otherwise defined in the importing scope" — a local variable
//! wins over a wildcard-imported package variable of the same name,
//! wherever the local declaration sits relative to the import. The
//! package variable stays reachable package-qualified.
//!
//! The wildcard import registered the package variable under the bare
//! name unconditionally, overwriting a local declared BEFORE the
//! import (import-first already worked, because the local declaration
//! then displaced it).

fn design(src: &str) -> xezim_core::elaborate::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["wildcard_local.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1
}

fn value(elab: &xezim_core::elaborate::ElaboratedModule, name: &str) -> Option<u64> {
    elab.signals.get(name)?.value.to_value().to_u64()
}

#[test]
fn local_declared_before_wildcard_import_wins() {
    let elab = design(
        "package p; int c = 10; endpackage \
         module top; int c = 1; import p::*; int y; \
         initial y = c; endmodule",
    );
    assert_eq!(value(&elab, "c"), Some(1), "bare c is the local");
    assert_eq!(value(&elab, "p::c"), Some(10), "p::c is the package variable");
}

#[test]
fn local_declared_after_wildcard_import_wins() {
    let elab = design(
        "package p; int c = 10; endpackage \
         module top; import p::*; int c = 1; int y; \
         initial y = c; endmodule",
    );
    assert_eq!(value(&elab, "c"), Some(1), "bare c is the local");
}

#[test]
fn unshadowed_package_variable_imports_bare() {
    let elab = design(
        "package p; int c = 10; endpackage \
         module top; import p::*; int y; \
         initial y = c; endmodule",
    );
    assert_eq!(value(&elab, "c"), Some(10), "bare c is the package variable");
}

#[test]
fn local_subroutine_declared_before_wildcard_import_wins() {
    let elab = design(
        "package p; function int g(); return 10; endfunction \
         task t(output int o); o = 10; endtask endpackage \
         module top; function int g(); return 1; endfunction \
         task t(output int o); o = 1; endtask import p::*; \
         int o; initial begin o = g(); t(o); end endmodule",
    );
    assert!(
        !elab.pkg_subr_owner.contains_key("g"),
        "bare g is the local function, not p::g"
    );
    assert!(
        !elab.pkg_subr_owner.contains_key("t"),
        "bare t is the local task, not p::t"
    );
    assert!(elab.functions.contains_key("p::g"), "p::g stays reachable");
    assert!(elab.tasks.contains_key("p::t"), "p::t stays reachable");
}
