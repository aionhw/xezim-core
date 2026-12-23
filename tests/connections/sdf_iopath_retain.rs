//! IEEE 1497 (SDF 3.0): `(RETAIN rvalue_list)` between the port specification
//! and the delay values of an IOPATH.
//!
//! The delay-value parser met the `(RETAIN` group where it expected a number
//! and returned a fatal "unexpected char in delay value" error, so a valid
//! SDF file aborted the whole run. The group has no Verilog counterpart: it
//! is skipped, and the IOPATH delays that follow are annotated.

use xezim_core::sdf::{SdfDelay, parse_sdf};

fn iopath_typ(src: &str) -> Vec<Option<f64>> {
    let sdf = parse_sdf(src).expect("valid SDF must parse");
    let delays = &sdf.cells[0].delays;
    assert_eq!(delays.len(), 1, "one IOPATH expected");
    match &delays[0] {
        SdfDelay::IoPath { values, .. } => values.iter().map(|v| v.typ).collect(),
        other => panic!("expected an IOPATH, got {other:?}"),
    }
}

fn with_iopath(iopath: &str) -> String {
    format!(
        r#"(DELAYFILE (SDFVERSION "3.0") (DESIGN "t") (TIMESCALE 1ns)
  (CELL (CELLTYPE "BUF") (INSTANCE u1)
    (DELAY (ABSOLUTE {iopath}))))"#
    )
}

#[test]
fn retain_group_before_the_delays_is_skipped() {
    let t = iopath_typ(&with_iopath(
        "(IOPATH a y (RETAIN (2:2:2) (2:2:2)) (5:5:5) (6:6:6))",
    ));
    assert_eq!(t, [Some(5.0), Some(6.0)]);
}

#[test]
fn several_retain_groups_and_lowercase_are_skipped() {
    let t = iopath_typ(&with_iopath(
        "(IOPATH a y (retain (1)) (RETAIN (3:3:3)) (5) (6))",
    ));
    assert_eq!(t, [Some(5.0), Some(6.0)]);
}

#[test]
fn iopath_without_retain_is_unchanged() {
    let t = iopath_typ(&with_iopath("(IOPATH a y (5:5:5) (6:6:6))"));
    assert_eq!(t, [Some(5.0), Some(6.0)]);
}

#[test]
fn conditional_iopath_with_retain() {
    let t = iopath_typ(&with_iopath(
        "(COND en (IOPATH a y (RETAIN (2)) (5:5:5) (6:6:6)))",
    ));
    assert_eq!(t, [Some(5.0), Some(6.0)]);
}
