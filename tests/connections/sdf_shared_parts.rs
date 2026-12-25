//! IEEE 1497 (SDF 3.0): the cells of a netlist repeat their ports, delay
//! lists and limits. The parsed file keeps one copy of each, and each cell
//! still reads as it was written.
use std::sync::Arc;
use xezim_core::sdf::{DelaySelect, ResolvedSdf, SdfDelay, SdfFile, parse_sdf};

fn file(cells: &[(&str, &str)]) -> SdfFile {
    let mut s =
        String::from("(DELAYFILE (SDFVERSION \"3.0\") (DESIGN \"t\") (TIMESCALE 100ps)\n");
    for (inst, delay) in cells {
        s += &format!(
            "(CELL (CELLTYPE \"BUF\") (INSTANCE {inst})\n (DELAY (ABSOLUTE (IOPATH a y {delay}))))\n"
        );
    }
    parse_sdf(&(s + ")")).expect("valid SDF must parse")
}

#[test]
fn equal_delay_lists_are_one_and_others_are_not() {
    let sdf = file(&[("u1", "(1:2:3) (4)"), ("u2", "(1:2:3) (4)"), ("u3", "(1:2:3) (5)")]);
    let values: Vec<_> = (sdf.cells.iter())
        .map(|c| match &c.delays[0] {
            SdfDelay::IoPath { values, .. } => Arc::clone(values),
            other => panic!("expected an IOPATH, got {other:?}"),
        })
        .collect();
    assert!(Arc::ptr_eq(&values[0], &values[1]));
    assert_eq!(values[1][1].typ, Some(4.0));
    assert_eq!(values[2][1].typ, Some(5.0));
}

#[test]
fn a_value_is_selected_and_scaled_when_it_is_read() {
    let sdf = file(&[("u1", "(1:2:3) (:4:)")]);
    let SdfDelay::IoPath { values, .. } = &sdf.cells[0].delays[0] else {
        panic!("expected an IOPATH");
    };
    let values = Arc::clone(values);
    // 100 ps units, 1 ps ticks.
    let max = ResolvedSdf::new(sdf.clone(), 1e-12, DelaySelect::Max);
    assert_eq!(max.ticks(&values[0]), Some(300));
    assert_eq!(max.ticks(&values[1]), None);
    let typ = ResolvedSdf::new(sdf, 1e-12, DelaySelect::Typ);
    assert_eq!(typ.ticks(&values[1]), Some(400));
}

/// §32.4.2: an `SCOND` or `CCOND` after the limits conditions the ports, so
/// checks that differ only there do not share them.
#[test]
fn a_condition_after_the_limits_belongs_to_the_ports() {
    let entry = |rest: &str| format!("(SETUPHOLD d (posedge ck) (5) (1){rest})");
    let checks = [entry(""), entry(" (SCOND en)"), entry(" (CCOND en)"), entry(""), entry(" (SCOND en)")];
    let sdf = parse_sdf(&format!(
        "(DELAYFILE (TIMESCALE 1ns) (CELL (CELLTYPE \"FF\") (INSTANCE u1) (TIMINGCHECK {})))",
        checks.concat()
    ))
    .expect("valid SDF must parse");
    let ports: Vec<_> = (sdf.cells[0].delays.iter())
        .map(|d| match d {
            SdfDelay::TimingCheck { ports, .. } => Arc::clone(ports),
            other => panic!("expected a timing check, got {other:?}"),
        })
        .collect();
    let conds: Vec<_> = (ports.iter())
        .map(|p| (p[0].cond.as_deref(), p[1].cond.as_deref()))
        .collect();
    let (none, data, reference) = ((None, None), (Some("en"), None), (None, Some("en")));
    assert_eq!(conds, [none, data, reference, none, data]);
    assert!(Arc::ptr_eq(&ports[0], &ports[3]));
    assert!(Arc::ptr_eq(&ports[1], &ports[4]));
}

/// §30.7.3: the pulse limits read from the parsed cells are scaled, and
/// percentages are not.
#[test]
fn pulse_limits_are_read_from_the_cells() {
    let sdf = parse_sdf(
        "(DELAYFILE (TIMESCALE 1ns) (CELL (CELLTYPE \"BUF\") (INSTANCE u1) (DELAY (ABSOLUTE
          (PATHPULSE a y (1:2:3) (4)) (PATHPULSE (3)) (PATHPULSEPERCENT a y (20) (40))))))",
    )
    .expect("valid SDF must parse");
    let limits = ResolvedSdf::new(sdf, 1e-10, DelaySelect::Max).pulse_limits();
    let got: Vec<_> = (limits.iter())
        .map(|p| (p.input.as_str(), p.output.as_str(), p.limits, p.percent))
        .collect();
    assert_eq!(
        got,
        [
            ("u1.a", "u1.y", [Some(30.0), Some(40.0)], false),
            ("", "", [Some(30.0), Some(30.0)], false),
            ("u1.a", "u1.y", [Some(20.0), Some(40.0)], true),
        ]
    );
}
