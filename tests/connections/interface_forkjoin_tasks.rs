//! IEEE 1800-2023 §25.7.4: an interface task declared `extern forkjoin` may
//! be defined by every module connected to the interface; a call through the
//! interface runs all of the definitions as a `fork ... join`. Without
//! `forkjoin`, a second module exporting the same task is an error.
//! `extern forkjoin` was a parse error.

use xezim_core::ElaboratedModule;
use xezim_core::ast::stmt::{JoinType, StatementKind};

fn elaborate(src: &str) -> Result<ElaboratedModule, String> {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["t.sv".to_string()],
        &[],
    )
    .map(|(_, mut m)| {
        m.materialize_pending();
        m
    })
    .map_err(|e| format!("{e:?}"))
}

const BUS: &str = "interface ifc;
       int n;
       extern forkjoin task count();
       modport tgt(inout n, export count);
     endinterface
     module mem(ifc.tgt a);
       task a.count(); a.n++; endtask
     endmodule";

#[test]
fn a_forkjoin_call_forks_every_connected_definition() {
    let m = elaborate(&format!(
        "{BUS}
         module top;
           ifc i1();
           mem m1(i1);
           mem m2(i1);
           initial i1.count;
         endmodule"
    ))
    .expect("elaborates");
    for key in ["m1.a.count", "m2.a.count"] {
        assert!(m.tasks.contains_key(key), "no task {key}");
    }
    let t = m.tasks.get("i1.count").expect("no task i1.count");
    let [stmt] = &t.items[..] else {
        panic!("i1.count body is not a single fork: {:?}", t.items.len());
    };
    let StatementKind::ParBlock { join_type, stmts, .. } = &stmt.kind else {
        panic!("i1.count body is not a fork");
    };
    assert!(matches!(join_type, JoinType::Join));
    assert_eq!(stmts.len(), 2, "one branch per connected module");
}

#[test]
fn two_modules_cannot_export_one_task_without_forkjoin() {
    let err = elaborate(
        "interface ifc;
           extern task t();
           modport tgt(export t);
         endinterface
         module mem(ifc.tgt a);
           task a.t(); endtask
         endmodule
         module top;
           ifc i1();
           mem m1(i1);
           mem m2(i1);
         endmodule",
    )
    .expect_err("two exports of a plain extern task");
    assert!(err.contains("§25.7.4"), "{err}");
}

#[test]
fn a_forkjoin_task_with_no_definition_reports_an_error_when_called() {
    // §25.7.4: no connected module defines the task, so a call reports a
    // run-time error and returns with no effect.
    let m = elaborate(
        "interface ifc;
           extern forkjoin task ping();
           modport tgt(export ping);
         endinterface
         module quiet(ifc.tgt a);
         endmodule
         module top;
           ifc i1();
           quiet q(i1);
           initial i1.ping;
         endmodule",
    )
    .expect("elaboration failed");
    let task = &m.tasks["i1.ping"];
    let [stmt] = &task.items[..] else {
        panic!("expected one statement, got {:?}", task.items);
    };
    let StatementKind::Expr(e) = &stmt.kind else {
        panic!("expected a system call, got {:?}", stmt.kind);
    };
    let text = format!("{e:?}");
    assert!(text.contains("$error") && text.contains("forkjoin"), "{text}");
}
