//! IEEE 1800-2023 §25.7, §25.7.3: a module connected to an interface can
//! define a task for it with a hierarchical name, `task port.name`; the
//! interface declares it `extern` (or a modport `export`s it), and a call
//! through the interface, `ifc_inst.name(...)`, runs the module's body. The
//! `port.name` form was a parse error.

use xezim_core::ElaboratedModule;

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

#[test]
fn a_task_defined_through_an_interface_port_belongs_to_the_bound_interface() {
    // `i1` is instantiated after `u1` and `i2` before `u2`, so neither
    // order lets the interface's bodiless prototype replace the definition.
    let m = elaborate(
        "interface ifc;
           int r;
           extern task t(input int a);
           modport mp(inout r, export task t(input int a));
         endinterface
         module m1(ifc.mp i);
           int calls;
           task i.t(input int a); i.r = i.r + a; calls++; endtask
         endmodule
         module top;
           m1 u1(i1);
           ifc i1();
           ifc i2();
           m1 u2(i2);
           initial i1.t(5);
         endmodule",
    )
    .expect("elaborates");
    for key in ["i1.t", "i2.t"] {
        let t = m.tasks.get(key).unwrap_or_else(|| panic!("no task {key}"));
        assert!(!t.items.is_empty(), "{key} is the bodiless prototype");
    }
    assert!(!m.tasks.contains_key("u1.t"), "the task was kept under the module instance");
}

#[test]
fn a_hierarchical_task_name_needs_an_interface_port() {
    let err = elaborate(
        "module m1(input logic i);
           task i.t(input int a); endtask
         endmodule
         module top;
           logic x;
           m1 u1(x);
         endmodule",
    )
    .expect_err("`i` is not an interface port");
    assert!(err.contains("§25.7"), "{err}");
}

#[test]
fn exported_interface_tasks_do_not_collide_with_sibling_ports_or_module_locals() {
    // §25.7: `task i1.t` and `task i2.t` belong to their interfaces, not the
    // module's own namespace, so two interface ports exporting the same task
    // name and a module-local variable of that name must all coexist.
    let m = elaborate(
        "interface ifc;
           int r;
           extern task t(input int a);
         endinterface
         module m1(ifc i1, ifc i2);
           int t;
           task i1.t(input int a); i1.r = a + t; endtask
           task i2.t(input int a); i2.r = a * 2 + t; endtask
         endmodule
         module top;
           ifc a(), b();
           m1 u(a, b);
           initial begin a.t(3); b.t(4); end
         endmodule",
    )
    .expect("elaborates without scope collision");
    assert!(m.tasks.contains_key("a.t"), "missing a.t");
    assert!(m.tasks.contains_key("b.t"), "missing b.t");
    assert!(!m.tasks.contains_key("u.t"), "exported task leaked into u.t");
}
