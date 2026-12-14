//! IEEE 1800-2023 §6.20.1, §9.3: a parameter declared in a procedural block
//! sizes the locals declared after it in the same block.
//!
//! `initial begin localparam int n = 5; logic [n-1:0] a; ... end` left `a`
//! one bit wide in the top module and in a module without parameters: the
//! fold that binds a block's own parameters into its locals' dimensions ran
//! only for an instance that had parameters, and the run-time sizing sees
//! the module's parameters, not the block's.

use xezim_core::ast::stmt::{Statement, StatementKind};
use xezim_core::elaborate::ElaboratedModule;

const SRC: &str = r#"module leaf0;
  initial begin
    localparam int n = 5;
    logic [n-1:0] la;
    la = '1;
  end
endmodule
module leafp #(parameter int P = 2);
  initial begin
    localparam int n = 5;
    logic [n-1:0] pa;
    logic [P-1:0] pb;
    pa = '1;
  end
endmodule
module top;
  localparam int M = 4;
  leaf0 u0 ();
  leafp u1 ();
  initial begin
    localparam int n = 5;
    parameter int q = 3;
    logic [n-1:0] a;
    logic [M-1:0] c;
    logic [q:0] d;
    begin : inner
      localparam int n = 7;
      logic [n-1:0] shadowed;
    end
    a = '1;
  end
  task automatic t;
    localparam int k = 6;
    logic [k-1:0] f;
    f = '1;
  endtask
endmodule"#;

fn design() -> ElaboratedModule {
    elaborate(SRC, "top")
}

fn elaborate(src: &str, top: &str) -> ElaboratedModule {
    let mut m = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some(top),
        &[],
        &["block_params.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    // An instance's processes are kept lazily until the simulator takes them.
    m.materialize_pending();
    m
}

/// The width of the statement-local `name` declared somewhere in `stmts`.
fn local_width(stmts: &[Statement], name: &str, m: &ElaboratedModule) -> Option<u32> {
    stmts.iter().find_map(|s| match &s.kind {
        StatementKind::VarDecl {
            data_type,
            declarators,
            ..
        } if declarators.iter().any(|d| names_local(&d.name.name, name)) => {
            Some(xezim_core::elaborate::resolve_type_width(
                data_type,
                Some(&m.parameters),
                Some(&m.typedefs),
            ))
        }
        StatementKind::SeqBlock { stmts, .. } => local_width(stmts, name, m),
        _ => None,
    })
}

/// A local of an instantiated module may carry its instance path (`u0.la`).
fn names_local(declared: &str, name: &str) -> bool {
    declared == name || declared.rsplit('.').next() == Some(name)
}

/// Every statement-local name declared in `stmts`, for a failure message.
fn local_names(stmts: &[Statement], out: &mut Vec<String>) {
    for s in stmts {
        match &s.kind {
            StatementKind::VarDecl { declarators, .. } => {
                out.extend(declarators.iter().map(|d| d.name.name.clone()))
            }
            StatementKind::SeqBlock { stmts, .. } => local_names(stmts, out),
            _ => {}
        }
    }
}

fn initial_local_width(m: &ElaboratedModule, name: &str) -> u32 {
    m.initial_blocks
        .iter()
        .find_map(|ib| local_width(std::slice::from_ref(&ib.stmt), name, m))
        .unwrap_or_else(|| {
            let mut seen = Vec::new();
            for ib in &m.initial_blocks {
                local_names(std::slice::from_ref(&ib.stmt), &mut seen);
            }
            panic!("no local `{name}` in an initial block; locals: {seen:?}")
        })
}

#[test]
fn block_parameter_sizes_a_local_of_the_top_module() {
    let m = design();
    assert_eq!(initial_local_width(&m, "a"), 5);
    assert_eq!(initial_local_width(&m, "d"), 4);
    assert_eq!(initial_local_width(&m, "c"), 4);
}

#[test]
fn inner_block_parameter_shadows_the_outer_one() {
    let m = design();
    assert_eq!(initial_local_width(&m, "shadowed"), 7);
}

#[test]
fn block_parameter_sizes_a_local_of_a_module_without_parameters() {
    let m = design();
    assert_eq!(initial_local_width(&m, "la"), 5);
}

#[test]
fn block_parameter_in_a_module_with_parameters_still_folds() {
    let m = design();
    assert_eq!(initial_local_width(&m, "pa"), 5);
    assert_eq!(initial_local_width(&m, "pb"), 2);
}

#[test]
fn block_parameter_sizes_a_task_local() {
    let m = design();
    let t = m.tasks.get("t").expect("task t");
    assert_eq!(local_width(&t.items, "f", &m), Some(6));
}

/// A top that a `bind` targets still folds its block parameters.
#[test]
fn block_parameter_sizes_a_local_of_a_bind_target_top() {
    let m = elaborate(
        "module chk; endmodule
module topb;
  initial begin
    localparam int n = 3;
    logic [n-1:0] b;
    b = '1;
  end
endmodule
bind topb chk u_chk ();",
        "topb",
    );
    assert_eq!(initial_local_width(&m, "b"), 3);
}
