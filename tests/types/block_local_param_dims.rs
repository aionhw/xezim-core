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

/// §26.2, §3.12.1: the same in a package and in the compilation unit, whose
/// bodies no instance's parameters are folded into.
#[test]
fn body_parameter_sizes_a_local_of_a_package_or_unit_body() {
    let m = elaborate(
        "package k; parameter int W = 64; endpackage
package p;
  localparam int BASE = 8;
  function automatic void pf(logic [63:0] v);
    localparam int N = k::W;
    localparam int HALF = N / 2;
    typedef bit [HALF-1:0] half_t;
    bit [N-1:0] whole;
    half_t part;
    for (int i = 0; i < N; i += HALF) begin
      localparam int N = BASE + 1;
      bit [N-1:0] inner;
    end
  endfunction
  class c;
    function void m();
      localparam int N = k::W;
      bit [N-1:0] held;
    endfunction
  endclass
endpackage
task automatic ut;
  localparam int N = 12;
  bit [N-1:0] unit_local;
endtask
module topp; import p::*; c o; initial begin pf(0); ut; end endmodule",
        "topp",
    );
    let pf = m.functions.get("pf").expect("function pf");
    assert_eq!(local_width(&pf.items, "whole", &m), Some(64));
    let body = pf.items.iter().find_map(|s| match &s.kind {
        StatementKind::For { body, .. } => Some(std::slice::from_ref(&**body)),
        _ => None,
    });
    assert_eq!(local_width(body.expect("the loop"), "inner", &m), Some(9));
    let half = pf.items.iter().find_map(|s| match &s.kind {
        StatementKind::Typedef(td) => Some(&td.data_type),
        _ => None,
    });
    let width =
        |dt| xezim_core::elaborate::resolve_type_width(dt, Some(&m.parameters), Some(&m.typedefs));
    assert_eq!(half.map(width), Some(32));
    let ut = m.tasks.get("ut").expect("task ut");
    assert_eq!(local_width(&ut.items, "unit_local", &m), Some(12));
    let method = &m.classes["c"].methods["m"];
    let items = match &method.kind {
        xezim_core::ast::decl::ClassMethodKind::Function(f) => &f.items,
        _ => panic!("m is a function"),
    };
    assert_eq!(local_width(items, "held", &m), Some(64));
}

/// §6.20.2, §6.24.1: the parameter's declared type and a cast to its size
/// still apply to the value that sizes the local. Widths as in Verilator.
#[test]
fn body_parameter_keeps_its_type_and_casts() {
    let m = elaborate(
        "package p;
  localparam int W = 9;
  typedef bit [2:0] small_t;
  function automatic int vbits(int v); return v <= 1 ? 1 : $clog2(v); endfunction
  function automatic void pf();
    localparam bit [3:0] T = 17;
    localparam [3:0] I = 18;
    localparam byte B = 8'd12;
    localparam int C = vbits(W);
    localparam int N = 3;
    localparam int M = N'(9);
    localparam int L = 64'h100000003;
    localparam small_t R = 10;
    bit [T:0] of_vector;
    bit [I:0] of_implicit;
    bit [B-1:0] of_byte;
    bit [C-1:0] of_call;
    bit [M:0] of_cast;
    bit [N'(9):0] in_cast;
    bit [$clog2(L)-1:0] of_int;
    bit [R:0] of_typedef;
    bit [{N}-1:0] in_concat;
    bit [{2{N[1:0]}}-1:0] in_replication;
    bit [B[3:2]:0] in_range;
    bit [B[2]+1:0] in_bit;
  endfunction
endpackage
module topc; import p::*; initial pf(); endmodule",
        "topc",
    );
    let pf = m.functions.get("pf").expect("function pf");
    for (name, width) in [
        ("of_vector", 2),
        ("of_implicit", 3),
        ("of_byte", 12),
        ("of_call", 4),
        ("of_cast", 2),
        ("in_cast", 2),
        ("of_int", 2),
        ("of_typedef", 3),
        ("in_concat", 3),
        ("in_replication", 15),
        ("in_range", 4),
        ("in_bit", 3),
    ] {
        assert_eq!(local_width(&pf.items, name, &m), Some(width), "{name}");
    }
}

/// §7.4.1, §11.5.1: a select of a body parameter follows the bounds and the
/// element widths the parameter was declared with. Widths as in Verilator.
#[test]
fn select_of_a_body_parameter_keeps_its_declared_layout() {
    let m = elaborate(
        "package p;
  typedef logic [0:3] up_t;
  function automatic void pf();
    localparam logic [0:3] A = 4'b1000;
    localparam logic [7:4] H = 4'b0110;
    localparam logic [0:1][3:0] E = 8'h52;
    localparam logic [1:0][0:3] D = 8'h86;
    localparam up_t T = 4'b1000;
    bit [A[0]+1:0] ascending;
    bit [A[0:1]+1:0] ascending_range;
    bit [A[0+:2]+1:0] indexed_range;
    bit [H[6]+1:0] offset;
    bit [H[6:5]+1:0] offset_range;
    bit [E[0]:0] element;
    bit [E[1]:0] second_element;
    bit [E[0][2]+1:0] element_bit;
    bit [D[1][0]+1:0] inner_ascending;
    bit [D[0][1:2]+1:0] inner_range;
    bit [T[0]+1:0] of_typedef;
  endfunction
endpackage
module topl; import p::*; initial pf(); endmodule",
        "topl",
    );
    let pf = m.functions.get("pf").expect("function pf");
    for (name, width) in [
        ("ascending", 3),
        ("ascending_range", 4),
        ("indexed_range", 4),
        ("offset", 3),
        ("offset_range", 5),
        ("element", 6),
        ("second_element", 3),
        ("element_bit", 3),
        ("inner_ascending", 3),
        ("inner_range", 5),
        ("of_typedef", 3),
    ] {
        assert_eq!(local_width(&pf.items, name, &m), Some(width), "{name}");
    }
}

/// §11.5.1, §6.20.1: a parameter of an enclosing block is a constant bound of
/// a part-select, also where it is computed from another one.
#[test]
fn block_parameters_bound_a_part_select() {
    let elaborate = |body: &str| {
        let source = format!(
            "module top; localparam W = 8; typedef logic [3:0] t; logic [W-1:0] d; int n;
             function automatic real half(int x); return x / 2.0; endfunction {body} endmodule"
        );
        xezim_core::parse_and_elaborate_multi(&[source], Some("top"), &[], &["t.sv".into()], &[])
            .map(|r| r.1)
    };
    for body in [
        "initial begin localparam HI = 3; $display(d[HI:0]); end",
        "always_comb begin localparam N = W / 2, HI = N - 1; if (d[HI:0] != 0) begin n = d[HI+1 -: N]; end end",
        "initial begin localparam HI = $clog2(W); begin localparam LO = HI - 2; d[HI:LO] = 0; end end",
        "initial begin localparam int N = $bits($time); $display(N); end",
        // Constants that go through a real or a string.
        "initial begin localparam real R = 3.0; localparam int HI = int'(R); $display(d[HI:0]); end",
        "initial begin localparam real R = 1.5; localparam int M = int'(R * 2.0); begin localparam int HI = M; $display(d[HI:0]); end end",
        "initial begin localparam real R = 3.0; localparam t HI = t'(R); $display(d[HI:0]); end",
        "initial begin localparam real R = 3.0; localparam int HI = R > 2.0 ? 3 : 1; $display(d[0 +: HI + 1]); end",
        "initial begin localparam real R = 3.0; localparam int HI = $bits(d) - 5 + int'(R * 0.0); $display(d[HI:0]); end",
        "initial begin localparam int HI = $ceil(2.5); $display(d[HI:0]); end",
        "initial begin localparam int HI = int'(half(6)); $display(d[HI:0]); end",
        "initial begin localparam HI = \"A\" - 62; $display(d[HI:0]); end",
    ] {
        elaborate(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for body in [
        "initial $display(d[n:0]);",
        "initial begin int W; $display(d[W:0]); end",
        "initial begin localparam HI=n; $display(d[HI:0]); end",
        "initial begin localparam W=3; begin int W; $display(d[W:0]); end end",
        "program p; initial begin int W; $display(d[W:0]); end endprogram",
        "initial begin begin localparam HI = 3; end $display(d[HI:0]); end",
        "initial begin localparam LO = 0; $display(d[n:LO]); end",
        "initial begin localparam HI = 3; begin int HI; $display(d[HI:0]); end end",
        "initial begin localparam int HI = int'(1.0 * n); $display(d[HI:0]); end",
        "initial begin int k; begin localparam int HI = int'(1.0 * k); $display(d[HI:0]); end end",
        "initial begin localparam real R = 3.0; begin real R; localparam int HI = int'(R); $display(d[HI:0]); end end",
        "initial begin localparam int M = int'(1.0 * n); localparam int HI = M; $display(d[HI:0]); end",
        "initial begin localparam int HI = int'(half(n)); $display(d[HI:0]); end",
        // §11.2.1, §20.3. A cast does not make a time read constant.
        "initial begin localparam int HI = int'($realtime) + 3; $display(d[HI:0]); end",
        "initial begin localparam int HI = int'(1.0 * $stime) + 3; $display(d[HI:0]); end",
        "initial begin localparam time T = $time; $display(T); end",
        "initial begin localparam int HI = $urandom_range(3); $display(d[HI:0]); end",
    ] {
        assert!(elaborate(body).is_err(), "{body} is accepted");
    }
}
