//! §23.8: the first segment of a hierarchical name that nothing in the
//! module declares is a scope name searched upward from the instance the
//! name is written in: the module itself, then each enclosing scope, up to
//! the top. A name no enclosing scope has is an elaboration error, even when
//! some other instance further down has a scope of that name.

fn elaborate(src: &str) -> Result<(), String> {
    crate::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["t.sv".to_string()],
        &[],
    )
    .map(|_| ())
}

#[test]
fn a_scope_only_below_a_sibling_is_not_found() {
    // `b` is `top.c.b`: neither `top.a` nor `top` has a scope `b`.
    let err = elaborate(
        "
module m; initial #1 $display(\"%0d\", b.y); endmodule
module bm; logic y = 1; endmodule
module cm; bm b(); endmodule
module top; m a(); cm c(); endmodule
",
    )
    .expect_err("b is not visible from top.a");
    assert!(err.contains("Undeclared identifier 'b'"), "{err}");
}

#[test]
fn two_scopes_below_siblings_are_not_found_either() {
    let err = elaborate(
        "
module m; always @(b.y) $display(\"%0d\", b.y); endmodule
module bm; logic y = 1; endmodule
module cm; bm b(); endmodule
module em; bm b(); endmodule
module top; m a(); cm c(); em e(); endmodule
",
    )
    .expect_err("b is not visible from top.a");
    assert!(err.contains("Undeclared identifier 'b'"), "{err}");
}

#[test]
fn upward_and_downward_scopes_are_found() {
    elaborate(
        "
module bm; logic y = 1; endmodule
module cm; bm b(); endmodule
module m;
  bm own();
  for (genvar i = 0; i < 1; i++) begin : g
    logic z = 0;
  end
  initial begin : blk
    logic v;
    #1 $display(\"%0d %0d %0d %0d %0d %0d %0d\",
      own.y,    // a child of this module
      g[0].z,   // a generate scope of this module
      c.b.y,    // a child of the enclosing scope
      top.c.b.y,// the top module by name
      cm_sib.y, // a scope the enclosing module declares
      barr[1].y,// an element of an enclosing instance array
      blk.v);   // a block of this module
  end
endmodule
module top;
  m a();
  cm c();
  bm cm_sib();
  bm barr[0:1]();
endmodule
",
    )
    .expect("every head resolves");
}

#[test]
fn a_module_name_of_an_enclosing_instance_is_found() {
    elaborate(
        "
module leaf; initial #1 $display(\"%0d\", mid.w); endmodule
module mid; logic w = 1; leaf l(); endmodule
module top; mid u(); endmodule
",
    )
    .expect("mid names the enclosing instance top.u");
}
