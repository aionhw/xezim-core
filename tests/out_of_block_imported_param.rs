//! IEEE 1800-2023 §8.24, §26.3: the body of an out-of-block class method is
//! in the scope of its class, and through it in the scope of the enclosing
//! package, so a name the class neither declares nor inherits binds through
//! the package's imports, exactly as in an in-class body. The out-of-block
//! body's class frame hid every name, so `bit [BUS_DW-1:0] a;` with
//! `BUS_DW` from `import bp::*;` kept the bare name, which the simulator
//! could not size (1 bit), while the in-class body and the method's own
//! formals were spelled `bp::BUS_DW` and were 32 bits.
use xezim_core::ast::decl::ClassMethodKind;

fn body_text(elab: &xezim_core::ElaboratedModule, class: &str, method: &str) -> String {
    let cls = &elab.classes[class];
    match &cls.methods[method].kind {
        ClassMethodKind::Function(f) => format!("{:?}", f.items),
        ClassMethodKind::Task(t) => format!("{:?}", t.items),
        _ => panic!("{class}::{method} has no body"),
    }
}

#[test]
fn out_of_block_body_binds_wildcard_imported_parameter() {
    let source = r#"
package bp; parameter int BUS_DW = 32; endpackage
package cp;
  import bp::*;
  class B; localparam int BUS_DW = 8; endclass
  class C;
    extern function void f();
    extern task t();
    function void g(); bit [BUS_DW-1:0] a; endfunction
  endclass
  class D extends B;
    extern function void f();
  endclass
  function void C::f(); bit [BUS_DW-1:0] a; endfunction
  task C::t(); begin logic [BUS_DW-1:0] b; end endtask
  function void D::f(); bit [BUS_DW-1:0] a; endfunction
endpackage
module top; import cp::*; C c; D d; endmodule
"#;
    let (_, elab) = xezim_core::parse_and_elaborate_multi(
        &[source.to_string()],
        Some("top"),
        &[],
        &["oob.sv".to_string()],
        &[],
    )
    .expect("elaborate");
    let bp = "name: \"bp\"";
    // The in-class body is the reference: its local names `bp::BUS_DW`.
    assert!(body_text(&elab, "C", "g").contains(bp));
    assert!(body_text(&elab, "C", "f").contains(bp), "C::f local");
    assert!(body_text(&elab, "C", "t").contains(bp), "C::t block local");
    // An inherited class parameter still hides the import.
    assert!(
        !body_text(&elab, "D", "f").contains(bp),
        "D::f inherits BUS_DW"
    );
}
