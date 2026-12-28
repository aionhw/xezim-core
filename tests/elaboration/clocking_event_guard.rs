//! §14.3, §9.4.2.3: the `iff` guard on a clocking block's declaration event
//! must survive parsing and elaboration so `@(cb)` can apply it.

use xezim_core::{
    ast::{Description, expr::ExprKind},
    elaborate::{Definition, elaborate_module},
    hasher::HashMap,
};

#[test]
fn clocking_event_iff_guard_is_retained() {
    let parsed = xezim_core::parse_str(
        r#"
module top;
  logic clk, en, a;
  clocking cb @(posedge clk iff en);
    input a;
  endclocking
endmodule
"#,
    )
    .expect("parse");
    let Description::Module(module) = &parsed.source.descriptions[0] else {
        panic!("module");
    };
    let model =
        elaborate_module(Definition::Module(module), &HashMap::default()).expect("elaborate");
    let cb = &model.clocking_blocks["cb"];
    let guard = cb.event_iff.as_ref().expect("iff guard");
    let ExprKind::Ident(name) = &guard.kind else {
        panic!("identifier guard, got {:?}", guard.kind);
    };
    assert_eq!(name.path.last().unwrap().name.name, "en");
}
