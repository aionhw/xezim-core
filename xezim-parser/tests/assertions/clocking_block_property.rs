//! IEEE 1800-2023 §14.3, §16.14.6 b): a clocking block may declare sequences
//! and properties (`clocking_item ::= ... | assertion_item_declaration`),
//! each clocked by the block's event. They were skipped token by token, so
//! `assert property (cb.p)` named nothing.

use sv_parser::ast::decl::ModuleItem;
use sv_parser::ast::expr::ExprKind;
use sv_parser::ast::Description;
use sv_parser::parse;

fn items(src: &str) -> Vec<ModuleItem> {
    let r = parse(src);
    assert!(r.errors.is_empty(), "{:?}", r.errors);
    match r.source.descriptions.into_iter().next() {
        Some(Description::Module(m)) => m.items,
        _ => panic!("no module"),
    }
}

#[test]
fn a_clocking_block_property_joins_the_module_clocked_by_the_block() {
    let items = items(
        "module t; bit clk, a, b;
           clocking cb @(posedge clk);
             input a;
             property p; a |-> b; endproperty
             sequence s; a ##1 b; endsequence
           endclocking
           assert property (cb.p);
         endmodule",
    );
    let prop = items.iter().find_map(|i| match i {
        ModuleItem::PropertyDeclaration(p) => Some(p),
        _ => None,
    });
    let prop = prop.expect("the property is declared in the module");
    assert_eq!(prop.name.name, "cb::p");
    let body = prop.body.as_ref().expect("a parsed body");
    assert!(matches!(body.kind, ExprKind::SvaClocked { .. }), "{body:?}");
    let seq = items.iter().find_map(|i| match i {
        ModuleItem::SequenceDeclaration(s) => Some(s),
        _ => None,
    });
    let seq = seq.expect("the sequence is declared in the module");
    assert_eq!(seq.name.name, "cb::s");
    assert!(matches!(seq.body.as_ref().map(|b| &b.kind), Some(ExprKind::SvaClocked { .. })));
    assert!(items.iter().any(|i| matches!(i, ModuleItem::ClockingDeclaration(c) if c.signals.len() == 1)));
}
