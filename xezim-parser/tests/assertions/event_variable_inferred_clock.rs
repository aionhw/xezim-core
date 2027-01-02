//! IEEE 1800-2023 §16.14.6(c): an event expression consisting solely of an
//! event variable qualifies as the inferred clock of a procedural
//! concurrent assertion when it does not appear elsewhere in the body.

use sv_parser::ast::Description;
use sv_parser::ast::decl::ModuleItem;
use sv_parser::ast::stmt::StatementKind;

fn inferred_clock_edge(src: &str) -> Option<Option<sv_parser::ast::stmt::Edge>> {
    let result = sv_parser::parse(src);
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let Description::Module(module) = &result.source.descriptions[0] else {
        panic!("no module")
    };
    fn find(stmt: &sv_parser::ast::stmt::Statement) -> Option<Option<sv_parser::ast::stmt::Edge>> {
        match &stmt.kind {
            StatementKind::Assertion(a) => a.inferred_clock.as_ref().map(|c| c.edge),
            StatementKind::TimingControl { stmt, .. } => find(stmt),
            StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
                stmts.iter().find_map(find)
            }
            _ => None,
        }
    }
    for item in &module.items {
        if let ModuleItem::AlwaysConstruct(ac) = item
            && let Some(edge) = find(&ac.stmt)
        {
            return Some(edge);
        }
    }
    panic!("no procedural assertion found")
}

#[test]
fn event_variable_is_the_inferred_clock() {
    let edge = inferred_clock_edge(
        "module t; event ev; logic r;
           always @(ev) a1: assert property (r);
         endmodule",
    );
    assert_eq!(edge, Some(None), "the bare event variable is the clock");
}

#[test]
fn edge_form_still_infers() {
    let edge = inferred_clock_edge(
        "module t; logic clk, r;
           always @(posedge clk) a1: assert property (r);
         endmodule",
    );
    assert_eq!(
        edge,
        Some(Some(sv_parser::ast::stmt::Edge::Posedge)),
        "the edge form is the clock"
    );
}
