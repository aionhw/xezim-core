//! IEEE 1800-2023 §17.7: a checker variable may be declared `rand` (a free
//! variable), and §17.7.2 starts one not initialized in its declaration with
//! an unconstrained random value. `rand bit r;` was a parse error.

use sv_parser::ast::decl::{ModuleItem, PackageItem};
use sv_parser::ast::expr::ExprKind;
use sv_parser::ast::Description;
use sv_parser::parse;

fn checker_items(src: &str) -> Vec<ModuleItem> {
    let r = parse(src);
    assert!(r.errors.is_empty(), "{:?}", r.errors);
    for d in r.source.descriptions {
        if let Description::PackageItem(PackageItem::Checker(c)) = d {
            return c.items;
        }
    }
    panic!("no checker");
}

#[test]
fn a_free_checker_variable_starts_random_unless_initialized() {
    let items = checker_items(
        "checker ck(event clk);
           rand bit r;
           rand const bit [7:0] k, v = 8'h5;
           bit plain;
         endchecker",
    );
    let decls: Vec<_> = items
        .iter()
        .filter_map(|i| match i {
            ModuleItem::DataDeclaration(d) => Some(d),
            _ => None,
        })
        .collect();
    assert_eq!(decls.len(), 3);
    let random = |e: &Option<Box<sv_parser::ast::expr::Expression>>| {
        matches!(e.as_deref().map(|e| &e.kind),
            Some(ExprKind::SystemCall(__d))
                if __d.name.as_str() == "$__xz_checker_random_value" && __d.args.len() == 1)
    };
    assert!(random(&decls[0].declarators[0].init), "r");
    assert!(decls[1].const_kw);
    assert!(random(&decls[1].declarators[0].init), "k");
    assert!(
        !random(&decls[1].declarators[1].init),
        "v keeps its initializer"
    );
    assert!(decls[2].declarators[0].init.is_none(), "plain is not free");
}

#[test]
fn rand_outside_a_checker_is_still_an_error() {
    let r = parse("module m; rand bit r; endmodule");
    assert!(!r.errors.is_empty());
}
