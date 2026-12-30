//! §8.25, §6.20.3: a class variable declared in a module keeps each type
//! argument of its specialization. `C #(chandle) h;` was read as `C h;`.

use sv_parser::{
    ast::{
        Description,
        decl::ModuleItem,
        expr::{ExprKind, Expression},
        types::DataType,
    },
    parse,
};

/// The type arguments of the variable `h`, declared by `decl` in a module.
fn type_args(decl: &str) -> Vec<Expression> {
    let result = parse(&format!("module t; {decl} endmodule"));
    assert!(result.errors.is_empty(), "{decl}: {:?}", result.errors);
    let Description::Module(module) = &result.source.descriptions[0] else {
        panic!("expected a module");
    };
    let ModuleItem::DataDeclaration(data) = &module.items[0] else {
        panic!("expected a data declaration: {:?}", module.items[0]);
    };
    let DataType::TypeReference { type_args, .. } = &data.data_type else {
        panic!("expected a class type: {:?}", data.data_type);
    };
    type_args.clone()
}

#[test]
fn keyword_types_are_kept_as_names() {
    for name in [
        "chandle", "event", "string", "real", "shortreal", "realtime", "int", "time", "logic",
    ] {
        for decl in [
            format!("C #({name}) h;"),
            format!("C #({name}) h, h2;"),
            format!("C #({name}) h[$];"),
            format!("C #(.T({name})) h;"),
        ] {
            let args = type_args(&decl);
            assert_eq!(args.len(), 1, "{decl}");
            let arg = match &args[0].kind {
                ExprKind::NamedArg(named) => named.expr.as_deref().expect("a value"),
                _ => &args[0],
            };
            let ExprKind::Ident(ident) = &arg.kind else {
                panic!("{decl}: {arg:?}");
            };
            assert_eq!(ident.path[0].name.name, name, "{decl}");
        }
    }
}
