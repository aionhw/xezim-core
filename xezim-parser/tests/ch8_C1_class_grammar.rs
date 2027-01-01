//! IEEE 1800-2023 Clause 8 parser-grammar conformance (audit item C1):
//!   - nested `interface class` inside a class body (§8.3 Syntax 8-1),
//!   - `type(this)` in type position returning the enclosing class (§6.20.2.1),
//!   - `function type(this) foo();` return type (§8.23),
//!   - rejecting `class Bad extends A, B;` multiple inheritance on a
//!     non-interface class (§8.13),
//!   - rejecting `type(this)` outside any class declaration (§8.23).

use sv_parser::{
    ast::{
        decl::{ClassDeclaration, ClassItem, ClassMethodKind},
        types::DataType,
        Description,
    },
    parse,
};

/// Serialise access to the global standard flag and restore it afterwards.
fn with_sv2023<R>(enabled: bool, f: impl FnOnce() -> R) -> R {
    static LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _guard = LOCK.lock().unwrap();
    let prev = sv_parser::is_sv2023();
    sv_parser::set_sv2023(enabled);
    let out = f();
    sv_parser::set_sv2023(prev);
    out
}

fn parse_2023(src: &str) -> sv_parser::ParseResult {
    with_sv2023(true, || parse(src))
}

/// First top-level class declaration in the source.
fn top_class(src: &str) -> ClassDeclaration {
    let result = parse_2023(src);
    assert!(result.errors.is_empty(), "unexpected errors: {:?}", result.errors);
    for desc in &result.source.descriptions {
        if let Description::Class(c) = desc {
            return c.clone();
        }
    }
    panic!("no top-level class in source");
}

// --------------------------------------------------------------------------
// Nested `interface class` (§8.3 Syntax 8-1)
// --------------------------------------------------------------------------

#[test]
fn nested_interface_class_parses() {
    let c = top_class(
        "class outer_c;
           interface class inner_if;
             pure virtual function int k();
           endclass
         endclass",
    );
    let ClassItem::Class(inner) = &c.items[0] else {
        panic!("expected nested class item");
    };
    assert!(inner.is_interface, "nested class must be an interface class");
    assert_eq!(inner.name.name, "inner_if");
    assert_eq!(inner.items.len(), 1);
}

#[test]
fn nested_regular_class_parses() {
    let c = top_class(
        "class outer_c;
           class inner_c;
             int x;
           endclass
         endclass",
    );
    let ClassItem::Class(inner) = &c.items[0] else {
        panic!("expected nested class item");
    };
    assert!(!inner.is_interface, "plain nested class is not an interface class");
    assert_eq!(inner.name.name, "inner_c");
}

// --------------------------------------------------------------------------
// Multiple inheritance rejection on non-interface class (§8.13)
// --------------------------------------------------------------------------

#[test]
fn reject_multiple_extends_on_class() {
    let result = parse_2023("class A; endclass class B; endclass class Bad extends A, B; endclass");
    assert!(
        result
            .errors
            .iter()
            .any(|e| e.message.contains("extends 2 base classes")),
        "expected §8.13 multiple-inheritance error, got: {:?}",
        result.errors
    );
}

// --------------------------------------------------------------------------
// `type(this)` in type position (§6.20.2.1, §8.23)
// --------------------------------------------------------------------------

#[test]
fn typedef_type_this_resolves_to_enclosing_class() {
    let c = top_class("class outer_c; typedef type(this) self_t; endclass");
    let ClassItem::Typedef(td) = &c.items[0] else {
        panic!("expected typedef item");
    };
    match &td.data_type {
        DataType::TypeReference { name, .. } => {
            assert_eq!(name.name.name, "outer_c", "type(this) must resolve to class name");
        }
        other => panic!("expected TypeReference to outer_c, got: {other:?}"),
    }
}

#[test]
fn var_type_this_resolves_to_enclosing_class() {
    let c = top_class("class outer_c; var type(this) kids[$]; endclass");
    let ClassItem::Property(prop) = &c.items[0] else {
        panic!("expected property item");
    };
    match &prop.data_type {
        DataType::TypeReference { name, .. } => {
            assert_eq!(name.name.name, "outer_c", "type(this) must resolve to class name");
        }
        other => panic!("expected TypeReference to outer_c, got: {other:?}"),
    }
}

#[test]
fn function_return_type_this_parses() {
    let c = top_class(
        "class outer_c;
           function type(this) add();
             return new;
           endfunction
         endclass",
    );
    let ClassItem::Method(method) = &c.items[0] else {
        panic!("expected method item");
    };
    let ClassMethodKind::Function(f) = &method.kind else {
        panic!("expected function method");
    };
    match &f.return_type {
        DataType::TypeReference { name, .. } => {
            assert_eq!(name.name.name, "outer_c", "function return type(this) must resolve");
        }
        other => panic!("expected TypeReference to outer_c, got: {other:?}"),
    }
}

#[test]
fn type_this_outside_class_is_rejected() {
    let result = parse_2023("module m; typedef type(this) bad_t; endmodule");
    assert!(
        result
            .errors
            .iter()
            .any(|e| e.message.contains("'type(this)' is only legal inside a class declaration")),
        "expected out-of-class type(this) error, got: {:?}",
        result.errors
    );
}