//! IEEE 1800-2023 §5.9, §22.5.1: a string literal continued onto the next
//! line is one string literal to the preprocessor. No macro expands inside
//! its later lines, and a continued string in a macro body ignores the
//! escaped line end like one in the source text.

use sv_parser::{
    ast::{Description, decl::ModuleItem, expr::ExprKind},
    diagnostics::locate,
};

/// The string initializers of the module's declarations, in order, and the
/// source line of the last one.
fn strings(src: &str) -> (Vec<String>, u32) {
    let processed = sv_parser::parse(src);
    assert!(processed.errors.is_empty(), "{:?}", processed.errors);
    assert!(processed.preprocess_errors.is_empty());
    let Description::Module(module) = &processed.source.descriptions[0] else {
        panic!("expected module");
    };
    let mut out = Vec::new();
    let mut last = None;
    for item in &module.items {
        let ModuleItem::DataDeclaration(data) = item else {
            continue;
        };
        for declarator in &data.declarators {
            let init = declarator.init.as_ref().unwrap();
            let ExprKind::StringLiteral(text) = &init.kind else {
                panic!("expected a string literal");
            };
            out.push(text.clone());
            last = Some(init.span);
        }
    }
    let map = processed.line_map.as_ref();
    let line = locate(&processed.source_text, map, "test.sv", last.unwrap()).line;
    (out, line)
}

#[test]
fn no_macro_expands_in_a_continued_string() {
    let src = "`define FOO bar\nmodule m;\nstring a = \"x\\\n`FOO\", b = \"y\\\n// kept\\\n`FOO\";\nstring e = \"w\";\nendmodule\n";
    for ending in ["\n", "\r\n"] {
        let (got, line) = strings(&src.replace('\n', ending));
        assert_eq!(got, ["x`FOO", "y// kept`FOO", "w"], "{ending:?}");
        assert_eq!(line, 7, "{ending:?}");
    }
}

#[test]
fn no_macro_expands_in_a_later_line_of_a_triple_quoted_string() {
    sv_parser::set_sv2023(true);
    let src = "`define FOO bar\nmodule m;\nstring c = \"\"\"t\n`FOO\"\"\";\nstring e = \"w\";\nendmodule\n";
    let (got, line) = strings(src);
    assert_eq!(got, ["t\n`FOO", "w"]);
    assert_eq!(line, 5);
}

#[test]
fn a_macro_after_a_continued_string_still_expands() {
    let src = "`define ID(v) v\nmodule m;\nstring a = \"x\\\ny\", b = `ID(\n\"z\");\nstring e = \"w\";\nendmodule\n";
    let (got, line) = strings(src);
    assert_eq!(got, ["xy", "z", "w"]);
    assert_eq!(line, 6);
}

#[test]
fn a_continued_string_in_a_macro_body_ignores_the_line_end() {
    let src = "`define S \"ab\\\ncd\"\nmodule m;\nstring a = `S, b = \"`S\";\nendmodule\n";
    for ending in ["\n", "\r\n"] {
        let (got, _) = strings(&src.replace('\n', ending));
        assert_eq!(got, ["abcd", "`S"], "{ending:?}");
    }
}
