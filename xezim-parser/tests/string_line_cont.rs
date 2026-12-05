//! IEEE 1800-2023 §5.9: escaped physical newlines in both string forms.

use sv_parser::{
    ast::{Description, decl::ModuleItem, expr::ExprKind},
    diagnostics::locate,
    lexer::Lexer,
    parse::Parser,
};

#[test]
fn string_line_continuations_preserve_bytes_and_source_lines() {
    sv_parser::set_sv2023(true);
    for quotes in ["\"", "\"\"\""] {
        let cases = [
            ("a\\\nb", "ab"),
            ("a\\\r\nb", "ab"),
            ("\\\n", ""),
            ("\\n\\\n", "\n"),
            ("\\\\\\\n", "\\"),
        ];
        let even = (quotes.len() == 3).then_some(("\\\\\n", "\\\n"));
        for (contents, expected) in cases.into_iter().chain(even) {
            let src = format!(
                "module m;\nstring s = {quotes}{contents}{quotes},\ntail = \"tail\";\nendmodule\n"
            );

            // Bypass preprocessing as well, so the lexer and decoder see raw CRLF.
            let mut parser = Parser::new(Lexer::new(&src).tokenize());
            let raw = parser.parse_source_text();
            assert!(
                parser.diagnostics().is_empty(),
                "{:?}",
                parser.diagnostics()
            );

            let processed = sv_parser::parse(&src);
            assert!(processed.errors.is_empty(), "{:?}", processed.errors);
            assert!(processed.warnings.is_empty(), "{:?}", processed.warnings);
            assert!(processed.preprocess_errors.is_empty());
            let map = processed.line_map.as_ref().expect("preprocessed line map");
            for (tree, text, map) in [
                (&raw, src.as_str(), None),
                (&processed.source, processed.source_text.as_str(), Some(map)),
            ] {
                let Description::Module(module) = &tree.descriptions[0] else {
                    panic!("expected module");
                };
                let ModuleItem::DataDeclaration(data) = &module.items[0] else {
                    panic!("expected string declaration");
                };
                let ExprKind::StringLiteral(decoded) =
                    &data.declarators[0].init.as_ref().unwrap().kind
                else {
                    panic!("expected string literal");
                };
                assert_eq!(decoded, expected, "{quotes}{contents:?}{quotes}");
                let tail = data.declarators[1].init.as_ref().unwrap();
                assert_eq!(locate(text, map, "test.sv", tail.span).line, 4);
            }
        }
    }
}
