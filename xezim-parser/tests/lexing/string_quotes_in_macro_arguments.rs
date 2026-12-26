//! IEEE 1800-2023 §5.9, §22.5.1: a string literal in a macro argument ends at
//! its closing quote. A quote is escaped by an odd number of backslashes.
use sv_parser::preprocessor::Preprocessor;

fn expand(call: &str) -> String {
    let mut pp = Preprocessor::new();
    let out = pp.preprocess(&format!("`define P(x, y) <x|y>\n{call}\n"));
    assert!(pp.errors().is_empty(), "{call}: {:?}", pp.errors());
    out.trim().to_string()
}

#[test]
fn an_escaped_backslash_does_not_escape_the_quote() {
    assert_eq!(expand(r#"`P("a\\", "b")"#), r#"<"a\\"|"b">"#);
    assert_eq!(expand(r#"`P("c", "d\\")"#), r#"<"c"|"d\\">"#);
    assert_eq!(expand(r#"`P("\\\\", ")")"#), r#"<"\\\\"|")">"#);
}

#[test]
fn an_escaped_quote_stays_in_the_string() {
    assert_eq!(expand(r#"`P("a\"", "(,")"#), r#"<"a\""|"(,">"#);
    assert_eq!(expand(r#"`P("a\\\",b", "c")"#), r#"<"a\\\",b"|"c">"#);
}
