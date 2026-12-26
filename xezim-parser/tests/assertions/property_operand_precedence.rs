//! IEEE 1800-2023 Table 16-3, §16.12: the operand of `if`-`else`, `always`,
//! `s_eventually` and the abort operators extends over `|->`, `and` and `or`;
//! the one of `not` and `nexttime` ends before them.

use sv_parser::ast::Description;
use sv_parser::ast::decl::ModuleItem;

/// The operators and names of property `body` in prefix order, without spans
/// and parentheses, so two bodies that group the same way compare equal.
fn shape(body: &str) -> String {
    let src = format!(
        "module m(input logic clk, a, b, c);\n  property p; @(posedge clk) {body}; endproperty\nendmodule\n"
    );
    let parsed = sv_parser::parse(&src);
    assert!(parsed.errors.is_empty(), "`{body}`: {:?}", parsed.errors);
    let Description::Module(module) = &parsed.source.descriptions[0] else {
        panic!()
    };
    let body = module.items.iter().find_map(|item| match item {
        ModuleItem::PropertyDeclaration(p) => p.body.as_ref(),
        _ => None,
    });
    let text = format!("{:?}", body.expect("a property body"));
    let mut out = String::new();
    let mut rest = text.as_str();
    while let Some(at) = rest.find("span: Span {") {
        out.push_str(&rest[..at]);
        rest = &rest[at..];
        rest = &rest[rest.find('}').map_or(rest.len(), |end| end + 1)..];
    }
    out.push_str(rest);
    out.replace("Paren(", "")
        .split(|c: char| !c.is_alphanumeric() && c != '_' && c != '$')
        .filter(|word| !word.is_empty())
        .collect::<Vec<_>>()
        .join(" ")
        .replace("Expression kind ", "")
        .replace(" cached_width WidthCache 4294967295", "")
}

#[test]
fn an_implication_belongs_to_the_operand() {
    for (written, grouped) in [
        ("if (c) a |-> b", "if (c) (a |-> b)"),
        (
            "if (c) a |-> b else b |-> a",
            "if (c) (a |-> b) else (b |-> a)",
        ),
        ("always a |-> b", "always (a |-> b)"),
        ("s_eventually a |-> b", "s_eventually (a |-> b)"),
        ("accept_on (c) a |-> b", "accept_on (c) (a |-> b)"),
        ("reject_on (c) a |-> b", "reject_on (c) (a |-> b)"),
    ] {
        assert_eq!(shape(written), shape(grouped), "{written}");
    }
}

#[test]
fn not_and_nexttime_end_before_it() {
    for (written, grouped) in [
        ("not a and b", "(not a) and b"),
        ("nexttime a and b", "(nexttime a) and b"),
    ] {
        assert_eq!(shape(written), shape(grouped), "{written}");
    }
}
