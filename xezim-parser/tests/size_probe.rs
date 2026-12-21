//! Temporary size probe for Issue #2030 Phase 5 item 1 (AST Expression shrink).
use sv_parser::ast::expr::{ExprKind, Expression, HierarchicalIdentifier, NumberLiteral};
use sv_parser::ast::{Identifier, Span};

#[test]
fn probe_sizes() {
    eprintln!("=== base types ===");
    eprintln!("Expression   = {}", std::mem::size_of::<Expression>());
    eprintln!("ExprKind     = {}", std::mem::size_of::<ExprKind>());
    eprintln!("Span         = {}", std::mem::size_of::<Span>());
    eprintln!("Identifier   = {}", std::mem::size_of::<Identifier>());
    eprintln!(
        "Hierarchical = {}",
        std::mem::size_of::<HierarchicalIdentifier>()
    );

    eprintln!("=== ExprKind per-variant silhouette (discriminant overlaid) ===");
    // Largest-payload heuristics: report the size of the *payload* variants that
    // are Vec/Box/String/Hierarchical heavy, since the enum rounds to the largest.
    eprintln!("NumberLiteral = {}", std::mem::size_of::<NumberLiteral>());
    eprintln!("String (variant) = {}", std::mem::size_of::<String>());
    eprintln!("Box<Expression> = {}", std::mem::size_of::<Box<Expression>>());
    eprintln!("Vec<Expression> = {}", std::mem::size_of::<Vec<Expression>>());
}

/// Compile-time size guard: report & bound Expression size.
#[test]
fn expr_size_bound() {
    let sz = std::mem::size_of::<Expression>();
    eprintln!("EXPR_SIZE={}", sz);
    // Achieved: 72 B -> 48 B (33% cut). The remaining fat inline variants
    // (Binary/Conditional/StringLiteral/Concatenation/AssignmentPattern at
    // 24 B each) are left UNBOXED by design: boxing them would (a) add a heap
    // allocation per node and (b) grow the enum tag layout to 32 B anyway
    // (24-byte payload + non-niching tag rounds to 32), so boxing the hot
    // Binary/Conditional nodes is memory-*increasing*, not decreasing.
    assert!(sz <= 48, "Expression grew to {} B", sz);
}
