//! Canonical expression typing: the IEEE §11.8.1 signedness and §11.8.2
//! width rules for constant and runtime expressions, as one portable module
//! the four engines (elaborator, bytecode compiler, simulator, lint) can all
//! read rather than each re-deriving the operator tables by hand.
//!
//! This first module owns the *operator-shape* §11.8.1 signedness rules —
//! the part that is pure: it depends only on WHAT the operator is and the
//! signedness of its operands, never on how a leaf resolves. Leaf resolution
//! (the signedness of a `Number`, `Ident`, `Index`, `MemberAccess`, `Call`,
//! or `SystemCall`) is engine-specific and is handed to the environment
//! through [`TypeEnv::leaf_signedness`].
//!
//! The rules are currently additive: the engines still call their own
//! hand-rolled per-operator arms. Wiring each engine's signedness onto
//! [`expression_signedness`] (its operator-shape arms are byte-identical to
//! the simulator's) removes that duplication; the `allow(dead_code)` below
//! is dropped once the first engine routes through it.
#![allow(dead_code)]

use super::*;

/// The part of a constant/expression environment a type oracle asks for: the
/// signedness of a *leaf* node (a number, a name, an indexed variable, a
/// member, a call). Operator-shape signedness is expressed by the pure
/// [`expression_signedness`] rules on top of this, so each engine provides
/// only its own declared-type lookup and shares the §11.8.1 operator table.
///
/// Every existing environment answers leaf signedness from its own symbol
/// tables; the trait just names the contract. The four engines (elaborator,
/// bytecode compiler, simulator, type lint) each implement it, which is what
/// collapses their otherwise-duplicated per-operator signedness arms.
pub trait TypeEnv {
    /// Signedness of `expr` given its declared shape — `None` when the leaf
    /// is unknown (a local whose type resolution is not available yet).
    fn leaf_signedness(&mut self, expr: &Expression) -> Option<bool>;
}

/// §11.8.1 signedness join of two operand results: the result is unsigned if
/// either operand is unsigned, signed only if both are signed, and `None`
/// (still unknown) if at least one is unknown and neither is known-unsigned.
#[inline]
pub fn joint(left: Option<bool>, right: Option<bool>) -> Option<bool> {
    if left == Some(false) || right == Some(false) {
        Some(false)
    } else if left == Some(true) && right == Some(true) {
        Some(true)
    } else {
        None
    }
}

/// §11.8.1 signedness of `expr` from its operator shape and its operands'
/// signedness. Leaf nodes (and anything this table does not own) defer to
/// [`TypeEnv::leaf_signedness`], so the same rules hold for the elaborator,
/// the bytecode compiler, the simulator, and the lint.
///
/// The rules:
/// - a paren keeps its operand's signedness;
/// - arithmetic/logical/bitwise unary (`+ - ~`, pre/post incr/decr) keep the
///   operand's; every other unary (reductions, `!`) is unsigned;
/// - a shift or `**` take the LHS's signedness; context-determined binary
///   `+ - * / % & | ^ ~^` are SIGNED only when BOTH operands are signed
///   (§11.8.1: the type of the expression is the type of the operands, which
///   for binary come from the operands — unsigned if either is);
/// - every other binary operator yields an unsigned result;
/// - a conditional joins its two branch signednesses;
/// - concatenation/streaming/replication/string are unsigned;
/// - `$signed`/`$unsigned` pin the signedness.
pub fn expression_signedness<E: TypeEnv + ?Sized>(expr: &Expression, env: &mut E) -> Option<bool> {
    match &expr.kind {
        ExprKind::Paren(inner) => expression_signedness(inner, env),
        ExprKind::Unary { op, operand } => match op {
            UnaryOp::Plus
            | UnaryOp::Minus
            | UnaryOp::BitNot
            | UnaryOp::PreIncr
            | UnaryOp::PreDecr
            | UnaryOp::PostIncr
            | UnaryOp::PostDecr => expression_signedness(operand, env),
            _ => Some(false),
        },
        ExprKind::Binary { op, left, right } => match op {
            BinaryOp::ShiftLeft
            | BinaryOp::ShiftRight
            | BinaryOp::ArithShiftLeft
            | BinaryOp::ArithShiftRight
            | BinaryOp::Power => expression_signedness(left, env),
            BinaryOp::Add
            | BinaryOp::Sub
            | BinaryOp::Mul
            | BinaryOp::Div
            | BinaryOp::Mod
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
            | BinaryOp::BitXnor => {
                joint(expression_signedness(left, env), expression_signedness(right, env))
            }
            _ => Some(false),
        },
        ExprKind::Conditional {
            then_expr,
            else_expr,
            ..
        } => {
            joint(
                expression_signedness(then_expr, env),
                expression_signedness(else_expr, env),
            )
        }
        ExprKind::Concatenation(_)
        | ExprKind::Replication { .. }
        | ExprKind::RangeSelect { .. }
        | ExprKind::StringLiteral(_) => Some(false),
        ExprKind::SystemCall { name, .. } if name == "$signed" => Some(true),
        ExprKind::SystemCall { name, .. } if name == "$unsigned" => Some(false),
        _ => env.leaf_signedness(expr),
    }
}