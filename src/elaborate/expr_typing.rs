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
//! the simulator's) removes that duplication. The simulator and bytecode
//! compiler now route through the oracle; the elaborator's bare parameter map
//! implements [`TypeEnv`] so a constant-expression path can call it too.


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

    /// §11.8.2 self-determined width of a LEAF `expr` (a number, a name, an
    /// indexed variable, a member, a call) as the engine resolves it from its
    /// own symbol tables. Returns `0` when the width is unknown. Operator
    /// shapes are owned by [`expression_self_width`]; only leaves reach this.
    #[inline]
    fn leaf_width(&mut self, _expr: &Expression) -> u32 {
        0
    }

    /// §11.8.2 self-determined width of a LEAF `expr` where unknown is a
    /// first-class answer: `None` means the engine cannot size it WITHOUT
    /// evaluating it (so the caller falls back) and is distinct from a
    /// genuine zero-width `Some(0)`. Operator shapes are owned by
    /// [`expression_self_width_opt`]; only leaves reach this.
    #[inline]
    fn leaf_width_opt(&mut self, _expr: &Expression) -> Option<u32> {
        None
    }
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
        ExprKind::Concatenation(_) => Some(false),
            ExprKind::Replication(_bx_replication) => Some(false),
            ExprKind::RangeSelect(_bx_range_select) => Some(false),
            ExprKind::StringLiteral(_) => Some(false),
        ExprKind::SystemCall(bx_system_call) if bx_system_call.name == "$signed" => { let _name = &bx_system_call.name; Some(true) },
        ExprKind::SystemCall(bx_system_call1) if bx_system_call1.name == "$unsigned" => { let _name = &bx_system_call1.name; Some(false) },
        _ => env.leaf_signedness(expr),
    }
}

/// §11.8.2 SELF-DETERMINED width of `expr` from its operator shape (the
/// Table 11-21 essentials) and its operands' self-determined widths. Leaves
/// defer to [`TypeEnv::leaf_width`]; unknown or engine-only shapes return `0`.
/// Self-determined width is what an operand contributes before any context
/// width is applied, so the same table holds for the elaborator, the bytecode
/// compiler, the simulator, and the lint.
///
/// The rules:
/// - a paren keeps its operand's width;
/// - a sized integer literal carries its declared size, an unsized decimal
///   its value's minimal size, an unsized based/`'`-literal `1`;
/// - sign-magnitude unary (`+ - ~`) keeps the operand's width, every other
///   unary (reductions, `!`) is `1`;
/// - context-determined binary `+ - * / % & | ^ ~^` is the MAX of the two
///   operands; a shift or `**` takes the LHS's width; every other binary is
///   `1`;
/// - a conditional is the MAX of its two branches;
/// - everything else (a name, index, member, call, concatenation, streaming,
///   `$signed`/`$unsigned`) is resolved by the environment's leaf width.
pub fn expression_self_width<E: TypeEnv + ?Sized>(expr: &Expression, env: &mut E) -> u32 {
    match &expr.kind {
        ExprKind::Paren(inner) => expression_self_width(inner, env),
        ExprKind::Number(bx_number)
            if matches!(&**bx_number, NumberLiteral::Integer { size: Some(_), .. }) => { let NumberLiteral::Integer {  size: Some(sz), ..  } = &**bx_number else { unreachable!() }; *sz },
        ExprKind::Number(bx_number1) if matches!(&**bx_number1, NumberLiteral::Integer { size: None, .. })  => { let n = &**bx_number1; let NumberLiteral::Integer { size: None, .. } = &**bx_number1 else { unreachable!() };
            crate::elaborate::number_literal_width(n)
        }
        ExprKind::Number(bx_number2) if matches!(&**bx_number2, NumberLiteral::UnbasedUnsized(_))  => { let NumberLiteral::UnbasedUnsized(_) = &**bx_number2 else { unreachable!() }; 1 },
        ExprKind::Unary { op, operand } => match op {
            UnaryOp::Plus | UnaryOp::Minus | UnaryOp::BitNot => expression_self_width(operand, env),
            _ => 1,
        },
        ExprKind::Binary { op, left, right } => match op {
            BinaryOp::Add
            | BinaryOp::Sub
            | BinaryOp::Mul
            | BinaryOp::Div
            | BinaryOp::Mod
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
            | BinaryOp::BitXnor => {
                expression_self_width(left, env).max(expression_self_width(right, env))
            }
            BinaryOp::ShiftLeft
            | BinaryOp::ShiftRight
            | BinaryOp::ArithShiftLeft
            | BinaryOp::ArithShiftRight
            | BinaryOp::Power => expression_self_width(left, env),
            _ => 1,
        },
        ExprKind::Conditional {
            then_expr,
            else_expr,
            ..
        } => expression_self_width(then_expr, env)
            .max(expression_self_width(else_expr, env)),
        _ => env.leaf_width(expr),
    }
}

/// §11.6.1 Table 11-21: the binary operators whose RESULT is one bit.
#[inline]
pub fn binary_yields_one_bit(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Eq
            | BinaryOp::Neq
            | BinaryOp::CaseEq
            | BinaryOp::CaseNeq
            | BinaryOp::WildcardEq
            | BinaryOp::WildcardNeq
            | BinaryOp::Lt
            | BinaryOp::Leq
            | BinaryOp::Gt
            | BinaryOp::Geq
            | BinaryOp::LogAnd
            | BinaryOp::CondAnd
            | BinaryOp::LogOr
            | BinaryOp::LogImplies
            | BinaryOp::LogEquiv
    )
}

/// §11.6.1 Table 11-21: the unary operators whose RESULT is one bit (logical
/// negation and the reductions). Sign/bitwise unary (`+ - ~`) and the
/// pre/post increment/decrement forms are NOT one bit; the former keep the
/// operand's width, the latter are handled by the caller's fallback policy.
#[inline]
pub fn unary_yields_one_bit(op: UnaryOp) -> bool {
    matches!(
        op,
        UnaryOp::LogNot
            | UnaryOp::BitAnd
            | UnaryOp::BitNand
            | UnaryOp::BitOr
            | UnaryOp::BitNor
            | UnaryOp::BitXor
            | UnaryOp::BitXnor
    )
}

/// §11.8.2 SELF-DETERMINED width of `expr` with `None` as a first-class
/// "cannot size without evaluation" answer (distinct from a real zero-width
/// `Some(0)`). This is the operator-shape counterpart of
/// [`expression_self_width`] for engines that must distinguish unknown from
/// zero and must never RUN a leaf (the simulator's `lrm_self_width`).
///
/// The operator rules that both entry points share (§11.8.2 / Table 11-21):
/// - a paren keeps its operand's width;
/// - a sized integer literal carries its declared size, an unsized decimal
///   its value's minimal size (`cached_val` fast path when present), an
///   unsized `'`-literal `1`, and a real or `time` literal is unknown
///   (`None`);
/// - sign-magnitude unary (`+ - ~`) keeps the operand's width, one-bit
///   unaries ([`unary_yields_one_bit`]) are `1`, and any other unary
///   (pre/post increment/decrement, SVA) is `None`;
/// - context-determined binary `+ - * / % & | ^ ~^` is the MAX of the two
///   operand widths, propagating `None` (unknown) if either operand is
///   unknown — unlike the `u32`/zero-sentinel [`expression_self_width`], this
///   falls back rather than silently treating unknown as zero;
/// - a shift or `**` takes the LHS's width;
/// - one-bit binary results ([`binary_yields_one_bit`]) are `1`; any other
///   binary (assignment, implication, sequence forms) is `None`;
/// - a conditional is the MAX of its two branches, propagating `None`;
/// - `inside` is one bit;
/// - everything else (a name, index, member, call, concatenation, streaming,
///   `$signed`/`$unsigned`) is resolved by [`TypeEnv::leaf_width_opt`].
pub fn expression_self_width_opt<E: TypeEnv + ?Sized>(
    expr: &Expression,
    env: &mut E,
) -> Option<u32> {
    match &expr.kind {
        ExprKind::Paren(inner) => expression_self_width_opt(inner, env),
        ExprKind::Number(bx_number) => match &**bx_number {
            NumberLiteral::Integer {
                size: Some(sz), ..
            } => Some(*sz),
            n @ NumberLiteral::Integer {
                size: None,
                cached_val,
                ..
            } => Some(cached_val.get().map_or_else(
                || crate::elaborate::number_literal_width(n),
                |(_, _, width)| width,
            )),
            NumberLiteral::UnbasedUnsized(_) => Some(1),
            // A real or `time` literal has no integer self-determined width.
            NumberLiteral::Real(_) | NumberLiteral::Time(_) => None,
        },
        ExprKind::Unary { op, operand } => match op {
            UnaryOp::Plus | UnaryOp::Minus | UnaryOp::BitNot => {
                expression_self_width_opt(operand, env)
            }
            op if unary_yields_one_bit(*op) => Some(1),
            _ => None,
        },
        ExprKind::Binary { op, left, right } => match op {
            BinaryOp::Add
            | BinaryOp::Sub
            | BinaryOp::Mul
            | BinaryOp::Div
            | BinaryOp::Mod
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
            | BinaryOp::BitXnor => Some(
                expression_self_width_opt(left, env)?
                    .max(expression_self_width_opt(right, env)?),
            ),
            BinaryOp::ShiftLeft
            | BinaryOp::ShiftRight
            | BinaryOp::ArithShiftLeft
            | BinaryOp::ArithShiftRight
            | BinaryOp::Power => expression_self_width_opt(left, env),
            op if binary_yields_one_bit(*op) => Some(1),
            _ => None,
        },
        ExprKind::Inside(_) => Some(1),
        ExprKind::Conditional {
            then_expr,
            else_expr,
            ..
        } => Some(
            expression_self_width_opt(then_expr, env)?
                .max(expression_self_width_opt(else_expr, env)?),
        ),
        _ => env.leaf_width_opt(expr),
    }
}

impl<T: TypeEnv + ?Sized> TypeEnv for &mut T {
    #[inline]
    fn leaf_signedness(&mut self, expr: &Expression) -> Option<bool> {
        (**self).leaf_signedness(expr)
    }
    #[inline]
    fn leaf_width(&mut self, expr: &Expression) -> u32 {
        (**self).leaf_width(expr)
    }
    #[inline]
    fn leaf_width_opt(&mut self, expr: &Expression) -> Option<u32> {
        (**self).leaf_width_opt(expr)
    }
}

/// §11.8.1 leaf signedness of an expression whose named operands resolve in a
/// bare name→`Value` table — the elaborator's common constant environment.
/// Named operands answer from the bound value's declared signedness (§6.20.2
/// for an untyped parameter's value), `x.y` from the `x::y` entry, a call from
/// its function's return type, and `inside`/a select/unknown shapes unsigned or
/// signed per the elaborator's historical answers, so adopting this trait for a
/// parameter map never changes what `untyped_param_is_signed` reports.
impl TypeEnv for HashMap<String, Value> {
    fn leaf_signedness(&mut self, expr: &Expression) -> Option<bool> {
        let lookup = |name: &str| self.get(name).filter(|v| !v.is_real).map(|v| v.is_signed);
        Some(match &expr.kind {
            ExprKind::Number(bx_number3)
                if matches!(&**bx_number3, NumberLiteral::Integer { .. }) => { let NumberLiteral::Integer {  signed, ..  } = &**bx_number3 else { unreachable!() }; *signed },
            ExprKind::Number(__nzu) if matches!(&**__nzu, NumberLiteral::UnbasedUnsized(_)) => true,
            ExprKind::Index { .. } => true,
            ExprKind::Ident(bx_ident) if (&**bx_ident).root.is_none() && (&**bx_ident).path.len() == 1 => { let h = &**bx_ident;
                if !h.path[0].selects.is_empty() {
                    true
                } else {
                    let raw = h.path[0].name.name.as_str();
                    lookup(raw)
                        .or_else(|| {
                            lookup(crate::sv_parser::strip_unit_scope_name(raw).unwrap_or(raw))
                        })
                        .unwrap_or(true)
                }
            }
            ExprKind::MemberAccess(bx_member_access) => { let (expr, member) = (&bx_member_access.expr, &bx_member_access.member); match &expr.kind {
                ExprKind::Ident(bx_ident1) if (&**bx_ident1).root.is_none() && (&**bx_ident1).path.len() == 1 => { let h = &**bx_ident1; lookup(&format!(
                    "{}::{}",
                    h.path[0].name.name, member.name
                ))
                .unwrap_or(true) },
                _ => true,
            } },
            ExprKind::Inside(_bx_inside) => { false },
            ExprKind::Call(bx_call) => {let func = &bx_call.func;
                const_context::function_type_resolved(func, &*self)
                    .filter(|t| t.integral)
                    .is_none_or(|t| t.signed)
            }
            _ => true,
        })
    }
}

#[cfg(test)]
mod tests {
    use crate::ast::expr::{
        BinaryOp, ExprKind, NumberBase, NumberLiteral, UnaryOp,
    };
    use crate::ast::Span;
    use crate::ast::cache::LiteralCache;

    use super::*;

    /// An environment that resolves every leaf as unknown (None). Lets the
    /// tests exercise the pure Table 11-21 operator-shape rules in isolation.
    struct Unknown;
    impl TypeEnv for Unknown {
        fn leaf_signedness(&mut self, _: &Expression) -> Option<bool> {
            None
        }
    }

    fn int(size: u32) -> Expression {
        Expression::new(
            ExprKind::Number(Box::new(NumberLiteral::Integer {
                signed: false,
                size: Some(size),
                base: NumberBase::Decimal,
                value: "0".into(),
                cached_val: LiteralCache::new(None),
            })),
            Span::dummy(),
        )
    }
    fn real() -> Expression {
        Expression::new(
            ExprKind::Number(Box::new(NumberLiteral::Real(1.0))),
            Span::dummy(),
        )
    }
    fn time() -> Expression {
        Expression::new(
            ExprKind::Number(Box::new(NumberLiteral::Time(1.0))),
            Span::dummy(),
        )
    }
    fn binary(op: BinaryOp, l: Expression, r: Expression) -> Expression {
        Expression::new(
            ExprKind::Binary {
                op,
                left: Box::new(l),
                right: Box::new(r),
            },
            Span::dummy(),
        )
    }
    fn unary(op: UnaryOp, operand: Expression) -> Expression {
        Expression::new(
            ExprKind::Unary {
                op,
                operand: Box::new(operand),
            },
            Span::dummy(),
        )
    }
    fn cond(then_expr: Expression, else_expr: Expression) -> Expression {
        Expression::new(
            ExprKind::Conditional {
                condition: Box::new(int(1)),
                then_expr: Box::new(then_expr),
                else_expr: Box::new(else_expr),
            },
            Span::dummy(),
        )
    }
    /// An expression unknown to the oracle: a bare leaf that the environment
    /// resolves as None. `Unknown::leaf_width_opt` returns None for any
    /// non-operator shape, so a Paren wrapping a leaf defers to it.
    fn leaf() -> Expression {
        // A leaf the oracle does not own: use a Paren whose inner is itself
        // non-operator? Paren recurses. Use an Ident leaf directly. Easiest
        // unknown leaf the environment resolves to None: any node the oracle
        // defers via leaf_width_opt. `Concatenation` is such a shape.
        Expression::new(
            ExprKind::Concatenation(vec![int(3), int(7)]),
            Span::dummy(),
        )
    }
    fn w(e: &Expression) -> Option<u32> {
        expression_self_width_opt(e, &mut Unknown)
    }

    #[test]
    fn sized_integer_width() {
        assert_eq!(w(&int(16)), Some(16));
    }

    #[test]
    fn real_time_are_unknown() {
        assert_eq!(w(&real()), None);
        assert_eq!(w(&time()), None);
    }

    #[test]
    fn sign_unary_keeps_width() {
        // `-` and `~` keep the operand width; reductions yield one bit.
        assert_eq!(w(&unary(UnaryOp::Minus, int(12))), Some(12));
        assert_eq!(w(&unary(UnaryOp::BitNot, int(12))), Some(12));
        assert_eq!(w(&unary(UnaryOp::LogNot, int(12))), Some(1));
        assert_eq!(w(&unary(UnaryOp::BitAnd, int(12))), Some(1));
    }

    #[test]
    fn incr_unary_is_unknown() {
        // Pre/post increment/decrement are NOT sized as one bit here; the
        // caller's fallback policy applies (None).
        assert_eq!(w(&unary(UnaryOp::PreIncr, int(12))), None);
        assert_eq!(w(&unary(UnaryOp::PostDecr, int(12))), None);
    }

    #[test]
    fn context_binary_is_max() {
        assert_eq!(w(&binary(BinaryOp::Add, int(8), int(13))), Some(13));
        assert_eq!(w(&binary(BinaryOp::Mul, int(4), int(16))), Some(16));
    }

    #[test]
    fn shift_takes_lhs() {
        assert_eq!(
            w(&binary(BinaryOp::ShiftLeft, int(8), int(3))),
            Some(8)
        );
        assert_eq!(w(&binary(BinaryOp::Power, int(6), int(9))), Some(6));
    }

    #[test]
    fn one_bit_binary() {
        assert_eq!(w(&binary(BinaryOp::Eq, int(8), int(8))), Some(1));
        assert_eq!(w(&binary(BinaryOp::Lt, int(8), int(8))), Some(1));
        assert_eq!(w(&binary(BinaryOp::LogAnd, int(8), int(8))), Some(1));
    }

    #[test]
    fn assignment_binary_is_unknown() {
        assert_eq!(w(&binary(BinaryOp::Assign, int(8), int(8))), None);
    }

    #[test]
    fn unknown_operand_propagates_in_context_binary() {
        // max is `?`-propagated: either unknown operand -> None.
        assert_eq!(w(&binary(BinaryOp::Add, leaf(), int(8))), None);
        assert_eq!(w(&binary(BinaryOp::Add, int(8), leaf())), None);
    }

    #[test]
    fn unknown_operand_propagates_in_conditional() {
        assert_eq!(w(&cond(leaf(), int(8))), None);
        assert_eq!(w(&cond(int(8), leaf())), None);
        assert_eq!(w(&cond(int(4), int(9))), Some(9));
    }

    #[test]
    fn paren_keeps_width() {
        assert_eq!(
            w(&Expression::new(ExprKind::Paren(Box::new(int(20))), Span::dummy())),
            Some(20)
        );
    }

    #[test]
    fn inside_is_one_bit() {
        assert_eq!(
            w(&Expression::new(ExprKind::Inside(Box::new(
                crate::ast::expr::InsideData {
                    expr: Box::new(int(8)),
                    ranges: vec![int(0), int(10)],
                }
            )), Span::dummy())),
            Some(1)
        );
    }
}
