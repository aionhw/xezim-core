//! Expression parsing (IEEE 1800-2017 §A.8) with Pratt precedence climbing.

use super::items::ConstraintPos;
use super::{Parser, compact_syntax_list};
use crate::ast::Identifier;
use crate::ast::Span;
use crate::ast::expr::*;
use crate::ast::stmt::Edge;
use crate::diagnostics::Diagnostic;
use crate::lexer::token::TokenKind;

/// Table 16-3 (§16.12): the operand of `always`, `s_eventually`, `if`-`else`
/// and the abort operators, the lowest of all, extends as far right as it can
/// (`if (c) a |-> b` guards the whole implication).
const SVA_PROPERTY_OPERAND: u8 = 1;
/// The operand of `not` and `nexttime`, which bind tighter than `and`.
const SVA_NOT_OPERAND: u8 = 5;

impl<'a> Parser<'a> {
    pub(super) fn parse_expression(&mut self) -> Expression {
        self.parse_expr_bp(0)
    }

    /// Parse an expression that could be an lvalue in a statement context.
    /// Parses only up to identifier/select/concat without consuming `<=` or `=`.
    /// Falls back to full expression if the result doesn't look like an lvalue.
    pub(super) fn parse_lvalue_or_expr(&mut self) -> Expression {
        let save_pos = self.pos;
        // Parse primary + all postfix selects (bit/part/index selects, member access)
        let mut lval = self.parse_prefix();

        // Parse postfix selects: [idx], [l:r], [idx+:w], [idx-:w], .member
        loop {
            if self.at(TokenKind::LBracket) {
                let s = lval.span.start; // base (IEEE-1800 postfix spans the whole lvalue, not just the operator)
                self.bump();
                let idx = self.parse_expression();
                if self.eat(TokenKind::Colon).is_some() {
                    let right = self.parse_expression();
                    self.expect(TokenKind::RBracket);
                    lval = Expression::new(
                        ExprKind::RangeSelect(Box::new(RangeSelectData {
                            expr: Box::new(lval),
                            kind: RangeKind::Constant,
                            left: Box::new(idx),
                            right: Box::new(right),
                        })),
                        self.span_from(s),
                    );
                } else if self.eat(TokenKind::PlusColon).is_some() {
                    let width = self.parse_expression();
                    self.expect(TokenKind::RBracket);
                    lval = Expression::new(
                        ExprKind::RangeSelect(Box::new(RangeSelectData {
                            expr: Box::new(lval),
                            kind: RangeKind::IndexedUp,
                            left: Box::new(idx),
                            right: Box::new(width),
                        })),
                        self.span_from(s),
                    );
                } else if self.eat(TokenKind::MinusColon).is_some() {
                    let width = self.parse_expression();
                    self.expect(TokenKind::RBracket);
                    lval = Expression::new(
                        ExprKind::RangeSelect(Box::new(RangeSelectData {
                            expr: Box::new(lval),
                            kind: RangeKind::IndexedDown,
                            left: Box::new(idx),
                            right: Box::new(width),
                        })),
                        self.span_from(s),
                    );
                } else {
                    self.expect(TokenKind::RBracket);
                    lval = Expression::new(
                        ExprKind::Index {
                            expr: Box::new(lval),
                            index: Box::new(idx),
                        },
                        self.span_from(s),
                    );
                }
            } else if self.at(TokenKind::LParen) {
                // §10.4.2 / §25.9: a function returning an interface can
                // be the receiver of an assignment target. Keep its postfix
                // chain here so `get_v().data <= x` remains an NBA rather
                // than a discarded relational expression.
                let s = lval.span.start;
                let args = self.parse_call_args();
                lval = Expression::new(
                    ExprKind::Call(Box::new(CallData {
                        func: Box::new(lval),
                        args,
                    })),
                    self.span_from(s),
                );
            } else if self.at(TokenKind::Dot) {
                let s = lval.span.start; // base
                self.bump();
                let member = self.parse_binding_name();
                lval = Expression::new(
                    ExprKind::MemberAccess(Box::new(MemberAccessData {
                        expr: Box::new(lval),
                        member,
                        scoped: false,
                    })),
                    self.span_from(s),
                );
            } else if self.at(TokenKind::DoubleColon) {
                let s = lval.span.start; // base
                self.bump();
                let member = if self.at(TokenKind::KwNew) {
                    let tok = self.bump();
                    crate::ast::Identifier {
                        name: "new".to_string(),
                        span: self.token_span(tok),
                    }
                } else {
                    self.parse_identifier()
                };
                lval = Expression::new(
                    ExprKind::MemberAccess(Box::new(MemberAccessData {
                        expr: Box::new(lval),
                        member,
                        scoped: true,
                    })),
                    self.span_from(s),
                );
            } else {
                break;
            }
        }

        // If followed by `<=` or `=` or compound assign, this is likely an lvalue
        if self.at(TokenKind::Leq)
            || self.at(TokenKind::Assign)
            || self.at_any(&[
                TokenKind::PlusAssign,
                TokenKind::MinusAssign,
                TokenKind::StarAssign,
                TokenKind::SlashAssign,
                TokenKind::PercentAssign,
                TokenKind::AndAssign,
                TokenKind::OrAssign,
                TokenKind::XorAssign,
                TokenKind::ShiftLeftAssign,
                TokenKind::ShiftRightAssign,
            ])
        {
            return lval;
        }

        // Otherwise, the prefix alone wasn't enough; rewind and parse as a full expression
        self.pos = save_pos;
        self.parse_expr_bp(0)
    }

    /// Pratt parser: parse expression with minimum binding power.
    /// §12.6 pattern (used by `matches` / `case … matches`). Parse-accept only
    /// — consumes the pattern structure; bindings/semantics aren't modelled.
    ///   pattern ::= `.` ident | `.*` | `tagged` ident [pattern]
    ///             | `'{` pattern {, [name:] pattern} `}` | expression
    /// §12.6 pattern. Returns the parsed structure so `case … matches` can
    /// actually test it at run time (it used to be consumed and discarded,
    /// which left every pattern item unmatchable).
    pub(super) fn parse_pattern(&mut self) -> crate::ast::stmt::Pattern {
        use crate::ast::stmt::Pattern;
        if self.eat(TokenKind::KwTagged).is_some() {
            let tag = self.parse_identifier();
            // Optional member sub-pattern (struct, nested tagged, binding, or
            // constant expression like `tagged Num 42` / `tagged Val -5`).
            let inner = if self.can_start_tagged_pattern() {
                Some(Box::new(self.parse_pattern()))
            } else {
                None
            };
            Pattern::Tagged { tag, inner }
        } else if self.eat(TokenKind::Dot).is_some() {
            // `.field` binding or `.*` wildcard. `.name` introduces a pattern
            // variable (§12.6) visible in the matched statement — record it so
            // the enclosing if/case can declare it.
            if self.eat(TokenKind::Star).is_some() {
                Pattern::Wildcard
            } else {
                let id = self.parse_identifier();
                self.pending_pattern_bindings.push(id.clone());
                Pattern::Binding(id)
            }
        } else if self.at(TokenKind::LParen) && self.lparen_starts_pattern() {
            // §12.6: `( pattern )` — unwrap nested pattern parens when the
            // parenthesized form is a pattern (`tagged ...`, `.x`, `.*`, `'{...}`).
            self.bump();
            let p = self.parse_pattern();
            self.expect(TokenKind::RParen);
            p
        } else if self.eat(TokenKind::ApostropheLBrace).is_some() {
            let mut members = Vec::new();
            loop {
                if self.at(TokenKind::RBrace) || self.at(TokenKind::Eof) {
                    break;
                }
                // optional `name:` member tag
                let name = if (self.at(TokenKind::Identifier)
                    || self.at(TokenKind::EscapedIdentifier))
                    && self.peek_kind() == TokenKind::Colon
                {
                    let id = self.parse_identifier();
                    self.bump(); // :
                    Some(id)
                } else {
                    None
                };
                members.push((name, self.parse_pattern()));
                if self.eat(TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect(TokenKind::RBrace);
            Pattern::Struct(members)
        } else {
            // Constant-expression pattern.
            Pattern::Expr(self.parse_expr_bp(26))
        }
    }

    /// Parse a bracketed value range for set membership (§11.4.13).
    fn parse_inside_range(&mut self, start: u32) -> Expression {
        let (lo, hi) = self.parse_value_range_bounds(start);
        Expression::new(
            ExprKind::Range(Box::new(lo), Box::new(hi)),
            self.span_from(start),
        )
    }

    /// The bounds of a bracketed `value_range` (A.6.7): `[lo : hi]`, or in
    /// 1800-2023 a tolerance range `[A +/- B]` / `[A +%- B]` (§11.4.13).
    pub(super) fn parse_value_range_bounds(&mut self, start: u32) -> (Expression, Expression) {
        // Plain ranges use the full expression grammar in both language modes.
        let tolerance_enabled = crate::is_sv2023() && self.range_has_tolerance();
        self.expect(TokenKind::LBracket);
        // Parse the lower/centre expression with a binding
        // power that excludes `+`/`-`/`%`, so `+/-` and `+%-`
        // tokens stay available for tolerance detection.
        // Simple operands or parenthesised expressions
        // remain supported.
        let center = if tolerance_enabled {
            let mut center = self.parse_expr_bp(31);
            // A bare `+`/`-` here (not the start of a
            // `+/-`/`+%-` tolerance marker) means the
            // lower/centre bound is itself an additive
            // expression, e.g. `[A+B:C]` — fold it into
            // `center` instead of leaving it for the
            // tolerance check below to misparse.
            loop {
                if self.tolerance_separator_at(0).is_some() {
                    break;
                }
                let op = if self.at(TokenKind::Plus) {
                    BinaryOp::Add
                } else if self.at(TokenKind::Minus) {
                    BinaryOp::Sub
                } else {
                    break;
                };
                self.bump();
                let rhs = self.parse_expr_bp(30);
                center = Expression::new(
                    ExprKind::Binary {
                        op,
                        left: Box::new(center),
                        right: Box::new(rhs),
                    },
                    self.span_from(start),
                );
            }
            center
        } else {
            self.parse_expression()
        };
        // IEEE 1800-2023 §11.4.13: tolerance ranges `[A +/- B]` (absolute)
        // and `[A +%- B]` (relative, `A*B/100.0`). `+/-` and `+%-` lex as
        // three separate tokens (Plus, Slash|Percent, Minus); we detect the
        // triple.
        let separator = tolerance_enabled
            .then(|| self.tolerance_separator_at(0))
            .flatten();
        let (lo, hi) = if let Some(separator) = separator {
            self.bump();
            self.bump();
            self.bump();
            let delta = self.parse_expression();
            self.expect(TokenKind::RBracket);
            // The tolerance is converted to the type of `A` (truncated from
            // real to integral) and the bounds are ordered, so both depend on
            // the operand types: evaluation computes them.
            let relative = separator == TokenKind::Percent;
            let bound = |upper: bool, span| {
                let mode = 2 * u8::from(relative) + u8::from(upper);
                Expression::new(
                    ExprKind::SystemCall(Box::new(SystemCallData {
                        name: crate::ast::expr::TOLERANCE_BOUND_FN.to_string(),
                        args: vec![
                            center.clone(),
                            delta.clone(),
                            Expression::new(
                                ExprKind::Number(Box::new(NumberLiteral::Integer {
                                    signed: false,
                                    size: None,
                                    base: NumberBase::Decimal,
                                    value: mode.to_string().into(),
                                    cached_val: crate::ast::cache::LiteralCache::new(None),
                                })),
                                span,
                            ),
                        ],
                    })),
                    span,
                )
            };
            let span = self.span_from(start);
            (bound(false, span), bound(true, span))
        } else {
            self.expect(TokenKind::Colon);
            let hi = self.parse_expression();
            self.expect(TokenKind::RBracket);
            (center, hi)
        };
        (lo, hi)
    }

    fn tolerance_separator_at(&self, offset: usize) -> Option<TokenKind> {
        match (
            self.peek_kind_n(offset),
            self.peek_kind_n(offset + 1),
            self.peek_kind_n(offset + 2),
        ) {
            (
                TokenKind::Plus,
                separator @ (TokenKind::Slash | TokenKind::Percent),
                TokenKind::Minus,
            ) => {
                // The three pieces must form one token in the source.
                let start = self.pos + offset;
                let plus = self.tokens.span_at(start);
                let middle = self.tokens.span_at(start + 1);
                let minus = self.tokens.span_at(start + 2);
                (plus.end == middle.start && middle.end == minus.start).then_some(separator)
            }
            _ => None,
        }
    }

    pub(super) fn parse_case_inside_range(&mut self) -> Expression {
        // §12.5.4 uses the same value ranges as the inside operator.
        self.parse_inside_range(self.current_span().start)
    }

    pub(super) fn range_has_tolerance(&self) -> bool {
        let mut depth = 0;
        for (index, token) in self.tokens.iter_from(self.pos + 1).enumerate() {
            match token.kind {
                TokenKind::LParen
                | TokenKind::LBracket
                | TokenKind::LBrace
                | TokenKind::ApostropheLBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                }
                TokenKind::Colon if depth == 0 => break,
                TokenKind::Plus
                    if depth == 0 && self.tolerance_separator_at(index + 1).is_some() =>
                {
                    return true;
                }
                TokenKind::Semicolon | TokenKind::Eof => break,
                _ => {}
            }
        }
        false
    }

    pub(super) fn parse_expr_bp(&mut self, min_bp: u8) -> Expression {
        self.parse_expr_bp_ctx(min_bp, false)
    }

    /// Head of a §18.5.3 constraint expression: `expression -> constraint_set`.
    /// `->` is not an operator at that position, so the top-level chain stops
    /// before it and `parse_constraint_item` sees the token. Parentheses and
    /// argument lists restart through `parse_expr_bp`, where `->` is an
    /// ordinary operator again, so `a -> (b -> c)` still parses.
    pub(super) fn parse_constraint_left_expr(&mut self) -> Expression {
        self.parse_expr_bp_ctx(0, true)
    }

    fn parse_expr_bp_ctx(&mut self, min_bp: u8, no_arrow: bool) -> Expression {
        let start = self.current_span().start;
        let mut lhs = self.parse_prefix();

        loop {
            // §12.6: `expr matches pattern` — a boolean conditional-pattern
            // match. Binding power 25 (like relational). Parse-accept: consume
            // the pattern and yield a placeholder boolean (the match semantics
            // are not modelled).
            if self.at(TokenKind::KwMatches) {
                if 25 < min_bp {
                    break;
                }
                self.bump();
                let pattern = self.parse_pattern();
                lhs = Expression::new(
                    ExprKind::Matches {
                        expr: Box::new(lhs),
                        pattern: Box::new(pattern),
                    },
                    self.span_from(start),
                );
                continue;
            }
            // inside operator: expr inside { range_list }
            // Binding power 25 (same as relational)
            if self.at(TokenKind::KwInside) {
                if 25 < min_bp {
                    break;
                }
                self.bump();
                self.expect(TokenKind::LBrace);
                let mut ranges = Vec::new();
                loop {
                    if self.at(TokenKind::RBrace) || self.at(TokenKind::Eof) {
                        break;
                    }
                    if self.at(TokenKind::LBracket) {
                        ranges.push(self.parse_inside_range(start));
                    } else {
                        ranges.push(self.parse_expression());
                    }
                    if self.eat(TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::RBrace);
                lhs = Expression::new(
                    ExprKind::Inside(Box::new(InsideData {
                        expr: Box::new(lhs),
                        ranges,
                    })),
                    self.span_from(start),
                );
                continue;
            }

            // A.2.10 `expression_or_dist ::= expression [dist { dist_list }]`
            // as a sequence operand. §16.14.2: an assertion checks the
            // operand as `inside` the listed values, so the weights are
            // dropped. Like a repetition it takes the whole expression
            // before it, and a repetition may follow it.
            if self.in_sva_seq && self.at(TokenKind::KwDist) {
                if REPETITION_BP < min_bp {
                    break;
                }
                self.bump();
                let (values, _weights) = self.parse_dist_body();
                let ranges = values
                    .into_iter()
                    .map(|value| match value {
                        crate::ast::decl::ConstraintRange::Value(e) => e,
                        crate::ast::decl::ConstraintRange::Range { lo, hi } => {
                            let span = lo.span;
                            Expression::new(ExprKind::Range(Box::new(lo), Box::new(hi)), span)
                        }
                    })
                    .collect();
                lhs = Expression::new(
                    ExprKind::Inside(Box::new(InsideData {
                        expr: Box::new(lhs),
                        ranges,
                    })),
                    self.span_from(start),
                );
                continue;
            }

            // Check for postfix: ++ --
            if self.at(TokenKind::Increment) || self.at(TokenKind::Decrement) {
                let op = if self.at(TokenKind::Increment) {
                    UnaryOp::PostIncr
                } else {
                    UnaryOp::PostDecr
                };
                let (l_bp, _) = postfix_bp();
                if l_bp < min_bp {
                    break;
                }
                self.bump();
                lhs = Expression::new(
                    ExprKind::Unary {
                        op,
                        operand: Box::new(lhs),
                    },
                    self.span_from(start),
                );
                continue;
            }

            // §16.12.8: `p implies q` holds when `p` does not hold or `q`
            // does, both evaluated from the same tick. Kept as the marker
            // `$sva_implies(p, q)`: as `(not p) or q` its attempt would be
            // nonvacuous when `p` fails, where §16.14.8 (z) makes it
            // vacuous, and an `x` antecedent would fail it. Right
            // associative, at the `until` level of Table 16-3.
            if self.in_sva_seq && self.at(TokenKind::KwImplies) {
                if min_bp > 2 {
                    break;
                }
                self.bump();
                let rhs = self.parse_expr_bp_ctx(2, no_arrow);
                let span = self.span_from(start);
                lhs = Self::sva_marker("$sva_implies", vec![lhs, rhs], span);
                continue;
            }

            // §16.12.9 / Table 16-3: the RHS is a right-associated
            // property. Keep a marker to retain its vacuous outcome.
            if self.in_sva_seq
                && matches!(
                    self.current_kind(),
                    TokenKind::HashMinusHash | TokenKind::HashEqualHash
                )
            {
                if min_bp > 1 {
                    break;
                }
                let name = if self.at(TokenKind::HashMinusHash) {
                    "$sva_follow_overlap"
                } else {
                    "$sva_follow_nonoverlap"
                };
                self.bump();
                let rhs = self.parse_expr_bp(1);
                lhs = Self::sva_marker(name, vec![lhs, rhs], self.span_from(start));
                continue;
            }

            // §12.6.2 / §12.6.3: `cond_predicate` clause separator `&&&`.
            // Left-associative, looser than `||` (13, 14) and tighter than `?:`
            // (3, 1) and `##` (6, 7), so `a || b &&& c matches p ? d : e`
            // groups as `((a || b) &&& (c matches p)) ? d : e`. Adjacent-span
            // check keeps `a && &b` as `LogAnd` + unary reduction `BitAnd`.
            if self.at_cond_and() {
                if 11 < min_bp {
                    break;
                }
                self.bump(); // &&
                self.bump(); // &
                let rhs = self.parse_expr_bp_ctx(12, no_arrow);
                lhs = Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::CondAnd,
                        left: Box::new(lhs),
                        right: Box::new(rhs),
                    },
                    self.span_from(start),
                );
                continue;
            }

            // Binary/ternary operators
            if let Some((op, l_bp, r_bp)) = self.infix_bp(no_arrow) {
                if l_bp < min_bp {
                    break;
                }
                let until_with = matches!(
                    self.current_kind(),
                    TokenKind::KwUntil_with | TokenKind::KwS_until_with
                );
                self.bump();

                // Ternary operator
                if op == BinaryOp::Add && self.at(TokenKind::Colon) {
                    // This shouldn't happen here; ternary handled below
                }

                // LRM §16.8: infix `a ##N b` — the cycle count `N`
                // sits between the `##` token and the right operand.
                // Parse the count, the operand, and synthesise
                // `Binary{HashHash, a, Binary{HashHash, N, b}}` so the
                // SVA executor sees `a` then an N-cycle-delayed `b`.
                // `a ##[m:n] b` range form is collapsed to the lower
                // bound for now.
                if op == BinaryOp::HashHash {
                    // `##N` or a cycle-delay range `##[m:n]` / `##[m:$]` /
                    // `##[*]` / `##[+]` (§16.9.2), kept as `Range(lo, hi)`.
                    let count_expr = if self.at(TokenKind::LBracket) {
                        self.parse_sva_delay_range(start)
                    } else {
                        self.parse_sva_delay_count()
                    };
                    let rhs = self.parse_expr_bp_ctx(r_bp, no_arrow);
                    let delayed = Expression::new(
                        ExprKind::Binary {
                            op: BinaryOp::HashHash,
                            left: Box::new(count_expr),
                            right: Box::new(rhs),
                        },
                        self.span_from(start),
                    );
                    lhs = Expression::new(
                        ExprKind::Binary {
                            op: BinaryOp::SeqAnd,
                            left: Box::new(lhs),
                            right: Box::new(delayed),
                        },
                        self.span_from(start),
                    );
                    continue;
                }

                let mut rhs = self.parse_expr_bp_ctx(r_bp, no_arrow);
                // §16.12.12: `p until_with q` is `p until (p and q)` (and
                // `s_until_with` likewise from `s_until`): `p` must also hold
                // in the cycle `q` does. Boolean operands keep a Boolean
                // `&&`; a temporal one takes the property `and`.
                if until_with {
                    let and = if Self::sva_temporal_ast(&lhs) || Self::sva_temporal_ast(&rhs) {
                        BinaryOp::SvaAnd
                    } else {
                        BinaryOp::LogAnd
                    };
                    rhs = Expression::new(
                        ExprKind::Binary {
                            op: and,
                            left: Box::new(lhs.clone()),
                            right: Box::new(rhs),
                        },
                        self.span_from(start),
                    );
                }
                lhs = Expression::new(
                    ExprKind::Binary {
                        op,
                        left: Box::new(lhs),
                        right: Box::new(rhs),
                    },
                    self.span_from(start),
                );
                continue;
            }

            // §10.9 typed assignment pattern after a scoped type:
            // `pkg::type_t'{...}` (the bare `type_t'{...}` form is folded in
            // the primary). Only a scoped NAME can be a type: `f(x)'{...}`
            // or `a[0]'{...}` stays an error, as for scoped casts.
            if self.at(TokenKind::ApostropheLBrace)
                && (Self::scoped_name_expr(&lhs) || Self::is_type_op_expr(&lhs))
            {
                self.bump();
                let items = self.parse_assignment_pattern_items();
                self.expect(TokenKind::RBrace);
                lhs = Self::typed_pattern(&lhs, items, self.span_from(start));
                continue;
            }

            // Ternary: ? :
            if self.at(TokenKind::Question) {
                let (l_bp, _) = self.sva_expr_bp(ternary_bp());
                if l_bp < min_bp {
                    break;
                }
                self.bump();
                let then_expr = self.parse_expr_bp(0);
                self.expect(TokenKind::Colon);
                let else_expr = self.parse_expr_bp_ctx(l_bp, no_arrow);
                lhs = Expression::new(
                    ExprKind::Conditional {
                        condition: Box::new(lhs),
                        then_expr: Box::new(then_expr),
                        else_expr: Box::new(else_expr),
                    },
                    self.span_from(start),
                );
                continue;
            }

            // Member access: .ident, a keyword member (arr.and,
            // arr.unique), or a legacy-named member (u.int).
            if self.at(TokenKind::Dot) {
                self.diagnose_class_new_receiver(&lhs);
                self.bump();
                let member = self.parse_binding_name();
                // Method call: .method(args)
                if self.at(TokenKind::LParen) {
                    let member_expr = Expression::new(
                        ExprKind::MemberAccess(Box::new(MemberAccessData {
                            expr: Box::new(lhs),
                            member,
                            scoped: false,
                        })),
                        self.span_from(start),
                    );
                    let args = self.parse_call_args();
                    let mut call_expr = Expression::new(
                        ExprKind::Call(Box::new(CallData {
                            func: Box::new(member_expr),
                            args,
                        })),
                        self.span_from(start),
                    );
                    if self.eat(TokenKind::KwWith).is_some() {
                        if is_randomize_receiver(&call_expr) {
                            call_expr = self.parse_randomize_with(call_expr, start);
                        } else {
                            if self.at(TokenKind::LParen) {
                                self.expect(TokenKind::LParen);
                                let filter = self.parse_expression();
                                self.expect(TokenKind::RParen);
                                call_expr = Expression::new(
                                    ExprKind::WithClause {
                                        expr: Box::new(call_expr),
                                        filter: Box::new(filter),
                                    },
                                    self.span_from(start),
                                );
                            }
                            // Inline constraint block `with { ... }` (randomize-with).
                            // Parse it into ConstraintItems so the simulator's
                            // `solve_forced` honours each. The earlier brace-skip
                            // dropped these entirely — every
                            // `obj.randomize() with { ... }` was silently
                            // unconstrained.
                            if self.eat(TokenKind::LBrace).is_some() {
                                let mut constraints = Vec::new();
                                while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
                                    constraints
                                        .push(self.parse_constraint_item(ConstraintPos::BlockItem));
                                }
                                self.expect(TokenKind::RBrace);
                                call_expr = Expression::new(
                                    ExprKind::RandomizeWith(Box::new(RandomizeWithData {
                                        call: Box::new(call_expr),
                                        constraints,
                                    })),
                                    self.span_from(start),
                                );
                            }
                        }
                    }
                    lhs = call_expr;
                } else {
                    lhs = Expression::new(
                        ExprKind::MemberAccess(Box::new(MemberAccessData {
                            expr: Box::new(lhs),
                            member,
                            scoped: false,
                        })),
                        self.span_from(start),
                    );
                }
                continue;
            }

            // Scope resolution: :: (e.g. pkg::name, class::static_member)
            if self.at(TokenKind::DoubleColon) {
                self.bump();
                // §8.8: `Class::new` typed-constructor reference.
                let member = if self.at(TokenKind::KwNew) {
                    let tok = self.bump();
                    self.diagnose_constructor_argument(self.token_span(tok));
                    crate::ast::Identifier {
                        name: "new".to_string(),
                        span: self.token_span(tok),
                    }
                } else {
                    self.parse_identifier()
                };
                // §8.25: parameterized-class specialization in a scoped chain —
                // `pkg::Class#(params)::method` (UVM's
                // `uvm_pkg::uvm_config_db#(virtual if)::get/set`). The bare
                // primary consumes a trailing `#(...)`, but after a `::` it must
                // be consumed here too. Capture the canonical param-list text so
                // a `Specialization` node can key per-specialization statics
                // (PURE_SV_LRM); the simulator treats it as `base` otherwise.
                let mut member_expr = Expression::new(
                    ExprKind::MemberAccess(Box::new(MemberAccessData {
                        expr: Box::new(lhs),
                        member,
                        scoped: true,
                    })),
                    self.span_from(start),
                );
                if self.at(TokenKind::Hash) && self.peek_kind() == TokenKind::LParen {
                    let text = self.parse_hash_param_text();
                    member_expr = Expression::new(
                        ExprKind::Specialization(Box::new(SpecializationData {
                            base: Box::new(member_expr),
                            type_args_text: text,
                        })),
                        self.span_from(start),
                    );
                }
                lhs = member_expr;
                continue;
            }

            // Function call: (args)
            if self.at(TokenKind::LParen) {
                let args = self.parse_call_args();
                let mut call_expr = Expression::new(
                    ExprKind::Call(Box::new(CallData {
                        func: Box::new(lhs),
                        args,
                    })),
                    self.span_from(start),
                );
                if self.eat(TokenKind::KwWith).is_some() {
                    if self.at(TokenKind::LParen) {
                        self.expect(TokenKind::LParen);
                        let filter = self.parse_expression();
                        self.expect(TokenKind::RParen);
                        call_expr = Expression::new(
                            ExprKind::WithClause {
                                expr: Box::new(call_expr),
                                filter: Box::new(filter),
                            },
                            self.span_from(start),
                        );
                    }
                    // Inline constraint block `with { ... }` (randomize-with).
                    // Parse it into constraint items so the simulator can honor
                    // it (instruction selection relies on `inside` here).
                    if self.eat(TokenKind::LBrace).is_some() {
                        let mut constraints = Vec::new();
                        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
                            constraints.push(self.parse_constraint_item(ConstraintPos::BlockItem));
                        }
                        self.expect(TokenKind::RBrace);
                        call_expr = Expression::new(
                            ExprKind::RandomizeWith(Box::new(RandomizeWithData {
                                call: Box::new(call_expr),
                                constraints,
                            })),
                            self.span_from(start),
                        );
                    }
                }
                lhs = call_expr;
                continue;
            }

            // Index/range select: [expr] or [expr:expr] or [expr+:expr] or new[size]
            if self.at(TokenKind::LBracket) {
                // §16.9.2 / A.2.10 sequence repetition after a sequence
                // operand: `[*n:m]` (consecutive), `[=n:m]` (non-consecutive),
                // `[->n:m]` (goto), `[*]` (`[*0:$]`) and `[+]` (`[*1:$]`). The
                // leading `*`/`=`/`->` can't begin an index expression, and
                // `+` can only when an operand follows it, so this is
                // unambiguous. Kept as `$sva_rep_<kind>(operand, lo, hi)`; a
                // lone `[*n]` is `n:n`.
                let rep = match self.peek_kind() {
                    TokenKind::Star => Some("$sva_rep_consec"),
                    TokenKind::Assign => Some("$sva_rep_noncon"),
                    TokenKind::Arrow => Some("$sva_rep_goto"),
                    TokenKind::Plus if self.peek_kind_n(2) == TokenKind::RBracket => {
                        Some("$sva_rep_consec")
                    }
                    _ => None,
                };
                if let Some(kind) = rep {
                    // `sequence_expr ::= expression_or_dist [boolean_abbrev]`:
                    // the suffix applies to the whole expression before it,
                    // so `a == b [*2]` is `(a == b) [*2]`. It binds looser
                    // than every expression operator (13 and above) and
                    // tighter than `##` (right binding power 7), so
                    // `p ##1 q [*2]` still repeats `q` alone.
                    if REPETITION_BP < min_bp {
                        break;
                    }
                    self.bump(); // [
                    if !self.at(TokenKind::Plus) {
                        self.bump(); // * = ->
                    }
                    let mk_num = |this: &Self, v: &str| {
                        Expression::new(
                            ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::Integer {
                                size: None,
                                signed: false,
                                base: crate::ast::expr::NumberBase::Decimal,
                                value: v.to_string(),
                                cached_val: crate::ast::cache::LiteralCache::new(None),
                            })),
                            this.span_from(start),
                        )
                    };
                    let (lo, hi) = if self.at(TokenKind::RBracket) {
                        (
                            mk_num(self, "0"),
                            Expression::new(ExprKind::Dollar, self.span_from(start)),
                        )
                    } else if self.at(TokenKind::Plus) {
                        self.bump();
                        (
                            mk_num(self, "1"),
                            Expression::new(ExprKind::Dollar, self.span_from(start)),
                        )
                    } else {
                        let lo = self.parse_expr_bp(0);
                        let hi = if self.eat(TokenKind::Colon).is_some() {
                            self.parse_expr_bp(0)
                        } else {
                            lo.clone()
                        };
                        (lo, hi)
                    };
                    while !self.at(TokenKind::RBracket) && !self.at(TokenKind::Eof) {
                        self.bump();
                    }
                    let _ = self.eat(TokenKind::RBracket);
                    lhs = Self::sva_marker(kind, vec![lhs, lo, hi], self.span_from(start));
                    continue;
                }
                self.bump(); // [
                let idx = self.parse_expression();

                // Special case: new[size] for dynamic arrays
                let is_new = if let ExprKind::Ident(ref hier) = lhs.kind {
                    hier.path.len() == 1 && hier.path[0].name.name == "new"
                } else {
                    false
                };

                if is_new {
                    self.expect(TokenKind::RBracket);
                    lhs = Expression::new(
                        ExprKind::Call(Box::new(CallData {
                            func: Box::new(lhs),
                            args: vec![idx],
                        })),
                        self.span_from(start),
                    );
                } else if self.eat(TokenKind::Colon).is_some() {
                    let right = self.parse_expression();
                    self.expect(TokenKind::RBracket);
                    lhs = Expression::new(
                        ExprKind::RangeSelect(Box::new(RangeSelectData {
                            expr: Box::new(lhs),
                            kind: RangeKind::Constant,
                            left: Box::new(idx),
                            right: Box::new(right),
                        })),
                        self.span_from(start),
                    );
                } else if self.eat(TokenKind::PlusColon).is_some() {
                    let width = self.parse_expression();
                    self.expect(TokenKind::RBracket);
                    lhs = Expression::new(
                        ExprKind::RangeSelect(Box::new(RangeSelectData {
                            expr: Box::new(lhs),
                            kind: RangeKind::IndexedUp,
                            left: Box::new(idx),
                            right: Box::new(width),
                        })),
                        self.span_from(start),
                    );
                } else if self.eat(TokenKind::MinusColon).is_some() {
                    let width = self.parse_expression();
                    self.expect(TokenKind::RBracket);
                    lhs = Expression::new(
                        ExprKind::RangeSelect(Box::new(RangeSelectData {
                            expr: Box::new(lhs),
                            kind: RangeKind::IndexedDown,
                            left: Box::new(idx),
                            right: Box::new(width),
                        })),
                        self.span_from(start),
                    );
                } else {
                    self.expect(TokenKind::RBracket);
                    lhs = Expression::new(
                        ExprKind::Index {
                            expr: Box::new(lhs),
                            index: Box::new(idx),
                        },
                        self.span_from(start),
                    );
                }
                continue;
            }

            // with clause: `expr with ( filter_expr )` (array methods), or the
            // §11.4.14 stream-expression form `expr with [ array_range ]`
            // (`<<8{ data with [0 +: len] }`). The bracketed range selects a
            // slice of the operand inside a streaming concatenation.
            // §11.4.14.4: `with [ array_range ]` selects a sub-range of a
            // one-dimensional unpacked operand inside a stream concatenation;
            // the selected elements are what stream (pack) or are written
            // (unpack). Keep the range in the AST by wrapping the operand in
            // the matching select node — `Index` for the single-item `[e]`
            // form, `RangeSelect` for `[lo:hi]`, `[lo+:w]`, `[lo-:w]` — so
            // the runtime can enumerate just those elements.
            if self.at(TokenKind::KwWith) && self.peek_kind() == TokenKind::LBracket {
                self.bump(); // with
                self.bump(); // [
                let lo = self.parse_expression();
                if self.at(TokenKind::Colon)
                    || self.at(TokenKind::PlusColon)
                    || self.at(TokenKind::MinusColon)
                {
                    let kind = if self.at(TokenKind::Colon) {
                        self.bump();
                        RangeKind::Constant
                    } else if self.at(TokenKind::PlusColon) {
                        self.bump();
                        RangeKind::IndexedUp
                    } else {
                        self.bump();
                        RangeKind::IndexedDown
                    };
                    let hi = self.parse_expression();
                    self.expect(TokenKind::RBracket);
                    lhs = Expression::new(
                        ExprKind::RangeSelect(Box::new(RangeSelectData {
                            expr: Box::new(lhs),
                            kind,
                            left: Box::new(lo),
                            right: Box::new(hi),
                        })),
                        self.span_from(start),
                    );
                } else {
                    self.expect(TokenKind::RBracket);
                    lhs = Expression::new(
                        ExprKind::Index {
                            expr: Box::new(lhs),
                            index: Box::new(lo),
                        },
                        self.span_from(start),
                    );
                }
                continue;
            }
            if self.eat(TokenKind::KwWith).is_some() {
                if is_randomize_receiver(&lhs) {
                    lhs = self.parse_randomize_with(lhs, start);
                } else {
                    self.expect(TokenKind::LParen);
                    let filter = self.parse_expression();
                    self.expect(TokenKind::RParen);
                    lhs = Expression::new(
                        ExprKind::WithClause {
                            expr: Box::new(lhs),
                            filter: Box::new(filter),
                        },
                        self.span_from(start),
                    );
                }
                continue;
            }

            // Sized / type cast postfix: <expr>'(value)
            // Covers (expr)'(value), pkg::type'(value), id'(value), array_select'(value), etc.
            // Treated as pass-through (cast is a width/type hint at parse time).
            if self.current_text() == "'" && self.peek_kind() == TokenKind::LParen {
                self.bump(); // skip '
                self.bump(); // skip (
                let inner = self.parse_expression();
                self.expect(TokenKind::RParen);
                // §6.24.1: a LITERAL casting size (`4'(x)`) resizes the
                // operand — lower it to an internal resize call so the width
                // survives (it was dropped, so `4'(8'hAB)` kept all 8 bits).
                // Non-literal casting types (pkg::type'(v), id'(v)) stay a
                // pass-through width/type hint as before.
                // §6.24 casting_type includes a constant_primary, so the
                // size may be parenthesized: `(9)'(x)`, `(WIDTH)'(x)`.
                // The parens are only grouping. Peel them before classifying
                // or the cast is dropped and `(9)'(cnt) + step` adds at the
                // operand's width.
                while let ExprKind::Paren(peeled) = lhs.kind {
                    lhs = *peeled;
                }
                // Any other constant expression sizes the cast too:
                // `(W+1)'(x)`, `$clog2(N)'(x)`, `(N > 4 ? 8 : 4)'(x)`.
                if Self::is_type_op_expr(&lhs) {
                    // §6.23 / §6.24.1: `type(T)'(v)` is a TYPE cast to the
                    // operand expression's/type-argument's declared type, NOT
                    // a size cast. Resolve the type-op's operand to its width
                    // at runtime (`$__xz_type_cast` below) rather than folding
                    // `$__xz_type_op` to 0 bits (`type(6'd5)'(8'hd5)` truncated
                    // to 0 bits gave 1 instead of 8'hd5 narrowed to 6 bits).
                    // A literal already carries its complete type. Keep the
                    // operator around expressions so their type is inferred.
                    let ty = match &lhs.kind {
                        ExprKind::SystemCall(call)
                            if matches!(call.args[0].kind, ExprKind::TypeLiteral(_)) =>
                        {
                            call.args[0].clone()
                        }
                        _ => lhs,
                    };
                    lhs = Expression::new(
                        ExprKind::SystemCall(Box::new(SystemCallData {
                            name: "$__xz_type_cast".to_string(),
                            args: vec![ty, inner],
                        })),
                        self.span_from(start),
                    );
                } else if matches!(
                    lhs.kind,
                    ExprKind::Number(_)
                        | ExprKind::Binary { .. }
                        | ExprKind::Unary { .. }
                        | ExprKind::Conditional { .. }
                        | ExprKind::SystemCall(_)
                        | ExprKind::Call(_)
                ) {
                    lhs = Expression::new(
                        ExprKind::SystemCall(Box::new(SystemCallData {
                            name: "$__xz_size_cast".to_string(),
                            args: vec![lhs, inner],
                        })),
                        self.span_from(start),
                    );
                } else if matches!(lhs.kind, ExprKind::TypeLiteral(_)) {
                    // §6.24.1 TYPE cast `int'(2.7)` / `real'(3)` — it CONVERTS
                    // (a real to int rounds; an int to real widens). It used
                    // to be a pass-through, so the operand kept its own type
                    // and only an assignment to a typed target coerced it.
                    lhs = Expression::new(
                        ExprKind::SystemCall(Box::new(SystemCallData {
                            name: "$__xz_type_cast".to_string(),
                            args: vec![lhs, inner],
                        })),
                        self.span_from(start),
                    );
                } else if Self::scoped_name_expr(&lhs) {
                    // §6.24.1: `id'(v)` where `id` is a bare identifier is either
                    // a TYPE cast (id is a typedef) or a SIZE cast (id is a
                    // constant/parameter). The two are indistinguishable without
                    // the type/parameter tables, so defer to the simulator via a
                    // named-cast intrinsic that carries the identifier. Formerly
                    // this dropped the cast entirely (`size1'(x)` kept x's width,
                    // `my_t'(x)` skipped the conversion). A package-scoped name
                    // (`pkg::my_t'(v)`, parsed as a member access) is carried the
                    // same way; it was dropped too. A `::`-CHAINED scope
                    // (`pkg::cls::my_t'(v)`, §8.23) parses as nested member
                    // accesses and is carried identically — it used to fall
                    // through to the plain-paren branch below, silently
                    // dropping the cast.
                    lhs = Expression::new(
                        ExprKind::SystemCall(Box::new(SystemCallData {
                            name: "$__xz_named_cast".to_string(),
                            args: vec![lhs, inner],
                        })),
                        self.span_from(start),
                    );
                } else {
                    lhs = Expression::new(ExprKind::Paren(Box::new(inner)), self.span_from(start));
                }
                continue;
            }

            // §10.9 TYPED assignment pattern with a SCOPED type
            // (`pkg::cfg_t'{XLEN: 64, ...}`). The bare-name form is handled
            // in the primary; the scoped name only exists here, as a member
            // access chain.
            if self.at(TokenKind::ApostropheLBrace)
                && ((matches!(lhs.kind, ExprKind::MemberAccess(_))
                    && Self::scoped_name_expr(&lhs))
                    || Self::is_type_op_expr(&lhs))
            {
                self.bump();
                let items = self.parse_assignment_pattern_items();
                self.expect(TokenKind::RBrace);
                lhs = Self::typed_pattern(&lhs, items, self.span_from(start));
                continue;
            }

            break;
        }

        lhs
    }

    /// Whether `e` spells a bare scoped NAME — a plain identifier or a
    /// `.`/`::` chain of member accesses rooted at one (`pkg`,
    /// `pkg::cls`, `pkg::cls::type`), with no calls or selects. The shape
    /// a named type cast (`pkg::cls::type'(v)`, IEEE 1800-2017 §6.24.1)
    /// lowers onto so the simulator can resolve it against the typedef
    /// tables.
    fn scoped_name_expr(e: &Expression) -> bool {
        match &e.kind {
            ExprKind::Ident(h) => h.path.len() == 1 && h.path[0].selects.is_empty(),
            ExprKind::MemberAccess(bx_member_access) => { let expr = &bx_member_access.expr; Self::scoped_name_expr(expr) },
            ExprKind::Specialization(bx_specialization) => { let base = &bx_specialization.base; Self::scoped_name_expr(base) },
            _ => false,
        }
    }

    fn is_type_op_expr(e: &Expression) -> bool {
        matches!(
            &e.kind,
            ExprKind::SystemCall(__d)
                if __d.name.as_str() == "$__xz_type_op" && __d.args.len() == 1
        )
    }

    /// §10.9: `T'{...}` with `ty_expr` the scoped name `T` or `type(...)`.
    /// The pattern keeps `T` as its type (a `TypedPattern`); a name that is
    /// not a pure scoped name or type operator leaves the plain pattern.
    fn typed_pattern(
        ty_expr: &Expression,
        items: Vec<crate::ast::expr::AssignmentPatternItem>,
        span: crate::ast::Span,
    ) -> Expression {
        use crate::ast::types::{DataType, TypeName, TypeScope};
        let pattern = Expression::new(ExprKind::AssignmentPattern(items), span);
        if let ExprKind::SystemCall(__d) = &ty_expr.kind
            && __d.name.as_str() == "$__xz_type_op"
            && __d.args.len() == 1
        {
            let ty = DataType::TypeReference {
                name: Box::new(TypeName {
                    scopes: Vec::new(),
                    name: crate::ast::Identifier {
                        name: "$__xz_type_op".to_string(),
                        span: ty_expr.span,
                    },
                    span: ty_expr.span,
                    bound: Default::default(),
                }),
                dimensions: Vec::new(),
                type_args: vec![__d.args[0].clone()],
                span: ty_expr.span,
            };
            return Expression::new(
                ExprKind::TypedPattern {
                    ty: Box::new(ty),
                    pattern: Box::new(pattern),
                },
                span,
            );
        }
        let mut links = Vec::new();
        let mut cur = ty_expr;
        loop {
            match &cur.kind {
                ExprKind::MemberAccess(bx_member_access1) => {let (expr, member) = (&bx_member_access1.expr, &bx_member_access1.member);
                    links.push(member.clone());
                    cur = expr;
                }
                ExprKind::Ident(h) if h.path.len() == 1 && h.path[0].selects.is_empty() => {
                    links.push(h.path[0].name.clone());
                    break;
                }
                _ => return pattern,
            }
        }
        links.reverse();
        let name = links.pop().expect("a scoped name has a leaf");
        let ty = DataType::TypeReference {
            name: Box::new(TypeName {
                scopes: links
                    .into_iter()
                    .map(|name| TypeScope {
                        name,
                        type_args: Vec::new(),
                    })
                    .collect(),
                name,
                span: ty_expr.span,
                bound: Default::default(),
            }),
            dimensions: Vec::new(),
            type_args: Vec::new(),
            span: ty_expr.span,
        };
        Expression::new(
            ExprKind::TypedPattern {
                ty: Box::new(ty),
                pattern: Box::new(pattern),
            },
            span,
        )
    }

    /// The `DataType` a cast keyword denotes (`int'(x)`, `byte'(x)`, …).
    fn cast_keyword_type(kw: TokenKind, span: crate::ast::Span) -> crate::ast::types::DataType {
        use crate::ast::types::{
            DataType, IntegerAtomType, IntegerVectorType, RealType, SimpleType,
        };
        let atom = |k| DataType::IntegerAtom {
            kind: k,
            signing: None,
            span,
        };
        let vec_ = |k| DataType::IntegerVector {
            kind: k,
            signing: None,
            dimensions: Vec::new(),
            span,
        };
        match kw {
            TokenKind::KwInt => atom(IntegerAtomType::Int),
            TokenKind::KwByte => atom(IntegerAtomType::Byte),
            TokenKind::KwShortint => atom(IntegerAtomType::ShortInt),
            TokenKind::KwLongint => atom(IntegerAtomType::LongInt),
            TokenKind::KwInteger => atom(IntegerAtomType::Integer),
            TokenKind::KwReal | TokenKind::KwRealtime => DataType::Real {
                kind: RealType::Real,
                span,
            },
            TokenKind::KwShortreal => DataType::Real {
                kind: RealType::ShortReal,
                span,
            },
            TokenKind::KwString => DataType::Simple {
                kind: SimpleType::String,
                span,
            },
            TokenKind::KwBit => vec_(IntegerVectorType::Bit),
            TokenKind::KwReg => vec_(IntegerVectorType::Reg),
            _ => vec_(IntegerVectorType::Logic),
        }
    }

    /// The marker call for a clocking argument (§16.9.3). One event without a
    /// guard is `(edge, clock)`; each of several, or one with a guard, is
    /// `(edge, clock, guard)`, the guard `null` where there is none.
    pub(super) fn clocking_argument(
        events: Vec<crate::ast::stmt::EventExpr>,
        span: crate::ast::Span,
    ) -> Expression {
        let plain = matches!(events.as_slice(), [e] if e.iff.is_none());
        let mut args = Vec::new();
        for event in events {
            let edge_code = match event.edge {
                Some(crate::ast::stmt::Edge::Posedge) => "1",
                Some(crate::ast::stmt::Edge::Negedge) => "2",
                Some(crate::ast::stmt::Edge::Edge) => "3",
                None => "0",
            };
            args.push(Self::sva_int(edge_code, span));
            args.push(event.expr);
            if !plain {
                args.push(
                    event
                        .iff
                        .unwrap_or_else(|| Expression::new(ExprKind::Null, span)),
                );
            }
        }
        Expression::new(
            ExprKind::SystemCall(Box::new(SystemCallData {
                name: "$__xz_clocking_arg".to_string(),
                args,
            })),
            span,
        )
    }

    /// Parse prefix / primary expression.
    pub(super) fn parse_prefix(&mut self) -> Expression {
        // One primary only: a parenthesized count (`##(f(1))`) parses as usual.
        let delay_count = std::mem::take(&mut self.sva_delay_count);
        let start = self.current_span().start;

        match self.current_kind() {
            // §16.13 multiclock sequence: a clocking-event prefix `@(event)` on
            // a (sub-)sequence operand — `… ##1 @(posedge clk1) out1`. Only in
            // an SVA sequence/property body; the operand becomes an
            // `SvaClocked` with that event, which reaches to the end of the
            // operand (§16.13.1).
            // §16.9.3 sampled-value function clocking argument:
            // `$rose(x, @(posedge clk))` — parse `@(edge sig)` into the
            // internal marker call `$__xz_clocking_arg(edge_code, sig)`
            // (0 = any change, 1 = posedge, 2 = negedge, 3 = edge) so the simulator
            // can key its sampled history on the explicit clock.
            TokenKind::At if !self.in_sva_seq => {
                self.bump(); // @
                let events = if self.at(TokenKind::LParen) {
                    self.parse_sva_clock_event()
                } else {
                    let ev_start = self.current_span().start;
                    // §9.4.2, §16.9.3: `@clk` without parentheses names the
                    // event, any change of it (#652). §16.9.4, §14.14:
                    // `@$global_clock` is the global clocking's event.
                    let expr = match self.current_kind() {
                        TokenKind::Identifier | TokenKind::EscapedIdentifier => {
                            let hier = self.parse_hierarchical_identifier();
                            Expression::new(
                                ExprKind::Ident(Box::new(hier)),
                                self.span_from(ev_start),
                            )
                        }
                        TokenKind::SystemIdentifier => self.parse_prefix(),
                        _ => Expression::new(ExprKind::Null, self.span_from(start)),
                    };
                    let span = self.span_from(ev_start);
                    self.resolve_global_clock_event(crate::ast::stmt::EventExpr {
                        edge: None,
                        expr,
                        iff: None,
                        span,
                    })
                };
                let span = self.span_from(start);
                return Self::clocking_argument(events, span);
            }
            TokenKind::At if self.in_sva_seq => {
                self.bump(); // @
                let events = if matches!(
                    self.current_kind(),
                    TokenKind::Identifier | TokenKind::EscapedIdentifier
                ) {
                    // §16.13.1, §9.4.2: `clocking_event ::= @ identifier`
                    // too: `a ##1 @e b` changes the clock to the event `e`.
                    // The name is the event, not the start of the operand.
                    let ev_start = self.current_span().start;
                    let hier = self.parse_hierarchical_identifier();
                    let span = self.span_from(ev_start);
                    vec![crate::ast::stmt::EventExpr {
                        edge: None,
                        expr: Expression::new(ExprKind::Ident(Box::new(hier)), span),
                        iff: None,
                        span,
                    }]
                } else {
                    self.parse_sva_clock_event()
                };
                let body = self.parse_expr_bp(0);
                Expression::new(
                    ExprKind::SvaClocked(Box::new(SvaClockedData {
                        events,
                        body: Box::new(body),
                    })),
                    self.span_from(start),
                )
            }
            // Unary operators
            TokenKind::Plus => {
                self.bump();
                let e = self.parse_expr_bp(prefix_bp());
                Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::Plus,
                        operand: Box::new(e),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::Minus => {
                self.bump();
                let e = self.parse_expr_bp(prefix_bp());
                Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::Minus,
                        operand: Box::new(e),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::LogNot => {
                self.bump();
                let e = self.parse_expr_bp(prefix_bp());
                Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::LogNot,
                        operand: Box::new(e),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::BitNot => {
                self.bump();
                let e = self.parse_expr_bp(prefix_bp());
                Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::BitNot,
                        operand: Box::new(e),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::BitAnd => {
                self.bump();
                let e = self.parse_expr_bp(prefix_bp());
                Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::BitAnd,
                        operand: Box::new(e),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::BitOr => {
                self.bump();
                let e = self.parse_expr_bp(prefix_bp());
                Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::BitOr,
                        operand: Box::new(e),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::BitXor => {
                self.bump();
                let e = self.parse_expr_bp(prefix_bp());
                Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::BitXor,
                        operand: Box::new(e),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::BitNand => {
                self.bump();
                let e = self.parse_expr_bp(prefix_bp());
                Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::BitNand,
                        operand: Box::new(e),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::BitNor => {
                self.bump();
                let e = self.parse_expr_bp(prefix_bp());
                Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::BitNor,
                        operand: Box::new(e),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::BitXnor => {
                self.bump();
                let e = self.parse_expr_bp(prefix_bp());
                Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::BitXnor,
                        operand: Box::new(e),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::Increment => {
                self.bump();
                let e = self.parse_expr_bp(prefix_bp());
                Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::PreIncr,
                        operand: Box::new(e),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::Decrement => {
                self.bump();
                let e = self.parse_expr_bp(prefix_bp());
                Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::PreDecr,
                        operand: Box::new(e),
                    },
                    self.span_from(start),
                )
            }

            // Parenthesized expression or mintypmax — also handles
            // assignment-as-expression like `(a = b)` or `(a += 1)`.
            TokenKind::LParen => {
                self.bump();
                let inner = self.parse_expression();
                let inner = self.parse_mintypmax_rest(inner);
                // §18.5.4 tolerated nonstandard form `( expr dist { ... } )`
                // inside a constraint (a reference simulator warns and
                // accepts). Capture the body for `parse_constraint_item`;
                // outside constraint context `dist` here stays an error.
                if self.in_constraint && self.at(TokenKind::KwDist) {
                    let dspan = self.current_span();
                    self.diagnostics
                        .push(crate::diagnostics::Diagnostic::warning(
                            "parenthesized 'dist' constraint is nonstandard (accepted for \
                         compatibility)",
                            dspan,
                        ));
                    self.bump();
                    let body = self.parse_dist_body();
                    self.pending_paren_dist.push(body);
                    self.expect(TokenKind::RParen);
                    return inner;
                }
                let inner = self.parse_paren_assign_tail(inner, start);
                // §16.10 / §16.11 sequence match items: `(seq, v = e, f())`.
                // Kept as `$sva_match(<seq>, <item>...)`; each item is an
                // assignment to a local variable, an increment/decrement, or
                // a subroutine call, run when the sequence matches.
                if self.in_sva_seq && self.at(TokenKind::Comma) {
                    let mut args = vec![inner];
                    while self.eat(TokenKind::Comma).is_some() {
                        let istart = self.current_span().start;
                        let item = self.parse_expression();
                        args.push(self.parse_paren_assign_tail(item, istart));
                    }
                    self.expect(TokenKind::RParen);
                    return Expression::new(
                        ExprKind::SystemCall(Box::new(SystemCallData {
                            name: "$sva_match".to_string(),
                            args,
                        })),
                        self.span_from(start),
                    );
                }
                self.expect(TokenKind::RParen);
                Expression::new(ExprKind::Paren(Box::new(inner)), self.span_from(start))
            }

            // IEEE 1800-2023 §6.23 / §20.7: the type operator
            // `type(<type_or_expr>)`. Speculatively parse the operand so
            // `$size(type(a05))` and `$left(type(logic [3:0]))` retain their
            // type/expr argument inside `$__xz_type_op(...)`. Exotic forms that
            // fail to close on `RParen` rewind and fall back to the balanced
            // paren skip producing `1'b0`.
            TokenKind::KwType if self.peek_kind() == TokenKind::LParen => {
                self.bump(); // type
                self.expect(TokenKind::LParen);
                let save_pos = self.pos;
                let save_diags = self.diagnostics.len();
                let inner = self.parse_expression();
                if self.at(TokenKind::RParen) && self.diagnostics.len() == save_diags {
                    self.bump();
                    Expression::new(
                        ExprKind::SystemCall(Box::new(SystemCallData {
                            name: "$__xz_type_op".to_string(),
                            args: vec![inner],
                        })),
                        self.span_from(start),
                    )
                } else {
                    self.pos = save_pos;
                    self.diagnostics.truncate(save_diags);
                    let dt = self.parse_data_type();
                    if self.at(TokenKind::RParen) && self.diagnostics.len() == save_diags {
                        self.bump();
                        return Expression::new(
                            ExprKind::SystemCall(Box::new(SystemCallData {
                                name: "$__xz_type_op".to_string(),
                                args: vec![Expression::new(
                                    ExprKind::TypeLiteral(Box::new(dt)),
                                    self.span_from(start),
                                )],
                            })),
                            self.span_from(start),
                        );
                    }
                    self.pos = save_pos;
                    self.diagnostics.truncate(save_diags);
                    let mut depth = 1i32;
                    while depth > 0 && !self.at(TokenKind::Eof) {
                        match self.current_kind() {
                            TokenKind::LParen => depth += 1,
                            TokenKind::RParen => depth -= 1,
                            _ => {}
                        }
                        if depth == 0 {
                            break;
                        }
                        self.bump();
                    }
                    self.expect(TokenKind::RParen);
                    Expression::new(
                        ExprKind::Number(Box::new(NumberLiteral::Integer {
                            size: Some(1),
                            signed: false,
                            base: NumberBase::Binary,
                            value: "0".to_string(),
                            cached_val: crate::ast::cache::LiteralCache::new(Some((0u64, 0u64, 1u32))),
                        })),
                        self.span_from(start),
                    )
                }
            }

            // Concatenation / replication: { ... }
            TokenKind::LBrace => self.parse_concatenation(),

            // Tagged union member expression: `tagged Name`, `tagged Name(expr)`,
            // or — IEEE 1800-2023 §7.3.1 — the pattern literal
            // `tagged Name '{ ... }`. The inner of the last form is the
            // assignment pattern `'{ ... }` parsed by the shared item loop.
            TokenKind::KwTagged => {
                self.bump();
                let tag = if self.at(TokenKind::Identifier) || self.at(TokenKind::EscapedIdentifier)
                {
                    self.parse_identifier()
                } else {
                    // Synthesize an empty tag
                    crate::ast::Identifier {
                        name: String::new(),
                        span: self.span_from(start),
                    }
                };
                let inner = if self.eat(TokenKind::LParen).is_some() {
                    let e = self.parse_expression();
                    self.expect(TokenKind::RParen);
                    Some(Box::new(e))
                } else if self.eat(TokenKind::ApostropheLBrace).is_some() {
                    let items = self.parse_assignment_pattern_items();
                    self.expect(TokenKind::RBrace);
                    Some(Box::new(Expression::new(
                        ExprKind::AssignmentPattern(items),
                        self.span_from(start),
                    )))
                } else if !tag.name.is_empty() && self.can_start_tagged_expr() {
                    // Parse unparenthesized payload operand (§11.9 Syntax 11-1)
                    // while stopping before comparison/logical/`matches`/ternary
                    // and delimiters like `:`, `,`, `;`, `)`, `&&&`.
                    Some(Box::new(self.parse_expr_bp(26)))
                } else {
                    None
                };
                Expression::new(ExprKind::Tagged(Box::new(TaggedData { tag, inner })), self.span_from(start))
            }

            // Assignment pattern: '{ ... }
            TokenKind::ApostropheLBrace => {
                self.bump();
                let items = self.parse_assignment_pattern_items();
                self.expect(TokenKind::RBrace);
                Expression::new(ExprKind::AssignmentPattern(items), self.span_from(start))
            }

            // Number literals
            TokenKind::IntegerLiteral | TokenKind::RealLiteral | TokenKind::TimeLiteral => {
                // IEEE 1800-2017 §5.7: reject malformed literals that would
                // otherwise be silently coerced to a wrong value (zero-size
                // based literal, decimal with multiple/mixed x·z). The span of
                // the current (pre-bump) token points at the literal itself.
                let tok = self.bump();
                let span = self.token_span(tok);
                let text = self.token_text(tok);
                if let Some(msg) = validate_number_literal(&text) {
                    self.diagnostics.push(Diagnostic::error(msg, span));
                }
                let num = parse_number_literal(&text);
                // IEEE 1800-2017 §5.7.1: reject based literals whose value is
                // empty or contains digits outside the base alphabet (e.g. the
                // illegal `8'd-6`, tokenised as `8'd` `-` `6`).
                if text.contains('\'') {
                    if let NumberLiteral::Integer { base, value, .. } = &num {
                        if let Some(msg) = validate_based_literal_value(*base, value) {
                            self.diagnostics.push(Diagnostic::error(
                                format!("{}: '{}'", msg, text),
                                span,
                            ));
                        }
                    }
                }
                let expr = Expression::new(ExprKind::Number(Box::new(num)), self.span_from(start));
                if self.current_kind() == TokenKind::IntegerLiteral
                    && self.current_text() == "'"
                    && self.peek_kind() == TokenKind::LParen
                {
                    self.bump();
                    self.expect(TokenKind::LParen);
                    let inner = self.parse_expression();
                    self.expect(TokenKind::RParen);
                    // §6.24.1: a literal casting size RESIZES the operand —
                    // lowered to an internal resize call (the width was
                    // dropped before, so `4'(8'hAB)` kept all 8 bits).
                    Expression::new(
                        ExprKind::SystemCall(Box::new(SystemCallData {
                            name: "$__xz_size_cast".to_string(),
                            args: vec![expr, inner],
                        })),
                        self.span_from(start),
                    )
                } else {
                    expr
                }
            }
            TokenKind::UnbasedUnsizedLiteral => {
                let tok = self.bump();
                let ch = self.token_text(tok).chars().last().unwrap_or('0');
                Expression::new(
                    ExprKind::Number(Box::new(NumberLiteral::UnbasedUnsized(ch))),
                    self.span_from(start),
                )
            }

            // String literal
            TokenKind::StringLiteral => {
                let tok = self.bump();
                let span = self.token_span(tok);
                let (s, diags) = {
                    let text = self.token_text(tok);
                    decode_string_escapes_checked(&text[1..text.len() - 1])
                };
                self.push_string_escape_diags(diags, span);
                Expression::new(ExprKind::StringLiteral(s), self.span_from(start))
            }

            // IEEE 1800-2023 §5.9: triple-quoted string literal.
            TokenKind::TripleStringLiteral => {
                let tok = self.bump();
                let span = self.token_span(tok);
                let (s, diags) = {
                    let text = self.token_text(tok);
                    decode_string_escapes_checked(&text[3..text.len() - 3])
                };
                self.push_string_escape_diags(diags, span);
                Expression::new(ExprKind::StringLiteral(s), self.span_from(start))
            }

            // IEEE 1800-2023 §3.12.1 / §22.4: `$unit::name` is a QUALIFIED
            // reference to a compilation-unit declaration, not a system call —
            // the parser rejected it outright. A module that declares `name`
            // itself shadows the $unit object, so the qualifier has to survive
            // into the identifier: the compilation-unit copy is injected under
            // the reserved name `$unit::name` wherever it is shadowed (see
            // xezim-core/src/lib.rs), and resolution falls back to the bare
            // name where it is not.
            // A CALL (`$unit::f(...)`) keeps the bare name: $unit subroutines
            // are injected into every module under their own name and are
            // never shadow-renamed, so the qualifier has nothing to select.
            TokenKind::SystemIdentifier
                if self.current_text() == "$unit" && self.peek_kind() == TokenKind::DoubleColon =>
            {
                self.bump(); // $unit
                self.bump(); // ::
                let mut hier = self.parse_hierarchical_identifier();
                if self.at(TokenKind::LParen) && hier.path.len() == 1 {
                    // §3.12.1: no lexical lookup applies to this name.
                    hier.bound = crate::ast::binding::Bound::NO_TARGET;
                } else if let Some(seg) = hier.path.first_mut() {
                    seg.name.name = crate::unit_scope_name(&seg.name.name);
                }
                Expression::new(ExprKind::Ident(Box::new(hier)), self.span_from(start))
            }

            // System call: $display, etc.
            TokenKind::SystemIdentifier => {
                // §23.6: `$root.tb.x` is a HIERARCHICAL reference, not a
                // system call — as a SystemCall it warned "unknown system
                // task" and read/wrote nothing (every `$root.` reference was
                // a silent 32-bit zero). Route it into the hierarchical
                // parser, which accepts `$root` as an ordinary first segment.
                if self.current_text() == "$root" && self.peek_kind() == TokenKind::Dot {
                    let hier = self.parse_hierarchical_identifier();
                    return Expression::new(ExprKind::Ident(Box::new(hier)), self.span_from(start));
                }
                let tok = self.bump();
                let mut name = self.token_text(tok).into_owned();
                // §20.6.1, §26.3: a package-qualified value and a
                // dotted block member have different declarations even when
                // their expression trees lower to the same member path.
                if name == "$typename" {
                    let mut head = self.pos;
                    while self.tokens.get(head).is_some_and(|t| t.kind == TokenKind::LParen) {
                        head += 1;
                    }
                    if self.tokens.get(head).is_some_and(|t|
                        matches!(t.kind, TokenKind::Identifier | TokenKind::EscapedIdentifier))
                        && self.tokens.get(head + 1).is_some_and(|t| t.kind == TokenKind::DoubleColon)
                    {
                        name = "$__xz_scoped_typename".to_string();
                    }
                }
                let mut args = if self.at(TokenKind::LParen) {
                    self.parse_sampled_call_args(&name, self.span_from(start))
                } else {
                    Vec::new()
                };
                self.desugar_gclk(&mut name, &mut args, self.span_from(start));
                Expression::new(ExprKind::SystemCall(Box::new(SystemCallData { name, args })), self.span_from(start))
            }

            // $
            TokenKind::Dollar => {
                self.bump();
                Expression::new(ExprKind::Dollar, self.span_from(start))
            }

            // null
            TokenKind::KwNull => {
                self.bump();
                Expression::new(ExprKind::Null, self.span_from(start))
            }

            // this
            TokenKind::KwThis => {
                // §8.15: `this.super.x` names the member `super.x` names.
                if self.peek_kind() == TokenKind::Dot && self.peek_kind_n(2) == TokenKind::KwSuper {
                    self.bump();
                    self.bump();
                    return self.parse_prefix();
                }
                self.bump();
                Expression::new(ExprKind::This, self.span_from(start))
            }

            // super — treated as an identifier for super.new(), super.method()
            TokenKind::KwSuper => {
                let tok = self.bump();
                let id = Identifier {
                    name: self.token_text(tok).into_owned(),
                    span: self.token_span(tok),
                };
                let hier = HierarchicalIdentifier {
                    root: None,
                    module_scoped: false,
                    path: vec![HierPathSegment {
                        name: id,
                        selects: Vec::new(),
                        scoped: false,
                    }],
                    span: self.span_from(start),
                    cached_signal_id: crate::ast::cache::SignalCache::new(None),
                    cached_resolved_name: crate::ast::cache::NameCache::new(),
                    bound: crate::ast::binding::Bound::UNSET,
                };
                Expression::new(ExprKind::Ident(Box::new(hier)), self.span_from(start))
            }

            // §18.7.1 local::name — inside `obj.randomize() with { ... }` the
            // name binds in the scope of the randomize() CALL, never in the
            // object's class. The qualifier is kept as the identifier's root
            // (`"local"`) so the solver can bind it there; a resolver that
            // does not know the root falls back to the plain name.
            TokenKind::KwLocal if self.peek_kind() == TokenKind::DoubleColon => {
                self.bump(); // local
                self.bump(); // ::
                let mut hier = self.parse_hierarchical_identifier();
                hier.root = Some(HierRoot::Local);
                Expression::new(ExprKind::Ident(Box::new(hier)), self.span_from(start))
            }

            // Identifier (possibly followed by function call or class scope)
            TokenKind::Identifier | TokenKind::EscapedIdentifier => {
                let id = self.parse_identifier();
                // §11.13: an instance of a let visible here is replaced by
                // the let body with its actuals substituted.
                if self.let_live > 0
                    && !matches!(
                        self.current_kind(),
                        TokenKind::Hash | TokenKind::DoubleColon | TokenKind::Dot
                    )
                    && self.current_text() != "'"
                    && let Some(ld) = self.visible_let(&id.name)
                {
                    return self.parse_let_instance(&ld, &id, start);
                }
                // Optional parameterized type list #(...) for class scope.
                // Capture the canonical param text so a `Specialization` node
                // can key per-specialization statics (PURE_SV_LRM); shape is
                // unchanged for dispatch (the simulator strips it).
                let mut spec_text: Option<String> = None;
                if self.at(TokenKind::Hash) && self.peek_kind() == TokenKind::LParen {
                    spec_text = Some(self.parse_hash_param_text());
                } else {
                    self.eat(TokenKind::Hash);
                }
                // §18.17.7: a production's value variable has no lexical target.
                let bound = match self.rs_values.contains(&id.name) {
                    true => crate::ast::binding::Bound::NO_TARGET,
                    false => crate::ast::binding::Bound::UNSET,
                };
                let hier = HierarchicalIdentifier {
                    root: None,
                    module_scoped: false,
                    path: vec![HierPathSegment {
                        name: id,
                        selects: Vec::new(),
                        scoped: false,
                    }],
                    span: self.span_from(start),
                    cached_signal_id: crate::ast::cache::SignalCache::new(None),
                    cached_resolved_name: crate::ast::cache::NameCache::new(),
                    bound,
                };
                let mut expr = Expression::new(ExprKind::Ident(Box::new(hier)), self.span_from(start));
                if let Some(text) = spec_text {
                    expr = Expression::new(
                        ExprKind::Specialization(Box::new(SpecializationData {
                            base: Box::new(expr),
                            type_args_text: text,
                        })),
                        self.span_from(start),
                    );
                }
                // §6.24.1 cast: identifier'(expr) — `id` is either a typedef
                // (TYPE cast: convert/resize/re-sign the operand) or a constant
                // (SIZE cast: resize to that width). The two are indistinguishable
                // at parse time, so carry the identifier into a named-cast
                // intrinsic that the simulator resolves against its typedef and
                // parameter tables. Formerly this dropped the cast (returned the
                // bare operand), so `size1'(x)` kept x's width and `my_t'(x)`
                // skipped the sign/width conversion.
                if self.current_text() == "'" && self.peek_kind() == TokenKind::LParen {
                    self.bump(); // skip '
                    self.bump(); // skip (
                    let inner = self.parse_expression();
                    self.expect(TokenKind::RParen);
                    if matches!(&expr.kind, ExprKind::Ident(h)
                        if h.path.len() == 1 && h.path[0].selects.is_empty())
                    {
                        return Expression::new(
                            ExprKind::SystemCall(Box::new(SystemCallData {
                                name: "$__xz_named_cast".to_string(),
                                args: vec![expr, inner],
                            })),
                            self.span_from(start),
                        );
                    }
                    return Expression::new(
                        ExprKind::Paren(Box::new(inner)),
                        self.span_from(start),
                    );
                }
                // §10.9 TYPED assignment pattern: `some_t'{ a: ..., default: ... }`.
                // The lexer folds `'{` into one token, so the cast branch above
                // never sees it.
                if self.at(TokenKind::ApostropheLBrace)
                    && matches!(&expr.kind, ExprKind::Ident(h)
                        if h.path.len() == 1 && h.path[0].selects.is_empty())
                {
                    self.bump();
                    let items = self.parse_assignment_pattern_items();
                    self.expect(TokenKind::RBrace);
                    return Self::typed_pattern(&expr, items, self.span_from(start));
                }
                // Check for function call (not after `##`, see `sva_delay_count`)
                if self.at(TokenKind::LParen) && !delay_count {
                    let args = self.parse_call_args();
                    let call = Expression::new(
                        ExprKind::Call(Box::new(CallData {
                            func: Box::new(expr),
                            args,
                        })),
                        self.span_from(start),
                    );
                    // §18.7: a receiver-less `randomize(…) with { … }` (inside
                    // a class method) carries its inline constraint block
                    // like `obj.randomize() with` does; skipping the block
                    // left the call unconstrained.
                    if self.at(TokenKind::KwWith) && self.peek_kind() == TokenKind::LBrace {
                        self.bump(); // with
                        self.bump(); // {
                        let mut constraints = Vec::new();
                        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
                            constraints.push(self.parse_constraint_item(ConstraintPos::BlockItem));
                        }
                        self.expect(TokenKind::RBrace);
                        Expression::new(
                            ExprKind::RandomizeWith(Box::new(RandomizeWithData {
                                call: Box::new(call),
                                constraints,
                            })),
                            self.span_from(start),
                        )
                    } else {
                        call
                    }
                } else {
                    expr
                }
            }

            // §6.24.1 const cast: `const'(expr)` — `const` is a casting_type.
            // The operand's type passes through unchanged; the marker lets
            // the simulator take the operand's current (not sampled) value
            // in a concurrent assertion (§16.5.1) and its queued value in a
            // procedural one (§16.14.6.1, e.g. `foo[const'(i)]`).
            TokenKind::KwConst if self.followed_by_cast_quote() => {
                self.bump(); // skip const
                self.bump(); // skip '
                self.expect(TokenKind::LParen);
                let inner = self.parse_expression();
                self.expect(TokenKind::RParen);
                Expression::new(
                    ExprKind::SystemCall(Box::new(SystemCallData {
                        name: "$__xz_const_cast".to_string(),
                        args: vec![inner],
                    })),
                    self.span_from(start),
                )
            }

            // Type cast: type'(expr) — e.g., logic'(x), int'(x), bit'(x), void'(x)
            // These are SystemVerilog casting expressions (IEEE 1800-2017 §6.24.1)
            // For simulation, treat as pass-through (the cast is a type/size hint).
            TokenKind::KwLogic
            | TokenKind::KwBit
            | TokenKind::KwByte
            | TokenKind::KwInt
            | TokenKind::KwShortint
            | TokenKind::KwLongint
            | TokenKind::KwInteger
            | TokenKind::KwReg
            | TokenKind::KwSigned
            | TokenKind::KwUnsigned
            | TokenKind::KwVoid
            | TokenKind::KwString
            | TokenKind::KwReal
            | TokenKind::KwShortreal
            | TokenKind::KwRealtime
                if self.followed_by_cast_quote() ||
                    (self.peek_kind() == TokenKind::ApostropheLBrace) =>
            {
                let cast_kw = self.current_kind();
                let cast_kw_span = self.span_from(start);
                self.bump(); // skip type keyword
                // §10.9.2 a keyword-typed assignment pattern `byte'{3, 4}` or
                // `integer'{31:1, default:0}` — the lexer folded `'{` into one
                // `ApostropheLBrace`, unlike the cast `'(`.[^ ]*
                if self.eat(TokenKind::ApostropheLBrace).is_some() {
                    let items = self.parse_assignment_pattern_items();
                    self.expect(TokenKind::RBrace);
                    let dt = Self::cast_keyword_type(cast_kw, cast_kw_span);
                    let pattern = Expression::new(
                        ExprKind::AssignmentPattern(items),
                        self.span_from(start),
                    );
                    return Expression::new(
                        ExprKind::TypedPattern {
                            ty: Box::new(dt),
                            pattern: Box::new(pattern),
                        },
                        self.span_from(start),
                    );
                }
                self.bump(); // skip ' (cast form `type'(...)`)
                self.expect(TokenKind::LParen);
                let inner = self.parse_expression();
                self.expect(TokenKind::RParen);
                // §6.24.1: `signed'(e)` / `unsigned'(e)` REINTERPRET the operand's
                // signedness — `signed'(4'hF)` is -1. Every other type cast is a
                // width/type hint the assignment context already applies, so it
                // stays a pass-through. Lower the two signedness casts onto the
                // equivalent system functions rather than dropping them.
                match cast_kw {
                    TokenKind::KwSigned => Expression::new(
                        ExprKind::SystemCall(Box::new(SystemCallData {
                            name: "$signed".to_string(),
                            args: vec![inner],
                        })),
                        self.span_from(start),
                    ),
                    TokenKind::KwUnsigned => Expression::new(
                        ExprKind::SystemCall(Box::new(SystemCallData {
                            name: "$unsigned".to_string(),
                            args: vec![inner],
                        })),
                        self.span_from(start),
                    ),
                    TokenKind::KwVoid => {
                        // §13.4.1: `void'` discards a function call's result;
                        // an operator or literal operand is no call at all.
                        let mut e = &inner;
                        while let ExprKind::Paren(p) = &e.kind {
                            e = p;
                        }
                        if crate::strict_checks()
                            && matches!(
                                e.kind,
                                ExprKind::Number(_)
                                    | ExprKind::StringLiteral(_)
                                    | ExprKind::Unary { .. }
                                    | ExprKind::Binary { .. }
                                    | ExprKind::Conditional { .. }
                                    | ExprKind::Concatenation(_)
                                    | ExprKind::Replication(_)
                            )
                        {
                            self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                                "the operand of a void cast must be a function call \
                                 (IEEE 1800-2017 §13.4.1)",
                                inner.span,
                            ));
                        }
                        Expression::new(ExprKind::Paren(Box::new(inner)), self.span_from(start))
                    }
                    // §6.24.1: every other type cast CONVERTS — `int'(2.7)` is 3
                    // (§6.12.2 rounds), `real'(3)` is 3.0, `byte'(x)` truncates.
                    // It used to be a pass-through, so the value kept its own
                    // type unless an assignment context happened to coerce it.
                    kw => {
                        let dt = Self::cast_keyword_type(kw, self.span_from(start));
                        let tl = Expression::new(
                            ExprKind::TypeLiteral(Box::new(dt)),
                            self.span_from(start),
                        );
                        Expression::new(
                            ExprKind::SystemCall(Box::new(SystemCallData {
                                name: "$__xz_type_cast".to_string(),
                                args: vec![tl, inner],
                            })),
                            self.span_from(start),
                        )
                    }
                }
            }

            // new expression: new(args) or new[size] or just new
            TokenKind::KwNew => {
                let tok = self.bump();
                self.diagnose_constructor_argument(self.token_span(tok));
                let name_id = Identifier {
                    name: self.token_text(tok).into_owned(),
                    span: self.token_span(tok),
                };
                let hier = HierarchicalIdentifier {
                    root: None,
                    module_scoped: false,
                    path: vec![HierPathSegment {
                        name: name_id,
                        selects: Vec::new(),
                        scoped: false,
                    }],
                    span: self.span_from(start),
                    cached_signal_id: crate::ast::cache::SignalCache::new(None),
                    cached_resolved_name: crate::ast::cache::NameCache::new(),
                    bound: crate::ast::binding::Bound::UNSET,
                };
                let new_expr = Expression::new(ExprKind::Ident(Box::new(hier)), self.span_from(start));
                // `new <expr>` shallow-copy constructor (SV 8.8, Syntax 8-2):
                // `obj = new src;` copies `src` into a fresh object (footnote 23
                // — `<expr>` evaluates to an object handle). This PARENTHESELESS
                // form is distinct from the ordinary constructor call `new(args)`
                // (which the postfix parser handles as a regular `Call`): it is
                // emitted as an explicit `ShallowCopy` node so the simulator can
                // tell a copy from a `new(handle_ctor_arg)` constructor call.
                if matches!(
                    self.current_kind(),
                    TokenKind::Identifier | TokenKind::KwThis | TokenKind::KwSuper
                ) {
                    let src = self.parse_expr_bp(40);
                    Expression::new(
                        ExprKind::ShallowCopy {
                            source: Box::new(src),
                        },
                        self.span_from(start),
                    )
                } else {
                    new_expr
                }
            }

            // Data type keywords used as expressions (e.g. $bits(int),
            // $size(logic [7:0])) — §20.6. The parsed type is RETAINED; the
            // packed range was previously thrown away with the expression.
            k if self.is_data_type_keyword() || k == TokenKind::KwVoid => {
                let dt = self.parse_data_type();
                Expression::new(ExprKind::TypeLiteral(Box::new(dt)), self.span_from(start))
            }

            // LRM §16.12.6 strong temporal operators in property context.
            // Parse as a prefix unary expression: `s_eventually <expr>`,
            // `s_always <expr>`. The SVA executor treats these as
            // future-cycle obligations. A bracketed range takes
            // `parse_sva_ranged_operator`.
            TokenKind::KwS_eventually | TokenKind::KwEventually
                if self.peek_kind() == TokenKind::LBracket =>
            {
                self.parse_sva_ranged_operator()
            }
            TokenKind::KwEventually => {
                // §16.12.13: `eventually` is only the ranged weak form.
                self.error(
                    "`eventually` needs a bounded range, `eventually [m:n] p` (IEEE 1800-2017 §16.12.13)"
                        .to_string(),
                );
                self.bump();
                self.parse_expr_bp(SVA_PROPERTY_OPERAND)
            }
            TokenKind::KwS_eventually => {
                let start = self.current_span().start;
                self.bump();
                let operand = self.parse_expr_bp(SVA_PROPERTY_OPERAND);
                Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::SEventually,
                        operand: Box::new(operand),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::KwS_always | TokenKind::KwAlways
                if self.peek_kind() == TokenKind::LBracket =>
            {
                self.parse_sva_ranged_operator()
            }
            // §16.12.11: `always p` shares the `s_always` node. An always
            // block is parsed at item level and never reaches this arm.
            TokenKind::KwS_always | TokenKind::KwAlways => {
                let start = self.current_span().start;
                self.bump();
                let operand = self.parse_expr_bp(SVA_PROPERTY_OPERAND);
                Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::SAlways,
                        operand: Box::new(operand),
                    },
                    self.span_from(start),
                )
            }
            // LRM §16.12.10 — `nexttime [n] <expr>` and `s_nexttime [n]
            // <expr>`, `n` defaulting to 1. Desugar to `Binary{HashHash, n,
            // expr}`, which the SVA executor already treats as an n-cycle
            // delay. `s_nexttime` of a sequence is the strong form, which
            // fails when the clock stops before the n-th tick.
            TokenKind::KwNexttime | TokenKind::KwS_nexttime => {
                let start = self.current_span().start;
                let strong = self.at(TokenKind::KwS_nexttime);
                self.bump();
                let count = if self.eat(TokenKind::LBracket).is_some() {
                    let n = self.parse_expr_bp(0);
                    self.expect(TokenKind::RBracket);
                    n
                } else {
                    Self::sva_int("1", self.span_from(start))
                };
                let operand = self.parse_expr_bp(SVA_NOT_OPERAND);
                let span = self.span_from(start);
                let strong = strong && !Self::sva_property_ast(&operand);
                let delayed = Self::sva_bin(BinaryOp::HashHash, count, operand, span);
                if strong {
                    Self::sva_marker("$sva_strong", vec![delayed], span)
                } else {
                    delayed
                }
            }
            // §16.12.16: the property `case`.
            TokenKind::KwCase if self.in_sva_seq => self.parse_sva_property_case(),
            // LRM §16.12.9 — `not property_expr`: the property holds iff the
            // operand does NOT. For a boolean property (the common assertion
            // SVA property negation `not property_expr` (§16.12.3): kept distinct
            // from boolean `!expr` via `$sva_not(...)` because `not b` holds when
            // boolean `b` evaluates to `x`/`z` (property `b` fails), whereas `!b`
            // evaluates to `x` and fails. `not` in gate-primitive position is
            // caught at item level (items.rs) before reaching here.
            TokenKind::KwNot => {
                let start = self.current_span().start;
                self.bump();
                let operand = self.parse_expr_bp(SVA_NOT_OPERAND);
                Self::sva_marker("$sva_not", vec![operand], self.span_from(start))
            }
            TokenKind::KwFirst_match => {
                // LRM §16.9.7 `first_match(sequence_expr [, sequence_match_item…])`.
                // Kept as a `$sva_first_match(seq)` marker: the assertion
                // engine stops the operand at its first match.
                let start = self.current_span().start;
                self.bump();
                if self.eat(TokenKind::LParen).is_none() {
                    self.error("expected '(' after first_match".to_string());
                    return Expression::new(
                        ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::Integer {
                            size: None,
                            signed: false,
                            base: crate::ast::expr::NumberBase::Decimal,
                            value: "1".to_string(),
                            cached_val: crate::ast::cache::LiteralCache::new(None),
                        })),
                        self.span_from(start),
                    );
                }
                let seq = self.parse_expr_bp(0);
                // Optional `, sequence_match_item` list (§16.9.7, §16.10 local
                // variable assignments, increments and subroutine calls). They
                // run on the match `first_match` keeps, so they wrap the
                // marker as `$sva_match($sva_first_match(seq), item...)`, the
                // shape a parenthesized `(seq, item...)` has.
                let mut items = Vec::new();
                while self.eat(TokenKind::Comma).is_some() {
                    let istart = self.current_span().start;
                    let item = self.parse_expression();
                    items.push(self.parse_paren_assign_tail(item, istart));
                }
                self.expect(TokenKind::RParen);
                let first_match =
                    Self::sva_marker("$sva_first_match", vec![seq], self.span_from(start));
                if items.is_empty() {
                    first_match
                } else {
                    let mut args = vec![first_match];
                    args.extend(items);
                    Expression::new(
                        ExprKind::SystemCall(Box::new(SystemCallData {
                            name: "$sva_match".to_string(),
                            args,
                        })),
                        self.span_from(start),
                    )
                }
            }
            // §16.12.14 abort properties: `accept_on (b) p`, `reject_on (b)
            // p` and their `sync_` forms, kept as `$sva_<operator>(b, p)`
            // for the assertion engine. Table 16-3: the lowest precedence,
            // so `p` extends as far right as it can.
            TokenKind::KwAccept_on
            | TokenKind::KwReject_on
            | TokenKind::KwSync_accept_on
            | TokenKind::KwSync_reject_on => self.parse_sva_abort(),
            TokenKind::KwIf => {
                // LRM §16.12.7 `if (expression_or_dist) property_expr
                // [else property_expr]`. The LRM defines it by equivalence, so
                // lower it to exactly that and no new evaluator is needed:
                //     if (b) p1           ==  b |-> p1
                //     if (b) p1 else p2   ==  (b |-> p1) and (!b |-> p2)
                let start = self.current_span().start;
                self.bump();
                if self.eat(TokenKind::LParen).is_none() {
                    self.error("expected '(' after property if".to_string());
                    return Expression::new(
                        ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::Integer {
                            size: None,
                            signed: false,
                            base: crate::ast::expr::NumberBase::Decimal,
                            value: "1".to_string(),
                            cached_val: crate::ast::cache::LiteralCache::new(None),
                        })),
                        self.span_from(start),
                    );
                }
                let cond = self.parse_expr_bp(0);
                let _ = self.eat(TokenKind::RParen);
                let then_p = self.parse_expr_bp(SVA_PROPERTY_OPERAND);
                let then_arm = Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::OrMinusArrow,
                        left: Box::new(cond.clone()),
                        right: Box::new(then_p),
                    },
                    self.span_from(start),
                );
                if !self.at(TokenKind::KwElse) {
                    return then_arm;
                }
                self.bump();
                let else_p = self.parse_expr_bp(SVA_PROPERTY_OPERAND);
                let not_cond = Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::LogNot,
                        operand: Box::new(cond),
                    },
                    self.span_from(start),
                );
                let else_arm = Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::OrMinusArrow,
                        left: Box::new(not_cond),
                        right: Box::new(else_p),
                    },
                    self.span_from(start),
                );
                Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::SvaAnd,
                        left: Box::new(then_arm),
                        right: Box::new(else_arm),
                    },
                    self.span_from(start),
                )
            }
            // §16.12.2 `strong(seq)` / `weak(seq)`: kept as markers.
            TokenKind::KwStrong | TokenKind::KwWeak => {
                let start = self.current_span().start;
                let strong = self.at(TokenKind::KwStrong);
                self.bump();
                let _ = self.eat(TokenKind::LParen);
                let seq = self.parse_expr_bp(0);
                let _ = self.eat(TokenKind::RParen);
                Self::sva_marker(
                    if strong { "$sva_strong" } else { "$sva_weak" },
                    vec![seq],
                    self.span_from(start),
                )
            }
            TokenKind::HashHash => {
                // LRM §16.8: `##N <rest>` — a cycle-delay sequence
                // operator. Parse the cycle count, then the following
                // sub-expression, and synthesize a Binary{HashHash,
                // cycles, rest}. Without consuming the right-hand side
                // here, the bare `##N` would leave the trailing operand
                // dangling (e.g. `a |-> ##1 b` errored on `b`).
                let start = self.current_span().start;
                self.bump();
                // LRM §16.8: prefix `##N rest` or a cycle-delay RANGE
                // `##[m:n]` / `##[m:$]` / `##[*]` / `##[+]` (e.g. after `|->`:
                // `a |-> ##[1:$] b`), kept as `Range(lo, hi)`.
                // The count is a PRIMARY: `##2 (b)` is a delay of 2 followed
                // by the sequence `(b)`, not a call `2(b)`.
                let cycles = if self.at(TokenKind::LBracket) {
                    self.parse_sva_delay_range(start)
                } else {
                    self.parse_sva_delay_count()
                };
                // The next token is either another operand (a bare
                // sequence) or end-of-expression. We greedily parse one
                // following sub-expression at low precedence — same as
                // the `|->` body — so chains like `a |-> ##1 b ##2 c`
                // associate left-to-right inside the implication.
                // §16.9.2: what may FOLLOW the delay is a sequence_expr, and
                // its first token can be a sampled-value system function —
                // `##[0:16] $rose(ready)` is the single most common shape in
                // real bus assertions. `SystemIdentifier` was missing here, so
                // the delay became a bare Unary{HashHash} and the `$rose` was
                // left for the CALLER to choke on: inside parentheses that
                // surfaced as "expected RParen, found $rose", which is why
                // `(##[0:N] $rose(x))` failed while `(##[0:N] x)` parsed.
                let allow_rhs = matches!(
                    self.current_kind(),
                    TokenKind::Identifier
                        | TokenKind::SystemIdentifier
                        | TokenKind::LParen
                        | TokenKind::IntegerLiteral
                        | TokenKind::HashHash
                        | TokenKind::Plus
                        | TokenKind::Minus
                        | TokenKind::LogNot
                        | TokenKind::BitNot
                        | TokenKind::BitAnd
                        | TokenKind::BitOr
                        | TokenKind::BitXor
                        | TokenKind::BitNand
                        | TokenKind::BitNor
                        | TokenKind::BitXnor
                        | TokenKind::EscapedIdentifier
                        | TokenKind::RealLiteral
                        | TokenKind::UnbasedUnsizedLiteral
                        | TokenKind::StringLiteral
                        | TokenKind::LBrace
                        | TokenKind::KwFirst_match
                ) || (self.in_sva_seq && self.at(TokenKind::At));
                // A.2.10: the operand is any sequence_expr, so it may also
                // open with an escaped name, a real, unbased or string
                // literal, a concatenation (`##1 {a, b} == 2'b11`) or
                // `first_match(...)`; each of these left a bare delay and
                // an "unexpected" error at the closing parenthesis.
                // §16.13.1 / A.2.10: in a sequence the operand may also open
                // with a clocking event (`clocking_event sequence_expr`), as
                // in the multiclocked `b ##1 @(posedge clk2) ##1 ##1
                // @(posedge clk) c`. Without `At` here the inner
                // `##1 @(posedge clk) c` stopped at the `@`, and the enclosing
                // parentheses failed with "expected RParen, found At".
                if allow_rhs {
                    let rest = self.parse_expr_bp(3);
                    Expression::new(
                        ExprKind::Binary {
                            op: BinaryOp::HashHash,
                            left: Box::new(cycles),
                            right: Box::new(rest),
                        },
                        self.span_from(start),
                    )
                } else {
                    Expression::new(
                        ExprKind::Unary {
                            op: UnaryOp::HashHash,
                            operand: Box::new(cycles),
                        },
                        self.span_from(start),
                    )
                }
            }

            _ => {
                self.error(format!(
                    "expected expression, found {:?} '{}'",
                    self.current_kind(),
                    self.current_text()
                ));
                self.bump();
                Expression::new(ExprKind::Empty, self.span_from(start))
            }
        }
    }

    /// Parse the items of an assignment pattern (`'{ ... }`) up to — but not
    /// including — the closing `}`. The opening `'{` must already be consumed.
    /// Shared by the `'{ ... }` and the tagged-union pattern-literal forms
    /// (`tagged member '{ ... }`, IEEE 1800-2023 §7.3.1).
    fn parse_assignment_pattern_items(&mut self) -> Vec<AssignmentPatternItem> {
        let start = self.current_span().start;
        let mut items = Vec::new();
        let mut first = true;
        // §10.9/§10.10.1: replication may occupy the pattern alone, and
        // positional and keyed/\(default/named) items may not be mixed.
        let rep_slot = |items: &[AssignmentPatternItem]| -> bool {
            matches!(
                items.first(),
                Some(AssignmentPatternItem::Ordered(e))
                    if matches!(e.kind, ExprKind::Replication(_))
            )
        };
        loop {
            if self.at(TokenKind::RBrace) || self.at(TokenKind::Eof) {
                break;
            }

            // Possible items:
            // 1. default: expr
            // 2. type: expr
            // 3. name: expr
            // 4. expr (ordered)
            // 5. count { expr {, expr} } — replication form,
            //    only as the first item: `'{N{expr}}` (IEEE 1800-2017 §10.10.1).
            //
            // When the pattern already holds a replication, a further item is
            // the reference-rejected `'{2{1}, 2}` shape ("must have exactly
            // one item").
            if rep_slot(&items) {
                self.error(
                    "items after a replication are not allowed in an assignment pattern",
                );
                self.bump();
                break;
            }
            let saw_positional = items.iter().any(|it| matches!(it, AssignmentPatternItem::Ordered(_)));
            let saw_keyed = items
                .iter()
                .any(|it| matches!(it, AssignmentPatternItem::Default(_)
                                          | AssignmentPatternItem::Named(..)
                                          | AssignmentPatternItem::Keyed(..)
                                          | AssignmentPatternItem::Typed(..)));

            if self.at(TokenKind::KwDefault) {
                self.bump();
                self.expect(TokenKind::Colon);
                let expr = self.parse_expression();
                if saw_positional {
                    self.error(
                        "cannot mix positional and keyed items in an assignment pattern",
                    );
                }
                items.push(AssignmentPatternItem::Default(expr));
            } else if self.is_data_type_keyword() && self.peek_kind() == TokenKind::Colon {
                let dt = self.parse_data_type();
                self.expect(TokenKind::Colon);
                let expr = self.parse_expression();
                if saw_positional {
                    self.error(
                        "cannot mix positional and keyed items in an assignment pattern",
                    );
                }
                items.push(AssignmentPatternItem::Typed(dt, expr));
            } else if (self.at(TokenKind::Identifier) || self.at(TokenKind::EscapedIdentifier))
                && self.peek_kind() == TokenKind::Colon
            {
                let name = self.parse_identifier();
                self.expect(TokenKind::Colon);
                let expr = self.parse_expression();
                if saw_positional {
                    self.error(
                        "cannot mix positional and keyed items in an assignment pattern",
                    );
                }
                items.push(AssignmentPatternItem::Named(name.into(), expr));
            } else if self.at(TokenKind::StringLiteral) && self.peek_kind() == TokenKind::Colon {
                // IEEE 1800-2023 §10.10: associative-array literal
                // with a string key — `'{"key": value, ...}`.
                let key = self.parse_expression();
                self.expect(TokenKind::Colon);
                let val = self.parse_expression();
                if saw_positional {
                    self.error(
                        "cannot mix positional and keyed items in an assignment pattern",
                    );
                }
                items.push(AssignmentPatternItem::Keyed(key, val));
            } else {
                let count_expr = self.parse_expression();
                if self.at(TokenKind::Colon) {
                    // Expression-keyed entry `1 : val` — an
                    // associative-array / integer-indexed literal key
                    // (§10.9.2), e.g. `'{1:1, default:0}`.
                    self.bump();
                    let val = self.parse_expression();
                    if saw_positional {
                        self.error(
                            "cannot mix positional and keyed items in an assignment pattern",
                        );
                    }
                    items.push(AssignmentPatternItem::Keyed(count_expr, val));
                } else if first && self.at(TokenKind::LBrace) {
                    // Replication form: count { e1, e2, ... }
                    if saw_keyed {
                        self.error(
                            "cannot mix positional and keyed items in an assignment pattern",
                        );
                    }
                    self.bump(); // '{'
                    let mut rep_items = Vec::new();
                    loop {
                        rep_items.push(self.parse_expression());
                        if self.eat(TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    self.expect(TokenKind::RBrace);
                    items.push(AssignmentPatternItem::Ordered(Expression::new(
                        ExprKind::Replication(Box::new(ReplicationData {
                            count: Box::new(count_expr),
                            exprs: rep_items,
                        })),
                        self.span_from(start),
                    )));
                } else {
                    // An explicit-brace concat/replication ITEM —
                    // `'{{3{y}}}` is ONE element whose value is the
                    // 24-bit concat — parses to the same Replication
                    // node as the multiplier form `'{3{y}}` (three
                    // elements). Wrap the explicit form in Paren so
                    // the expansion sites can tell them apart: a bare
                    // Ordered(Replication) always means the
                    // §10.10.1 multiplier.
                    if saw_keyed {
                        self.error(
                            "cannot mix positional and keyed items in an assignment pattern",
                        );
                    }
                    let item_expr = if matches!(count_expr.kind, ExprKind::Replication(_)) {
                        Expression::new(
                            ExprKind::Paren(Box::new(count_expr)),
                            self.span_from(start),
                        )
                    } else {
                        count_expr
                    };
                    items.push(AssignmentPatternItem::Ordered(item_expr));
                }
            }
            first = false;

            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        items
    }

    /// §11.4.11: a concatenation element that is an UNSIZED integer constant
    /// (e.g. `1`, `3`, with no width) is illegal; the reference treats it as
    /// a 32-bit value and warns (vlog-2121 "Illegal concatenation of an
    /// unsized constant"). Emit a matching non-fatal warning here — UNLESS we
    /// are inside the initializer of an UNPACKED declarator (queue/array
    /// literal `{a, b}`), where the braces are an element list, not a value
    /// concatenation. A `(4)` wrapper is still the same literal.
    fn concat_warn_unsized(&mut self, e: &Expression) {
        if self.unsized_concat_suppress {
            return;
        }
        let inner = match &e.kind {
            ExprKind::Paren(x) => &x.kind,
            k => k,
        };
        if let ExprKind::Number(bx_n) = inner
            && matches!(**bx_n, NumberLiteral::Integer { size: None, .. })
        {
            self.diagnostics.push(crate::diagnostics::Diagnostic::warning(
                "illegal concatenation of an unsized constant; treating it as a 32-bit value \
                 (IEEE 1800-2023 §11.4.11)",
                e.span,
            ));
        }
    }

    /// Parse a `{ ... }` as the VALUE of a declaration initializer, keeping
    /// `unsized_concat_suppress` aligned with whether the declarator is
    /// unpacked (`parse_expression` may itself nest other braces).
    pub(super) fn parse_ctor_initializer(&mut self, suppress: bool) -> Expression {
        let prev = std::mem::replace(&mut self.unsized_concat_suppress, suppress);
        let e = self.parse_expression();
        self.unsized_concat_suppress = prev;
        e
    }

    fn parse_concatenation(&mut self) -> Expression {
        let start = self.current_span().start;
        self.expect(TokenKind::LBrace);

        // Handle streaming operators { >> [slice_size] { ... } } or { << [slice_size] { ... } }
        if self.at(TokenKind::ShiftRight) || self.at(TokenKind::ShiftLeft) {
            let left_to_right = self.at(TokenKind::ShiftLeft);
            self.bump();
            let slice_size = if !self.at(TokenKind::LBrace) {
                // Slice can be a type keyword (byte, shortint, int, longint, logic[N:0], etc.)
                // or an expression. Convert common type keywords to their bit widths.
                let tk = self.current_kind().clone();
                let type_width: Option<u32> = match tk {
                    TokenKind::KwByte => Some(8),
                    TokenKind::KwShortint => Some(16),
                    TokenKind::KwInt | TokenKind::KwInteger => Some(32),
                    TokenKind::KwLongint => Some(64),
                    _ => None,
                };
                if let Some(w) = type_width {
                    let start_s = self.current_span().start;
                    self.bump();
                    let lit = Expression::new(
                        ExprKind::Number(Box::new(NumberLiteral::Integer {
                            size: Some(32),
                            signed: false,
                            base: NumberBase::Decimal,
                            value: w.to_string(),
                            cached_val: crate::ast::cache::LiteralCache::new(None),
                        })),
                        self.span_from(start_s),
                    );
                    Some(Box::new(lit))
                } else {
                    Some(Box::new(self.parse_expression()))
                }
            } else {
                None
            };
            self.expect(TokenKind::LBrace);
            let mut exprs = Vec::new();
            loop {
                if self.at(TokenKind::RBrace) || self.at(TokenKind::Eof) {
                    break;
                }
                exprs.push(self.parse_expression());
                if self.eat(TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect(TokenKind::RBrace);
            self.expect(TokenKind::RBrace);
            return Expression::new(
                ExprKind::StreamOp(Box::new(StreamOpData {
                    left_to_right,
                    slice_size,
                    exprs,
                })),
                self.span_from(start),
            );
        }

        if self.at(TokenKind::RBrace) {
            self.bump();
            return Expression::new(ExprKind::Concatenation(Vec::new()), self.span_from(start));
        }
        let first = self.parse_expression();
        // Check for replication: { count { ... } }
        if self.at(TokenKind::LBrace) {
            self.bump();
            let mut exprs = Vec::new();
            loop {
                if self.at(TokenKind::RBrace) || self.at(TokenKind::Eof) {
                    break;
                }
                exprs.push(self.parse_expression());
                if self.eat(TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect(TokenKind::RBrace);
            self.expect(TokenKind::RBrace);
            return Expression::new(
                ExprKind::Replication(Box::new(ReplicationData {
                    count: Box::new(first),
                    exprs,
                })),
                self.span_from(start),
            );
        }
        let mut exprs = vec![first];
        self.concat_warn_unsized(&exprs[0]);
        while self.eat(TokenKind::Comma).is_some() {
            if self.at(TokenKind::RBrace) || self.at(TokenKind::Eof) {
                break;
            }
            let e = self.parse_expression();
            self.concat_warn_unsized(&e);
            exprs.push(e);
        }
        self.expect(TokenKind::RBrace);
        Expression::new(ExprKind::Concatenation(exprs), self.span_from(start))
    }

    /// §18.8: the clause after `with` is
    /// `[ ( [ identifier_list ] ) ] constraint_block`, so the block is
    /// mandatory even when the parenthesized identifier list is omitted. The
    /// list names the variables to randomize; the AST has no field for it, so
    /// it is consumed and dropped (the way attribute instances are).
    fn parse_randomize_with(&mut self, call: Expression, start: u32) -> Expression {
        if self.eat(TokenKind::LParen).is_some() {
            if !self.at(TokenKind::RParen) {
                self.parse_identifier();
                while self.eat(TokenKind::Comma).is_some() {
                    self.parse_identifier();
                }
            }
            self.expect(TokenKind::RParen);
        }
        self.expect(TokenKind::LBrace);
        let mut constraints = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            constraints.push(self.parse_constraint_item(ConstraintPos::BlockItem));
        }
        self.expect(TokenKind::RBrace);
        Expression::new(
            ExprKind::RandomizeWith(Box::new(RandomizeWithData {
                call: Box::new(call),
                constraints,
            })),
            self.span_from(start),
        )
    }

    fn diagnose_constructor_argument(&mut self, span: Span) {
        if self.in_call_argument && crate::strict_checks() {
            self.diagnostics.push(Diagnostic::error(
                "'new' is not permitted in a call argument (IEEE 1800 §8.7)",
                span,
            ));
        }
    }

    /// §16.8, §17.2, A.2.10: does an event expression start here, as the
    /// actual or the default of a formal of type `event`? An ordinary
    /// expression holds no edge keyword outside the parentheses of a call, so
    /// one before the end of the argument decides (`posedge clk`,
    /// `rst or negedge clk`, `(posedge clk iff en)`).
    pub(super) fn at_event_actual(&self) -> bool {
        let edge = |k: TokenKind| {
            matches!(k, TokenKind::KwPosedge | TokenKind::KwNegedge | TokenKind::KwEdge)
        };
        let mut n = 0;
        while self.kind_ahead(n) == TokenKind::LParen {
            n += 1;
        }
        if edge(self.kind_ahead(n)) {
            return true;
        }
        let n_parens = n;
        let mut depth = 0usize;
        for n in 0.. {
            match self.kind_ahead(n) {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                TokenKind::Comma | TokenKind::Semicolon | TokenKind::At if depth == 0 => {
                    return false;
                }
                TokenKind::Eof => return false,
                // §16.8.2: an edge may follow a plain term inside
                // enclosing parentheses. Do not inspect nested calls.
                k if depth <= n_parens && edge(k) => return true,
                TokenKind::KwOr if depth <= n_parens && !self.in_sva_seq => return true,
                _ => {}
            }
        }
        false
    }

    /// §16.8.2, §17.2, A.2.10: an event expression as the actual argument of a
    /// formal of type `event`, `q(posedge clk or negedge rst iff en)`. It is
    /// carried as marker calls: `$__posedge(e)`, `$__negedge(e)` or
    /// `$__edge(e)` for an edge, `$__event(e)` for any change, each with the
    /// `iff` guard as a second argument, and `$__event_or(...)` around the
    /// terms of a list. Substituting the formal into an event control turns
    /// them back into its terms.
    pub(super) fn parse_event_actual(&mut self) -> Expression {
        let start = self.current_span().start;
        // An operand is an expression, not a sequence: `or` after it is not a
        // sequence operator.
        let saved_sva = std::mem::replace(&mut self.in_sva_seq, false);
        let mut events = self.parse_event_expression_term();
        while self.eat(TokenKind::KwOr).is_some() {
            events.extend(self.parse_event_expression_term());
        }
        self.in_sva_seq = saved_sva;
        let marker = |name: &str, args, span| {
            Expression::new(
                ExprKind::SystemCall(Box::new(SystemCallData { name: name.to_string(), args })),
                span,
            )
        };
        let mut terms: Vec<Expression> = events
            .into_iter()
            .map(|event| {
                let name = match event.edge {
                    Some(Edge::Posedge) => "$__posedge",
                    Some(Edge::Negedge) => "$__negedge",
                    Some(Edge::Edge) => "$__edge",
                    None => "$__event",
                };
                let args = std::iter::once(event.expr).chain(event.iff).collect();
                marker(name, args, event.span)
            })
            .collect();
        if terms.len() == 1 {
            terms.remove(0)
        } else {
            marker("$__event_or", terms, self.span_from(start))
        }
    }

    /// §8.7/A.2.4: `class_new` (`new`, `new(args)`, `new src`,
    /// `Class::new(args)`) is not an expression — it appears only as an
    /// assignment right-hand side or a declaration initializer, where the
    /// left-hand side determines the type. A member selected on it
    /// (`(new txn).set_addr(7)`) therefore has no legal meaning; it used
    /// to parse and evaluate to a null handle.
    fn diagnose_class_new_receiver(&mut self, lhs: &Expression) {
        // §5.6.1: parse_identifier strips the backslash from an escaped
        // identifier, but its source span still includes it.
        fn keyword(id: &crate::ast::Identifier) -> bool {
            id.name == "new" && id.span.end.checked_sub(id.span.start) == Some(3)
        }
        fn is_class_new(e: &Expression) -> bool {
            match &e.kind {
                ExprKind::Paren(inner) => is_class_new(inner),
                ExprKind::ShallowCopy { .. } => true,
                ExprKind::Ident(h) => h.path.len() == 1 && keyword(&h.path[0].name),
                ExprKind::MemberAccess(bx) => keyword(&bx.member),
                ExprKind::Call(bx) => is_class_new(&bx.func),
                _ => false,
            }
        }
        if crate::strict_checks() && is_class_new(lhs) {
            self.diagnostics.push(Diagnostic::error(
                "a class constructor ('new') is not an expression and cannot \
                 be the receiver of a member select (IEEE 1800 §8.7)",
                lhs.span,
            ));
        }
    }

    pub(super) fn parse_call_args(&mut self) -> Vec<Expression> {
        self.parse_call_args_inner(false)
    }

    pub(super) fn parse_call_args_inner(&mut self, sampled_clock: bool) -> Vec<Expression> {
        let mut args = Vec::new();
        self.expect(TokenKind::LParen);
        if self.at(TokenKind::RParen) {
            self.bump();
            return args;
        }
        let previous = std::mem::replace(&mut self.in_call_argument, true);
        loop {
            if self.at(TokenKind::RParen) || self.at(TokenKind::Eof) {
                break;
            }

            let start = self.current_span().start;
            if self.at(TokenKind::Comma) {
                // Empty argument: foo(a, , b)
                args.push(Expression::new(ExprKind::Empty, self.span_from(start)));
            } else if (self.is_data_type_keyword()
                && matches!(self.peek_kind(), TokenKind::RParen | TokenKind::Comma))
                // IEEE 1800-2023 §8.17: `super.new(default)` forwards the
                // enclosing constructor's arguments. Kept as an identifier
                // spelled by the keyword (no user name can be `default`);
                // the elaborator expands it to the formals.
                || (crate::is_sv2023()
                    && self.at(TokenKind::KwDefault)
                    && self.peek_kind() == TokenKind::RParen)
            {
                // §20.6.2: a bare built-in type keyword as a call argument, e.g.
                // `$bits(integer)` / `$bits(byte)`. The expression grammar can't
                // parse a lone type keyword, so capture it as an Ident carrying
                // the type name — `$bits`/`$size` map it to the type's width.
                let tok = self.bump();
                let span = self.token_span(tok);
                let ident = HierarchicalIdentifier {
                    root: None,
                    module_scoped: false,
                    path: vec![HierPathSegment {
                        name: Identifier {
                            name: self.token_text(tok).into_owned(),
                            span,
                        },
                        selects: Vec::new(),
                        scoped: false,
                    }],
                    span,
                    cached_signal_id: crate::ast::cache::SignalCache::new(None),
                    cached_resolved_name: crate::ast::cache::NameCache::new(),
                    bound: crate::ast::binding::Bound::UNSET,
                };
                args.push(Expression::new(
                    ExprKind::Ident(Box::new(ident)),
                    self.span_from(start),
                ));
            } else if self.eat(TokenKind::Dot).is_some() {
                let name = self.parse_binding_name();
                let expr = if self.eat(TokenKind::LParen).is_some() {
                    let e = if self.in_sva_seq && !sampled_clock && self.at_event_actual() {
                        Some(Box::new(self.parse_event_actual()))
                    } else if !self.at(TokenKind::RParen) {
                        Some(Box::new(self.parse_expression()))
                    } else {
                        None
                    };
                    self.expect(TokenKind::RParen);
                    e
                } else {
                    None
                };
                args.push(Expression::new(
                    ExprKind::NamedArg(Box::new(NamedArgData { name, expr })),
                    self.span_from(start),
                ));
            } else if self.in_sva_seq && !sampled_clock && self.at_event_actual() {
                args.push(self.parse_event_actual());
            } else {
                // §16.9.3: arguments are expressions even inside a property;
                // an explicit @ clock is a sampled-function argument here.
                let saved_sva = self.in_sva_seq;
                self.in_sva_seq = saved_sva && !(sampled_clock && self.at(TokenKind::At));
                args.push(self.parse_expression());
                self.in_sva_seq = saved_sva;
            }

            if self.eat(TokenKind::Comma).is_none() {
                // Check if we have a trailing comma before the closing paren: foo(a,)
                // In SV this is valid and means an empty trailing argument.
                break;
            } else if self.at(TokenKind::RParen) {
                // Trailing comma case
                args.push(Expression::new(
                    ExprKind::Empty,
                    self.span_from(self.current_span().start),
                ));
                break;
            }
        }
        self.expect(TokenKind::RParen);
        self.in_call_argument = previous;
        compact_syntax_list(args)
    }

    /// Parse a hierarchical identifier (handles pkg::name and obj.member).
    /// Handles internal indices [expr] as well (e.g. successors[s].m_predecessors).
    /// §A.8.3 `mintypmax_expression`: after its first expression, an
    /// optional `: typ : max` tail. The typical value is the one used, as by
    /// the reference simulator's default. Not inside a constraint, where a
    /// parenthesized expression is never a min:typ:max triple.
    /// An assignment-operator tail after a parenthesised operand: `(a = b)`,
    /// `(a += 1)`; `inner` unchanged when no assignment operator follows.
    fn parse_paren_assign_tail(&mut self, inner: Expression, start: u32) -> Expression {
        if self.at_any(&[
            TokenKind::Assign,
            TokenKind::PlusAssign,
            TokenKind::MinusAssign,
            TokenKind::StarAssign,
            TokenKind::SlashAssign,
            TokenKind::PercentAssign,
            TokenKind::AndAssign,
            TokenKind::OrAssign,
            TokenKind::XorAssign,
            TokenKind::ShiftLeftAssign,
            TokenKind::ShiftRightAssign,
            TokenKind::ArithShiftLeftAssign,
            TokenKind::ArithShiftRightAssign,
        ]) {
            let op_kind = self.current_kind().clone();
            self.bump();
            let rhs = self.parse_expression();
            let span = self.span_from(start);
            let rvalue = match op_kind {
                TokenKind::PlusAssign => Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::Add,
                        left: Box::new(inner.clone()),
                        right: Box::new(rhs),
                    },
                    span,
                ),
                TokenKind::MinusAssign => Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::Sub,
                        left: Box::new(inner.clone()),
                        right: Box::new(rhs),
                    },
                    span,
                ),
                TokenKind::StarAssign => Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::Mul,
                        left: Box::new(inner.clone()),
                        right: Box::new(rhs),
                    },
                    span,
                ),
                TokenKind::SlashAssign => Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::Div,
                        left: Box::new(inner.clone()),
                        right: Box::new(rhs),
                    },
                    span,
                ),
                TokenKind::PercentAssign => Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::Mod,
                        left: Box::new(inner.clone()),
                        right: Box::new(rhs),
                    },
                    span,
                ),
                TokenKind::AndAssign => Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::BitAnd,
                        left: Box::new(inner.clone()),
                        right: Box::new(rhs),
                    },
                    span,
                ),
                TokenKind::OrAssign => Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::BitOr,
                        left: Box::new(inner.clone()),
                        right: Box::new(rhs),
                    },
                    span,
                ),
                TokenKind::XorAssign => Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::BitXor,
                        left: Box::new(inner.clone()),
                        right: Box::new(rhs),
                    },
                    span,
                ),
                TokenKind::ShiftLeftAssign => Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::ShiftLeft,
                        left: Box::new(inner.clone()),
                        right: Box::new(rhs),
                    },
                    span,
                ),
                TokenKind::ShiftRightAssign => Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::ShiftRight,
                        left: Box::new(inner.clone()),
                        right: Box::new(rhs),
                    },
                    span,
                ),
                TokenKind::ArithShiftLeftAssign => Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::ArithShiftLeft,
                        left: Box::new(inner.clone()),
                        right: Box::new(rhs),
                    },
                    span,
                ),
                TokenKind::ArithShiftRightAssign => Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::ArithShiftRight,
                        left: Box::new(inner.clone()),
                        right: Box::new(rhs),
                    },
                    span,
                ),
                _ => rhs,
            };
            Expression::new(
                ExprKind::AssignExpr {
                    lvalue: Box::new(inner),
                    rvalue: Box::new(rvalue),
                },
                span,
            )
        } else {
            inner
        }
    }

    /// IEEE 1800-2023 §A.8.3 `mintypmax_expression`: `min:typ:max`. The
    /// `+mindelays/+typdelays/+maxdelays` CLI selection (via `delay_select()`,
    /// the same knob the specify-path parser uses) picks which element is
    /// kept; default is `typ`. Without two colons (or outside a mintypmax
    /// position) `first` is returned as-is.
    pub(super) fn parse_mintypmax_rest(&mut self, first: Expression) -> Expression {
        if self.in_constraint || !self.at(TokenKind::Colon) {
            return first;
        }
        self.bump();
        let typ = self.parse_expression();
        if !self.at(TokenKind::Colon) {
            return typ;
        }
        self.bump();
        let max = self.parse_expression();
        match crate::delay_select() {
            0 => first, // +mindelays
            2 => max,   // +maxdelays
            _ => typ,   // +typdelays / default
        }
    }

    pub(super) fn parse_hierarchical_identifier(&mut self) -> HierarchicalIdentifier {
        let start = self.current_span().start;
        // §8.15: `this.super.x` is `super.x`.
        if self.at(TokenKind::KwThis)
            && self.peek_kind() == TokenKind::Dot
            && self.peek_kind_n(2) == TokenKind::KwSuper
        {
            self.bump();
            self.bump();
        }
        // IEEE 1800-2023 §23.6: `$root`, `$unit`, `local::`-style roots can
        // start a hierarchical reference. `$root.foo.bar` shows up frequently
        // in cv32e40p macros expanding to absolute paths.
        let id = if self.at(TokenKind::KwThis)
            || self.at(TokenKind::KwSuper)
            || self.at(TokenKind::SystemIdentifier)
        {
            let tok = self.bump();
            Identifier {
                name: self.token_text(tok).into_owned(),
                span: self.token_span(tok),
            }
        } else {
            self.parse_identifier()
        };
        let mut path = vec![HierPathSegment {
            name: id,
            selects: Vec::new(),
            scoped: false,
        }];

        loop {
            if self.at(TokenKind::Dot) {
                self.bump();
                let member = self.parse_binding_name();
                path.push(HierPathSegment {
                    name: member,
                    selects: Vec::new(),
                    scoped: false,
                });
            } else if self.at(TokenKind::DoubleColon) {
                self.bump();
                // §8.8: `Class::new` typed-constructor reference — `new` is a
                // keyword but names the constructor here.
                let member = if self.at(TokenKind::KwNew) {
                    let tok = self.bump();
                    self.diagnose_constructor_argument(self.token_span(tok));
                    crate::ast::Identifier {
                        name: "new".to_string(),
                        span: self.token_span(tok),
                    }
                } else {
                    self.parse_identifier()
                };
                path.push(HierPathSegment {
                    name: member,
                    selects: Vec::new(),
                    scoped: true,
                });
            } else if self.at(TokenKind::LBracket) {
                // Peek after the balanced bracket
                let mut p = self.pos + 1;
                let mut depth = 1;
                while depth > 0 && p < self.tokens.len() {
                    if self.tokens[p].kind == TokenKind::LBracket {
                        depth += 1;
                    } else if self.tokens[p].kind == TokenKind::RBracket {
                        depth -= 1;
                    }
                    p += 1;
                }
                if let Some(t) = self.tokens.get(p) {
                    if t.kind == TokenKind::Dot
                        || t.kind == TokenKind::DoubleColon
                        || t.kind == TokenKind::LBracket
                    {
                        // It's an internal index, consume it
                        self.bump();
                        let idx = self.parse_expression();
                        self.expect(TokenKind::RBracket);
                        if let Some(last) = path.last_mut() {
                            last.selects.push(idx);
                        }
                        continue;
                    }
                }
                break;
            } else {
                break;
            }
        }
        HierarchicalIdentifier {
            root: None,
            module_scoped: false,
            path,
            span: self.span_from(start),
            cached_signal_id: crate::ast::cache::SignalCache::new(None),
            cached_resolved_name: crate::ast::cache::NameCache::new(),
            bound: crate::ast::binding::Bound::UNSET,
        }
    }
    /// §A.2.2.3 `delay_value` after a bare `#`: a number, a time literal or an
    /// identifier — one primary. Parsed as a full expression, the terminal
    /// list of `and #6 (q, a, b);` or `buf #d (o, i);` became the arguments
    /// of a call.
    pub(super) fn parse_delay_value(&mut self) -> Expression {
        let start = self.current_span().start;
        match self.current_kind() {
            TokenKind::IntegerLiteral | TokenKind::RealLiteral | TokenKind::TimeLiteral => {
                let tok = self.bump();
                let num = parse_number_literal(&self.token_text(tok));
                Expression::new(ExprKind::Number(Box::new(num)), self.span_from(start))
            }
            TokenKind::Identifier
                if !matches!(self.peek_kind(), TokenKind::DoubleColon | TokenKind::Dot) =>
            {
                let id = self.parse_identifier();
                let hier = HierarchicalIdentifier {
                    root: None,
                    module_scoped: false,
                    path: vec![HierPathSegment {
                        name: id,
                        selects: Vec::new(),
                        scoped: false,
                    }],
                    span: self.span_from(start),
                    cached_signal_id: crate::ast::cache::SignalCache::new(None),
                    cached_resolved_name: crate::ast::cache::NameCache::new(),
                    bound: crate::ast::binding::Bound::UNSET,
                };
                Expression::new(ExprKind::Ident(Box::new(hier)), self.span_from(start))
            }
            _ => self.parse_expr_bp(3),
        }
    }

    /// Handles indices [expr] as well.
    pub(super) fn parse_hierarchical_identifier_expr(&mut self) -> Expression {
        let start = self.current_span().start;
        let id = self.parse_identifier();
        let hier = HierarchicalIdentifier {
            root: None,
            module_scoped: false,
            path: vec![HierPathSegment {
                name: id,
                selects: Vec::new(),
                scoped: false,
            }],
            span: self.span_from(start),
            cached_signal_id: crate::ast::cache::SignalCache::new(None),
            cached_resolved_name: crate::ast::cache::NameCache::new(),
            bound: crate::ast::binding::Bound::UNSET,
        };
        let mut res = Expression::new(ExprKind::Ident(Box::new(hier)), self.span_from(start));

        loop {
            if self.at(TokenKind::Dot) {
                self.bump();
                let member = self.parse_binding_name();
                res = Expression::new(
                    ExprKind::MemberAccess(Box::new(MemberAccessData {
                        expr: Box::new(res),
                        member,
                        scoped: false,
                    })),
                    self.span_from(start),
                );
            } else if self.at(TokenKind::DoubleColon) {
                self.bump();
                let member = self.parse_identifier();
                res = Expression::new(
                    ExprKind::MemberAccess(Box::new(MemberAccessData {
                        expr: Box::new(res),
                        member,
                        scoped: true,
                    })),
                    self.span_from(start),
                );
            } else if self.at(TokenKind::LBracket) {
                self.bump();
                let idx = self.parse_expression();
                self.expect(TokenKind::RBracket);
                res = Expression::new(
                    ExprKind::Index {
                        expr: Box::new(res),
                        index: Box::new(idx),
                    },
                    self.span_from(start),
                );
            } else {
                break;
            }
        }
        res
    }
    /// §16.9.2 cycle-delay range after `##`: `[m:n]`, `[m:$]`, `[*]`
    /// (= `[0:$]`), `[+]` (= `[1:$]`) or a single `[n]`. The opening `[` is
    /// current. Returns `Range(lo, hi)` (an unbounded `hi` is `Dollar`), or
    /// the bare count for `[n]`.
    /// §16.7 `## constant_primary`: the delay count of `##N`. A name is the
    /// count even when `(` follows (`##N (x)`, `##pkg::N (x)`): the
    /// parenthesis starts the next sequence, not a call (#609).
    fn parse_sva_delay_count(&mut self) -> Expression {
        let start = self.current_span().start;
        self.sva_delay_count = true;
        let mut count = self.parse_prefix();
        while matches!(
            count.kind,
            ExprKind::Ident(_) | ExprKind::MemberAccess(_)
        ) && self.at(TokenKind::DoubleColon)
            && matches!(
                self.peek_kind(),
                TokenKind::Identifier | TokenKind::EscapedIdentifier
            )
        {
            self.bump(); // ::
            let member = self.parse_identifier();
            count = Expression::new(
                ExprKind::MemberAccess(Box::new(MemberAccessData {
                    expr: Box::new(count),
                    member,
                    scoped: true,
                })),
                self.span_from(start),
            );
        }
        count
    }

    fn parse_sva_delay_range(&mut self, start: u32) -> Expression {
        let mk_num = |this: &Self, v: &str| {
            Expression::new(
                ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::Integer {
                    size: None,
                    signed: false,
                    base: crate::ast::expr::NumberBase::Decimal,
                    value: v.to_string(),
                    cached_val: crate::ast::cache::LiteralCache::new(None),
                })),
                this.span_from(start),
            )
        };
        self.bump(); // `[`
        let (lo, hi) = if self.at(TokenKind::Star) {
            self.bump();
            (
                mk_num(self, "0"),
                Some(Expression::new(ExprKind::Dollar, self.span_from(start))),
            )
        } else if self.at(TokenKind::Plus) {
            self.bump();
            (
                mk_num(self, "1"),
                Some(Expression::new(ExprKind::Dollar, self.span_from(start))),
            )
        } else {
            let lo = self.parse_expr_bp(0);
            let hi = if self.eat(TokenKind::Colon).is_some() {
                Some(self.parse_expr_bp(0))
            } else {
                None
            };
            (lo, hi)
        };
        while !self.at(TokenKind::RBracket) && !self.at(TokenKind::Eof) {
            self.bump();
        }
        let _ = self.eat(TokenKind::RBracket);
        match hi {
            Some(hi) => Expression::new(
                ExprKind::Range(Box::new(lo), Box::new(hi)),
                self.span_from(start),
            ),
            None => lo,
        }
    }

    /// §16.5 / Annex A.6.5: assertions use the same event-expression
    /// grammar as procedural event controls, including or/comma lists.
    pub(super) fn parse_sva_clock_event(&mut self) -> Vec<crate::ast::stmt::EventExpr> {
        let previous = self.in_sva_seq;
        self.in_sva_seq = false;
        let events = if self.eat(TokenKind::LParen).is_some() {
            let events = self.parse_event_expression_list();
            self.expect(TokenKind::RParen);
            events
        } else {
            self.parse_event_expression_term()
        };
        self.in_sva_seq = previous;
        events
    }

    /// A decimal integer literal for a lowered SVA form.
    fn sva_int(v: &str, span: Span) -> Expression {
        Expression::new(
            ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::Integer {
                size: None,
                signed: false,
                base: crate::ast::expr::NumberBase::Decimal,
                value: v.to_string(),
                cached_val: crate::ast::cache::LiteralCache::new(None),
            })),
            span,
        )
    }

    fn sva_bin(op: BinaryOp, left: Expression, right: Expression, span: Span) -> Expression {
        Expression::new(
            ExprKind::Binary {
                op,
                left: Box::new(left),
                right: Box::new(right),
            },
            span,
        )
    }

    fn sva_not(operand: Expression, span: Span) -> Expression {
        Expression::new(
            ExprKind::Unary {
                op: UnaryOp::LogNot,
                operand: Box::new(operand),
            },
            span,
        )
    }

    /// §16.12.11 / §16.12.13: `always [m:n] p`, `s_always [m:n] p`,
    /// `eventually [m:n] p` and `s_eventually [m:n] p` (also `[m:$]` for
    /// `always` and `s_eventually`), lowered onto forms the assertion engine
    /// already runs:
    ///
    /// ```text
    /// eventually [m:n] s    ==  weak(##[m:n] s)
    /// s_eventually [m:n] s  ==  strong(##[m:n] s)
    /// always [m:n] b        ==  weak(##m b[*n-m+1])
    /// s_always [m:n] b      ==  strong(##m b[*n-m+1])
    /// always [m:$] b        ==  (1 ##m 1) |-> always b
    /// ```
    ///
    /// The `always` forms take a Boolean operand and the `eventually` forms a
    /// sequence. Other operands are reported, not run with other semantics.
    /// The keyword is current and `[` follows it.
    fn parse_sva_ranged_operator(&mut self) -> Expression {
        let start = self.current_span().start;
        let kind = self.current_kind();
        let word = match kind {
            TokenKind::KwEventually => "eventually",
            TokenKind::KwS_eventually => "s_eventually",
            TokenKind::KwAlways => "always",
            _ => "s_always",
        };
        self.bump();
        self.bump(); // `[`
        let lo = self.parse_expr_bp(0);
        let hi = if self.eat(TokenKind::Colon).is_some() {
            self.parse_expr_bp(0)
        } else {
            lo.clone()
        };
        self.expect(TokenKind::RBracket);
        let unbounded = matches!(hi.kind, ExprKind::Dollar);
        let operand = self.parse_expr_bp(SVA_PROPERTY_OPERAND);
        let span = self.span_from(start);
        let operand = match kind {
            TokenKind::KwAlways | TokenKind::KwS_always => Self::sva_boolean_property(operand),
            _ => operand,
        };
        match kind {
            TokenKind::KwEventually | TokenKind::KwS_eventually => {
                if kind == TokenKind::KwEventually && unbounded {
                    self.error(
                        "`eventually` needs a bounded range, `eventually [m:n] p` (IEEE 1800-2017 §16.12.13)"
                            .to_string(),
                    );
                }
                if Self::sva_property_ast(&operand) {
                    self.error(format!(
                        "`{word} [m:n]` of a property is not supported; only of a sequence or Boolean (IEEE 1800-2017 §16.12.13)"
                    ));
                }
                let range = Expression::new(ExprKind::Range(Box::new(lo), Box::new(hi)), span);
                let delayed = Self::sva_bin(BinaryOp::HashHash, range, operand, span);
                let marker = if kind == TokenKind::KwS_eventually {
                    "$sva_strong"
                } else {
                    "$sva_weak"
                };
                Self::sva_marker(marker, vec![delayed], span)
            }
            _ => {
                if Self::sva_temporal_ast(&operand) {
                    self.error(format!(
                        "`{word} [m:n]` of a sequence or property is not supported; only of a Boolean (IEEE 1800-2017 §16.12.11)"
                    ));
                }
                if unbounded {
                    if kind == TokenKind::KwS_always {
                        self.error(
                            "`s_always` needs a bounded range, `s_always [m:n] p` (IEEE 1800-2017 §16.12.11)"
                                .to_string(),
                        );
                    }
                    // The antecedent `1 ##m 1` ends at the m-th tick, where
                    // `always b` starts.
                    let tick =
                        Self::sva_bin(BinaryOp::HashHash, lo, Self::sva_int("1", span), span);
                    let ante =
                        Self::sva_bin(BinaryOp::SeqAnd, Self::sva_int("1", span), tick, span);
                    let always = Expression::new(
                        ExprKind::Unary {
                            op: UnaryOp::SAlways,
                            operand: Box::new(operand),
                        },
                        span,
                    );
                    return Self::sva_bin(BinaryOp::OrMinusArrow, ante, always, span);
                }
                let width = Self::sva_bin(
                    BinaryOp::Add,
                    Self::sva_bin(BinaryOp::Sub, hi, lo.clone(), span),
                    Self::sva_int("1", span),
                    span,
                );
                let rep =
                    Self::sva_marker("$sva_rep_consec", vec![operand, width.clone(), width], span);
                let delayed = Self::sva_bin(BinaryOp::HashHash, lo, rep, span);
                let marker = if kind == TokenKind::KwS_always {
                    "$sva_strong"
                } else {
                    "$sva_weak"
                };
                Self::sva_marker(marker, vec![delayed], span)
            }
        }
    }

    /// `e` with each `and`, `or` and `|->` of Boolean operands written as the
    /// Boolean it is at one clock tick. A property built from these alone is
    /// decided within the tick, so `always [m:n]` can repeat it.
    fn sva_boolean_property(e: Expression) -> Expression {
        let span = e.span;
        match e.kind {
            ExprKind::Paren(x) => {
                Expression::new(ExprKind::Paren(Box::new(Self::sva_boolean_property(*x))), span)
            }
            ExprKind::Binary { op, left, right }
                if matches!(op, BinaryOp::SvaAnd | BinaryOp::SeqOr | BinaryOp::OrMinusArrow) =>
            {
                let left = Self::sva_boolean_property(*left);
                let right = Self::sva_boolean_property(*right);
                if Self::sva_temporal_ast(&left) || Self::sva_temporal_ast(&right) {
                    return Self::sva_bin(op, left, right, span);
                }
                match op {
                    BinaryOp::SvaAnd => Self::sva_bin(BinaryOp::LogAnd, left, right, span),
                    BinaryOp::SeqOr => Self::sva_bin(BinaryOp::LogOr, left, right, span),
                    // An antecedent that is x does not match.
                    _ => {
                        let unmatched = Self::sva_bin(
                            BinaryOp::CaseNeq,
                            Self::sva_not(left, span),
                            Self::sva_int("0", span),
                            span,
                        );
                        Self::sva_bin(BinaryOp::LogOr, unmatched, right, span)
                    }
                }
            }
            kind => Expression::new(kind, span),
        }
    }

    /// §16.12.16 `case (e) item {, item} : p; ... [default [:] p;] endcase`,
    /// lowered like the property `if`: each item's property is guarded by its
    /// match and by no earlier item matching, and the arms are joined by the
    /// property `and`:
    ///
    /// ```text
    /// case (s) e1: p1; default: pd; endcase
    ///     ==  (s === e1 |-> p1) and (!(s === e1) |-> pd)
    /// ```
    ///
    /// With no item matching and no default, the property holds vacuously.
    fn parse_sva_property_case(&mut self) -> Expression {
        let start = self.current_span().start;
        self.bump(); // `case`
        self.expect(TokenKind::LParen);
        let sel = self.parse_expr_bp(0);
        self.expect(TokenKind::RParen);
        let mut matched: Option<Expression> = None;
        let mut arms: Vec<Expression> = Vec::new();
        let mut default: Option<Expression> = None;
        while !self.at(TokenKind::KwEndcase) && !self.at(TokenKind::Eof) {
            if self.eat(TokenKind::KwDefault).is_some() {
                let _ = self.eat(TokenKind::Colon);
                let p = self.parse_expr_bp(0);
                self.expect(TokenKind::Semicolon);
                if default.is_some() {
                    self.error(
                        "a property case has more than one default item (IEEE 1800-2017 §16.12.16)"
                            .to_string(),
                    );
                }
                default = Some(p);
                continue;
            }
            let mut cond: Option<Expression> = None;
            loop {
                let item = self.parse_expr_bp(0);
                let span = self.span_from(start);
                let eq = Self::sva_bin(BinaryOp::CaseEq, sel.clone(), item, span);
                cond = Some(match cond {
                    None => eq,
                    Some(c) => Self::sva_bin(BinaryOp::LogOr, c, eq, span),
                });
                if self.eat(TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect(TokenKind::Colon);
            let p = self.parse_expr_bp(0);
            self.expect(TokenKind::Semicolon);
            let span = self.span_from(start);
            let Some(cond) = cond else { break };
            let guard = match &matched {
                None => cond.clone(),
                Some(m) => Self::sva_bin(
                    BinaryOp::LogAnd,
                    Self::sva_not(m.clone(), span),
                    cond.clone(),
                    span,
                ),
            };
            arms.push(Self::sva_bin(BinaryOp::OrMinusArrow, guard, p, span));
            matched = Some(match matched {
                None => cond,
                Some(m) => Self::sva_bin(BinaryOp::LogOr, m, cond, span),
            });
        }
        self.expect(TokenKind::KwEndcase);
        let span = self.span_from(start);
        if let Some(p) = default {
            arms.push(match matched {
                None => p,
                Some(m) => Self::sva_bin(BinaryOp::OrMinusArrow, Self::sva_not(m, span), p, span),
            });
        }
        arms.into_iter()
            .reduce(|a, b| Self::sva_bin(BinaryOp::SvaAnd, a, b, span))
            .unwrap_or_else(|| Self::sva_int("1", span))
    }

    /// Whether an expression uses a property operator, not only sequence
    /// operators: a lowering through `##[m:n]` cannot take it.
    fn sva_property_ast(e: &Expression) -> bool {
        match &e.kind {
            ExprKind::Paren(x) => Self::sva_property_ast(x),
            ExprKind::Binary { op, left, right } => {
                matches!(
                    op,
                    BinaryOp::OrMinusArrow
                        | BinaryOp::OrFatArrow
                        | BinaryOp::Iff
                        | BinaryOp::Until
                        | BinaryOp::SUntil
                ) || Self::sva_property_ast(left)
                    || Self::sva_property_ast(right)
            }
            ExprKind::Unary { op, operand } => {
                matches!(op, UnaryOp::SEventually | UnaryOp::SAlways)
                    || (matches!(op, UnaryOp::LogNot) && Self::sva_temporal_ast(operand))
                    || Self::sva_property_ast(operand)
            }
            ExprKind::SystemCall(bx_system_call) => { let name = &bx_system_call.name; matches!(
                name.as_str(),
                "$sva_follow_overlap"
                    | "$sva_follow_nonoverlap"
                    | "$sva_strong"
                    | "$sva_weak"
                    | "$sva_not"
                    | "$sva_implies"
                    | "$sva_accept_on"
                    | "$sva_reject_on"
                    | "$sva_sync_accept_on"
                    | "$sva_sync_reject_on"
            ) },
            _ => false,
        }
    }

    /// §16.12.14 `accept_on (b) p` and its kin; the keyword is current.
    fn parse_sva_abort(&mut self) -> Expression {
        let start = self.current_span().start;
        let (word, marker) = match self.current_kind() {
            TokenKind::KwAccept_on => ("accept_on", "$sva_accept_on"),
            TokenKind::KwReject_on => ("reject_on", "$sva_reject_on"),
            TokenKind::KwSync_accept_on => ("sync_accept_on", "$sva_sync_accept_on"),
            _ => ("sync_reject_on", "$sva_sync_reject_on"),
        };
        self.bump();
        if self.eat(TokenKind::LParen).is_none() {
            self.error(format!(
                "`{word}` needs its abort condition in parentheses, `{word} (b) p` (IEEE 1800-2017 §16.12.14)"
            ));
        }
        let cond = self.parse_expr_bp(0);
        self.expect(TokenKind::RParen);
        let body = self.parse_expr_bp(SVA_PROPERTY_OPERAND);
        Self::sva_marker(marker, vec![cond, body], self.span_from(start))
    }

    /// Wrap a sequence in a marker the assertion engine recognises
    /// (`$sva_rep_consec(s, lo, hi)`, `$sva_first_match(s)`, ...).
    fn sva_marker(name: &str, args: Vec<Expression>, span: Span) -> Expression {
        Expression::new(
            ExprKind::SystemCall(Box::new(SystemCallData {
                name: name.to_string(),
                args,
            })),
            span,
        )
    }

    /// Whether an expression uses a sequence or property operator, so an
    /// `and` built over it must be the property `and` (§16.12.12).
    fn sva_temporal_ast(e: &Expression) -> bool {
        match &e.kind {
            ExprKind::Binary { op, left, right } => {
                matches!(
                    op,
                    BinaryOp::HashHash
                        | BinaryOp::SeqAnd
                        | BinaryOp::Throughout
                        | BinaryOp::Within
                        | BinaryOp::Until
                        | BinaryOp::SUntil
                        | BinaryOp::Intersect
                        | BinaryOp::SvaAnd
                        | BinaryOp::SeqOr
                        | BinaryOp::OrMinusArrow
                        | BinaryOp::OrFatArrow
                ) || Self::sva_temporal_ast(left)
                    || Self::sva_temporal_ast(right)
            }
            ExprKind::Unary { op, operand } => {
                matches!(
                    op,
                    UnaryOp::HashHash | UnaryOp::SEventually | UnaryOp::SAlways
                ) || Self::sva_temporal_ast(operand)
            }
            ExprKind::Paren(x) => Self::sva_temporal_ast(x),
            ExprKind::SystemCall(bx_system_call1) => { let name = &bx_system_call1.name; name.starts_with("$sva_") },
            _ => false,
        }
    }

    fn can_start_tagged_expr(&self) -> bool {
        match self.current_kind() {
            TokenKind::IntegerLiteral
            | TokenKind::RealLiteral
            | TokenKind::TimeLiteral
            | TokenKind::UnbasedUnsizedLiteral
            | TokenKind::StringLiteral
            | TokenKind::TripleStringLiteral
            | TokenKind::Identifier
            | TokenKind::EscapedIdentifier
            | TokenKind::SystemIdentifier
            | TokenKind::KwTagged
            | TokenKind::LBrace
            | TokenKind::LParen
            | TokenKind::ApostropheLBrace
            | TokenKind::Plus
            | TokenKind::Minus
            | TokenKind::LogNot
            | TokenKind::BitNot
            | TokenKind::BitAnd
            | TokenKind::BitOr
            | TokenKind::BitXor
            | TokenKind::BitNand
            | TokenKind::BitNor
            | TokenKind::BitXnor
            | TokenKind::Increment
            | TokenKind::Decrement
            | TokenKind::KwNull
            | TokenKind::KwThis
            | TokenKind::KwSuper
            | TokenKind::Dollar
            | TokenKind::KwInt
            | TokenKind::KwInteger
            | TokenKind::KwBit
            | TokenKind::KwLogic
            | TokenKind::KwReg
            | TokenKind::KwByte
            | TokenKind::KwShortint
            | TokenKind::KwLongint
            | TokenKind::KwTime
            | TokenKind::KwReal
            | TokenKind::KwShortreal
            | TokenKind::KwRealtime
            | TokenKind::KwString
            | TokenKind::KwSigned
            | TokenKind::KwUnsigned => true,
            _ => false,
        }
    }

    fn can_start_tagged_pattern(&self) -> bool {
        matches!(
            self.current_kind(),
            TokenKind::ApostropheLBrace | TokenKind::KwTagged | TokenKind::Dot
        ) || self.can_start_tagged_expr()
    }

    fn lparen_starts_pattern(&self) -> bool {
        let mut off = 1usize;
        while self.peek_kind_n(off) == TokenKind::LParen {
            off += 1;
        }
        matches!(
            self.peek_kind_n(off),
            TokenKind::KwTagged | TokenKind::Dot | TokenKind::ApostropheLBrace
        )
    }

    /// Binding powers of the conditional (`?:`), implication (`->`) and
    /// equivalence (`<->`) operators. Outside an assertion they are the
    /// loosest operators (1 and 2). In a sequence or property they are still
    /// expression operators, and A.2.10 builds every sequence operator
    /// (`##`, a repetition, `and`, `throughout`, ...) on whole
    /// `expression_or_dist` operands, so they move above that band (`##` at
    /// 6/7, a repetition at 8) and below `||` (13), keeping their order and
    /// associativity: `a ##1 x ? b : c` is `a ##1 (x ? b : c)` and
    /// `a -> b [*2]` is `(a -> b) [*2]`.
    fn sva_expr_bp(&self, (l_bp, r_bp): (u8, u8)) -> (u8, u8) {
        if self.in_sva_seq {
            (l_bp + 8, r_bp + 8)
        } else {
            (l_bp, r_bp)
        }
    }

    fn infix_bp(&self, no_arrow: bool) -> Option<(BinaryOp, u8, u8)> {
        let kind = self.current_kind();
        match kind {
            TokenKind::OrMinusArrow => Some((BinaryOp::OrMinusArrow, 1, 1)),
            TokenKind::OrFatArrow => Some((BinaryOp::OrFatArrow, 1, 1)),
            // §16.9 Table 16-3: `##` binds looser than every expression
            // operator and tighter than the sequence `and` / `or` /
            // `intersect` / `throughout`, so `a ##1 b == c` is
            // `a ##1 (b == c)` and `a ##1 b and c ##1 d` joins the two
            // concatenations. The expression operators sit at 13 and above.
            TokenKind::HashHash => Some((BinaryOp::HashHash, 6, 7)),
            TokenKind::KwIff => Some((BinaryOp::Iff, 1, 2)),
            // LRM §16.9 sequence operators. Low precedence (just above
            // `|->`/`|=>`) so a property `a |-> (b throughout c)` parses
            // the way the parens suggest. `intersect`/sequence-`and`/`or`
            // bind tighter than `throughout`/`within`/`until`.
            TokenKind::KwThroughout => Some((BinaryOp::Throughout, 2, 3)),
            TokenKind::KwWithin => Some((BinaryOp::Within, 2, 3)),
            TokenKind::KwUntil => Some((BinaryOp::Until, 2, 3)),
            TokenKind::KwS_until => Some((BinaryOp::SUntil, 2, 3)),
            // §16.12.12 `until_with` / `s_until_with`: rewritten to
            // `until` / `s_until` over `(left and right)` by the infix loop.
            TokenKind::KwUntil_with => Some((BinaryOp::Until, 2, 3)),
            TokenKind::KwS_until_with => Some((BinaryOp::SUntil, 2, 3)),
            TokenKind::KwIntersect => Some((BinaryOp::Intersect, 5, 6)),
            // §16.9 sequence `and`/`or` — only inside a property/sequence body
            // (the `in_sva_seq` flag), else `or` is an event-list separator and
            // `and` a gate primitive. Bind just above intersect/below throughout.
            TokenKind::KwAnd if self.in_sva_seq => Some((BinaryOp::SvaAnd, 4, 5)),
            TokenKind::KwOr if self.in_sva_seq => Some((BinaryOp::SeqOr, 3, 4)),
            // Logical implication / equivalence (IEEE 1800-2017 Table
            // 11-2): lowest-precedence binary ops — below `||` and below the
            // ternary — and BOTH right-associative. `a -> (b ? c : d)` and
            // `a <-> (b ? c : d)` nest the ternary in the RHS, which requires
            // `r_bp` not to exceed the ternary's binding power; using the same
            // `(2, 1)` for <-> as for -> (was `(1, 2)`, a left-associative
            // tighter-on-the-right bound that forced `(a <-> b) ? c : d`)
            // (issue #2026 #1).
            TokenKind::Arrow if !no_arrow => {
                let (l_bp, r_bp) = self.sva_expr_bp((2, 1));
                Some((BinaryOp::LogImplies, l_bp, r_bp))
            }
            TokenKind::LogEquiv => {
                let (l_bp, r_bp) = self.sva_expr_bp((2, 1));
                Some((BinaryOp::LogEquiv, l_bp, r_bp))
            }
            TokenKind::LogOr => Some((BinaryOp::LogOr, 13, 14)),
            TokenKind::LogAnd => Some((BinaryOp::LogAnd, 15, 16)),
            TokenKind::BitOr => Some((BinaryOp::BitOr, 17, 18)),
            TokenKind::BitXor => Some((BinaryOp::BitXor, 19, 20)),
            TokenKind::BitXnor => Some((BinaryOp::BitXnor, 19, 20)),
            TokenKind::BitAnd => Some((BinaryOp::BitAnd, 21, 22)),
            TokenKind::Eq => Some((BinaryOp::Eq, 23, 24)),
            TokenKind::Neq => Some((BinaryOp::Neq, 23, 24)),
            TokenKind::CaseEq => Some((BinaryOp::CaseEq, 23, 24)),
            TokenKind::CaseNeq => Some((BinaryOp::CaseNeq, 23, 24)),
            TokenKind::WildcardEq => Some((BinaryOp::WildcardEq, 23, 24)),
            TokenKind::WildcardNeq => Some((BinaryOp::WildcardNeq, 23, 24)),
            TokenKind::Lt => Some((BinaryOp::Lt, 25, 26)),
            TokenKind::Gt => Some((BinaryOp::Gt, 25, 26)),
            TokenKind::Leq => Some((BinaryOp::Leq, 25, 26)),
            TokenKind::Geq => Some((BinaryOp::Geq, 25, 26)),
            TokenKind::ShiftLeft => Some((BinaryOp::ShiftLeft, 27, 28)),
            TokenKind::ShiftRight => Some((BinaryOp::ShiftRight, 27, 28)),
            TokenKind::ArithShiftLeft => Some((BinaryOp::ArithShiftLeft, 27, 28)),
            TokenKind::ArithShiftRight => Some((BinaryOp::ArithShiftRight, 27, 28)),
            TokenKind::Plus => Some((BinaryOp::Add, 29, 30)),
            TokenKind::Minus => Some((BinaryOp::Sub, 29, 30)),
            TokenKind::Star => Some((BinaryOp::Mul, 31, 32)),
            TokenKind::Slash => Some((BinaryOp::Div, 31, 32)),
            TokenKind::Percent => Some((BinaryOp::Mod, 31, 32)),
            // §11.3.2: ALL binary operators associate left to right — only
            // the conditional operator is right-associative. `2 ** 3 ** 2`
            // is (2**3)**2 = 64, unlike the right-associative `**` of most
            // general-purpose languages (which gave 512 here).
            TokenKind::DoubleStar => Some((BinaryOp::Power, 33, 34)), // left-assoc
            _ => None,
        }
    }

    /// Attach string-escape diagnostics (from `decode_string_escapes_checked`)
    /// at the given span. `is_error == true` becomes an Error, otherwise an
    /// Info note: an unknown escape is implementation-defined (§5.9), common
    /// in library code (UVM writes `\%m`), and decoded the way the reference
    /// simulator decodes it, which accepts it silently — so it is shown only
    /// on request (`--verbose`), not in every run's transcript.
    fn push_string_escape_diags(&mut self, diags: Vec<(bool, String)>, span: Span) {
        for (is_error, msg) in diags {
            self.diagnostics.push(if is_error {
                Diagnostic::error(msg, span)
            } else {
                Diagnostic {
                    severity: crate::diagnostics::Severity::Info,
                    message: msg,
                    span,
                }
            });
        }
    }
}

fn prefix_bp() -> u8 {
    35
}
fn postfix_bp() -> (u8, ()) {
    (37, ())
}
/// Left binding power of a sequence repetition suffix (`[*n]`, `[=n]`,
/// `[->n]`, `[*]`, `[+]`) and of a sequence operand's `dist`; see the
/// `LBracket` and `KwDist` arms of `parse_expr_bp_ctx`.
const REPETITION_BP: u8 = 8;

fn ternary_bp() -> (u8, u8) {
    // Higher than `->`/`<->` (which sit at (2, 1)) so `a ? b : c -> d` reads
    // `(a ? b : c) -> d` and `a ? b : c <-> d` reads `(a ? b : c) <-> d`,
    // per Table 11-2 where `?:` binds tighter than logical implication/
    // equivalence. The else branch is parsed at this same `l_bp`, so nested
    // ternaries still chain right-associatively (`a ? b : c ? d : e`), and
    // `a -> (b ? c : d)` still nests the ternary in the RHS (`->`'s RHS
    // parses at r_bp=1 <= 3) (issue #2026 #1).
    (3, 1)
}

/// Parse a number literal string into our AST representation.
fn parse_number_literal(text: &str) -> NumberLiteral {
    // Time literal: <number><suffix> where suffix is one of fs/ps/ns/us/ms/s.
    // Stored in ABSOLUTE SECONDS as `NumberLiteral::Time` (LRM §22.7); the
    // simulator converts it against the global tick precision. Kept distinct
    // from a bare numeric delay (scaled by the module timeunit) so relative
    // timing is correct under sub-ns timescales.
    // §5.8: the seconds are the nearest f64 to the literal's decimal value,
    // read in one correctly rounded conversion (`9.2e3`, `1.5e-9`); scaling
    // the mantissa by an inexact `1e-9` rounded twice.
    let time_suffixes: &[(&str, i32)] = &[
        ("fs", -15),
        ("ps", -12),
        ("ns", -9),
        ("us", -6),
        ("ms", -3),
        ("s", 0),
    ];
    for (suf, exp) in time_suffixes {
        if text.ends_with(suf)
            && text.len() > suf.len()
            && text.as_bytes()[text.len() - suf.len() - 1].is_ascii_digit()
        {
            let mantissa = text[..text.len() - suf.len()].replace('_', "");
            if let Ok(m) = mantissa.parse::<f64>() {
                let v = format!("{mantissa}e{exp}")
                    .parse::<f64>()
                    .unwrap_or(m * 10f64.powi(*exp));
                return NumberLiteral::Time(v);
            }
        }
    }
    // Try to parse as real
    if text.contains('.')
        || (text.contains('e') && !text.contains('\''))
        || (text.contains('E') && !text.contains('\''))
    {
        if let Ok(v) = text.replace('_', "").parse::<f64>() {
            return NumberLiteral::Real(v);
        }
    }
    // Based literal
    if let Some(apos) = text.find('\'') {
        let size_str = &text[..apos];
        let size = if size_str.is_empty() {
            None
        } else {
            size_str.replace('_', "").parse().ok()
        };
        let rest = &text[apos + 1..];
        let (signed, rest) = if rest.starts_with('s') || rest.starts_with('S') {
            (true, &rest[1..])
        } else {
            (false, rest)
        };
        let (base, value) = if rest.len() > 1 {
            let b = match rest.as_bytes()[0] {
                b'h' | b'H' => NumberBase::Hex,
                b'b' | b'B' => NumberBase::Binary,
                b'o' | b'O' => NumberBase::Octal,
                b'd' | b'D' => NumberBase::Decimal,
                _ => NumberBase::Decimal,
            };
            (b, rest[1..].to_string())
        } else {
            // `rest` is just the base specifier (e.g. "d", "b", "h", "o") with
            // no value digits — an illegal based literal per §5.7.1. Record the
            // base (so downstream validation reports the right alphabet) and
            // leave the value empty; the caller flags the missing value.
            let b = match rest.as_bytes().first().copied().unwrap_or(0) {
                b'h' | b'H' => NumberBase::Hex,
                b'b' | b'B' => NumberBase::Binary,
                b'o' | b'O' => NumberBase::Octal,
                b'd' | b'D' => NumberBase::Decimal,
                _ => NumberBase::Decimal,
            };
            (b, String::new())
        };
        return NumberLiteral::Integer {
            size,
            signed,
            base,
            value,
            cached_val: crate::ast::cache::LiteralCache::new(None),
        };
    }
    // Plain decimal — signed per Verilog standard (LRM section 5.7.1)
    NumberLiteral::Integer {
        size: None,
        signed: true,
        base: NumberBase::Decimal,
        value: text.replace('_', ""),
        cached_val: crate::ast::cache::LiteralCache::new(None),
    }
}

/// Validate a numeric literal token per IEEE 1800-2017 §5.7. Returns an error
/// message for a malformed literal that the value layer would otherwise coerce
/// to a wrong value; a well-formed literal returns `None`. Only based literals
/// (`<size>'<base><value>`) carry the structure inspected here — plain
/// decimals, reals and time literals have no apostrophe and return `None`.
fn validate_number_literal(text: &str) -> Option<String> {
    let apos = text.find('\'')?;
    // §5.7.1: a size, when present, must be a positive nonzero constant.
    let size_str = text[..apos].trim().replace('_', "");
    if !size_str.is_empty() {
        if let Ok(sz) = size_str.parse::<u128>() {
            if sz == 0 {
                return Some(format!(
                    "size of based literal '{}' must be greater than zero (IEEE 1800-2017 §5.7.1)",
                    text.trim()
                ));
            }
        }
    }
    // Split off an optional signed marker, then the base specifier.
    let rest = &text[apos + 1..];
    let rest = if rest.starts_with('s') || rest.starts_with('S') {
        &rest[1..]
    } else {
        rest
    };
    let base = match rest.as_bytes().first() {
        Some(b) => *b,
        None => return None, // bare `'` (cast operator) — nothing to validate
    };
    // §5.7.1: a decimal literal's value is either digits, OR a single `x`, OR a
    // single `z`/`?` (optionally with `_`) — never multiple, never mixed with
    // numeric digits, never a mix of x and z.
    if matches!(base, b'd' | b'D') {
        let value: String = rest[1..]
            .chars()
            .filter(|c| !c.is_whitespace() && *c != '_')
            .collect();
        let has_xz = value
            .chars()
            .any(|c| matches!(c, 'x' | 'X' | 'z' | 'Z' | '?'));
        if has_xz {
            let single_x = value.len() == 1 && matches!(value.as_bytes()[0], b'x' | b'X');
            let single_z = value.len() == 1 && matches!(value.as_bytes()[0], b'z' | b'Z' | b'?');
            if !single_x && !single_z {
                return Some(format!(
                    "malformed decimal literal '{}': a decimal x/z value must be a single 'x' or a single 'z' (IEEE 1800-2017 §5.7.1)",
                    text.trim()
                ));
            }
        }
    }
    None
}

/// Validate the value digits of a *based* integer literal against its base
/// (IEEE 1800-2017 §5.7.1). Returns `Some(message)` when the literal is
/// illegal: an empty value (`8'd`), or a digit outside the base's alphabet
/// (`4'b2`, `3'o8`, `8'hg`). The scanner accepts any alphanumeric/`?xz_` run as
/// the value, so the base-specific legality check must happen here.
///
/// Tolerances, matching `Value::from_str_radix` and reference simulators:
///  - whitespace between the base and the value is legal (`8'd 6`),
///  - underscores are digit separators,
///  - `x`/`z`/`?` (unknown / high-Z) are legal in every base, including decimal.
fn validate_based_literal_value(base: NumberBase, value: &str) -> Option<String> {
    let digits: String = value
        .chars()
        .filter(|c| !c.is_whitespace() && *c != '_')
        .collect();
    if digits.is_empty() {
        return Some("missing value digits in based number literal".to_string());
    }
    let in_base = |c: char| match base {
        NumberBase::Binary => matches!(c, '0' | '1' | 'x' | 'X' | 'z' | 'Z' | '?'),
        NumberBase::Octal => matches!(c, '0'..='7' | 'x' | 'X' | 'z' | 'Z' | '?'),
        NumberBase::Decimal => matches!(c, '0'..='9' | 'x' | 'X' | 'z' | 'Z' | '?'),
        NumberBase::Hex => {
            matches!(c, '0'..='9' | 'a'..='f' | 'A'..='F' | 'x' | 'X' | 'z' | 'Z' | '?')
        }
    };
    digits.chars().find(|&c| !in_base(c)).map(|bad| {
        format!(
            "invalid digit '{}' for {:?} base in number literal",
            bad, base
        )
    })
}

/// Decode SystemVerilog string-literal escape sequences (IEEE 1800-2017 §5.9).
/// Input is the *interior* of the literal (no surrounding quotes). Returns the
/// decoded bytes plus any diagnostics (an error for `\x` with no hex digit, a
/// warning for an unknown letter escape); the caller attaches them at the
/// string token's span.
fn decode_string_escapes_checked(raw: &str) -> (String, Vec<(bool, String)>) {
    let mut diags: Vec<(bool, String)> = Vec::new();
    let s = decode_string_escapes_inner(raw, &mut diags);
    (s, diags)
}

fn decode_string_escapes_inner(raw: &str, diags: &mut Vec<(bool, String)>) -> String {
    let bytes = raw.as_bytes();
    // A SystemVerilog string is a BYTE string (§5.9/§6.16). Every source
    // byte — literal text and escape-produced alike — is stored as its
    // Latin-1 char (U+0000..U+00FF, one char per byte), the exact inverse of
    // `Value::from_string`'s byte extraction; the stdout sink re-encodes
    // those chars as single bytes. NEVER route through a lossy UTF-8
    // conversion (it collapsed every escape byte >= 0x80 to U+FFFD, which
    // read back as 0xBD), and never keep multi-byte source chars as one Rust
    // char (the byte count — string width, len(), getc() — must match the
    // reference's byte semantics).
    let mut out = String::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] != b'\\' || i + 1 >= bytes.len() {
            out.push(char::from(bytes[i]));
            i += 1;
            continue;
        }
        match bytes[i + 1] {
            // IEEE 1800-2023 §5.9: both string forms ignore escaped line endings.
            b'\n' => i += 2,
            b'\r' if bytes.get(i + 2) == Some(&b'\n') => i += 3,
            b'n' => {
                out.push('\n');
                i += 2;
            }
            b't' => {
                out.push('\t');
                i += 2;
            }
            b'r' => {
                out.push('\r');
                i += 2;
            }
            b'\\' => {
                out.push('\\');
                i += 2;
            }
            b'"' => {
                out.push('"');
                i += 2;
            }
            b'\'' => {
                out.push('\'');
                i += 2;
            }
            b'a' => {
                out.push('\u{07}');
                i += 2;
            }
            b'b' => {
                out.push('\u{08}');
                i += 2;
            }
            b'f' => {
                out.push('\u{0c}');
                i += 2;
            }
            b'v' => {
                out.push('\u{0b}');
                i += 2;
            }
            b'0' | b'1' | b'2' | b'3' | b'4' | b'5' | b'6' | b'7' => {
                // 1-3 octal digits
                let mut j = i + 1;
                let mut val: u32 = 0;
                let mut digits = 0;
                while j < bytes.len() && digits < 3 && (b'0'..=b'7').contains(&bytes[j]) {
                    val = val * 8 + (bytes[j] - b'0') as u32;
                    j += 1;
                    digits += 1;
                }
                out.push(char::from((val & 0xff) as u8));
                i = j;
            }
            b'x' => {
                // IEEE 1800-2017 §5.9: `\x` MUST be followed by at least one hex
                // digit. Previously an absent digit silently emitted a NUL and
                // let the trailing characters through (`"\xGG"` → NUL,`GG`); that
                // is a lexical error, not silent garbage.
                let mut j = i + 2;
                let mut val: u32 = 0;
                let mut digits = 0;
                while j < bytes.len() && digits < 2 {
                    let c = bytes[j];
                    let d = if c.is_ascii_digit() {
                        c - b'0'
                    } else if (b'a'..=b'f').contains(&c) {
                        c - b'a' + 10
                    } else if (b'A'..=b'F').contains(&c) {
                        c - b'A' + 10
                    } else {
                        break;
                    };
                    val = val * 16 + d as u32;
                    j += 1;
                    digits += 1;
                }
                if digits == 0 {
                    diags.push((true, "invalid \\x escape in string literal: expected at least one hex digit (IEEE 1800-2017 §5.9)".to_string()));
                    // Emit nothing for the malformed escape and skip the `\x` so
                    // the remaining characters are still processed normally.
                    i += 2;
                } else {
                    out.push(char::from((val & 0xff) as u8));
                    i = j;
                }
            }
            _ => {
                // Unknown letter escape: §5.9 leaves this implementation-defined.
                // a reference simulator (the oracle) drops the backslash and keeps the char, so
                // we match that VALUE, but emit a warning so the mangle is not
                // silent.
                diags.push((
                    false,
                    format!(
                        "unknown escape sequence '\\{}' in string literal (IEEE 1800-2017 §5.9)",
                        bytes[i + 1] as char
                    ),
                ));
                out.push(char::from(bytes[i + 1]));
                i += 2;
            }
        }
    }
    out
}

/// §18.8: `randomize` is an ordinary identifier, so the receiver of an inline
/// constraint is recognized by name — the last segment of a hierarchical name
/// (`std::randomize`) or the member of an access (`obj.randomize`), possibly
/// already wrapped in a call when the arguments were given.
fn is_randomize_receiver(expr: &Expression) -> bool {
    let target = match &expr.kind {
        ExprKind::Call(bx_call) => { let func = &bx_call.func; func.as_ref() },
        _ => expr,
    };
    match &target.kind {
        ExprKind::Ident(id) => id
            .path
            .last()
            .is_some_and(|segment| segment.name.name == "randomize"),
        ExprKind::MemberAccess(bx_member_access2) => { let member = &bx_member_access2.member; member.name == "randomize" },
        _ => false,
    }
}
