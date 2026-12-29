//! IEEE 1800-2023 §14.14: `global clocking` and `$global_clock`.
//!
//! `$global_clock` stands for the event expression of the global clocking
//! declared in the design element (module, interface, checker or
//! program) being parsed. A use can come before the declaration, so the element is scanned
//! ahead for it when its header has been read, and every event expression
//! that names `$global_clock` is then resolved while it is parsed, to the
//! declaration's event: its edge and signal, or, for any other form
//! (`@(clk1 or clk2)`, `iff`, a hierarchical name), its terms. Nothing about
//! the declaration needs to be kept in the syntax tree.
//!
//! Not covered: a global clocking of an enclosing instance (§14.14 looks up
//! the hierarchy), and a future sampled value function (§16.9.4) whose global
//! clocking has more than one term or a guard. Those uses keep `$global_clock`
//! unresolved and say so with a warning.

use super::*;
use crate::ast::expr::{BinaryOp, ExprKind, Expression, SystemCallData};
use crate::ast::stmt::{Edge, EventExpr};

/// The event of a global clocking, as far as it can be resolved.
#[derive(Clone, Debug)]
pub(crate) struct GlobalClock {
    /// The edge of the declaration's event, `None` for a bare signal.
    pub(super) edge: Option<crate::ast::stmt::Edge>,
    /// The signal name, when the event is one edge keyword and one simple
    /// identifier.
    pub(super) signal: Option<String>,
    /// The token after the declaration's `@`.
    pub(super) event: Option<usize>,
}

/// What a look-ahead through a design element found.
pub(crate) struct GlobalClockScan {
    pub(super) clock: Option<GlobalClock>,
    /// A second `global clocking` in the same element (§14.14 allows one).
    pub(super) duplicate: bool,
}

impl<'a> Parser<'a> {
    /// Scan for a global clocking declaration belonging to this element.
    pub(super) fn scan_global_clocking(&self, end: TokenKind) -> GlobalClockScan {
        let mut found: Option<GlobalClock> = None;
        let mut duplicate = false;
        let mut nested_ends = Vec::new();
        let mut parens = 0usize;
        let mut i = 0usize;
        loop {
            let Some(tok) = self.tokens.get(self.pos + i) else {
                break;
            };
            if tok.kind == TokenKind::Eof
                || (tok.kind == end && nested_ends.is_empty())
            {
                break;
            }
            match tok.kind {
                TokenKind::KwModule | TokenKind::KwMacromodule => {
                    nested_ends.push(TokenKind::KwEndmodule);
                }
                TokenKind::KwProgram => nested_ends.push(TokenKind::KwEndprogram),
                // §14.14: a checker is its own global-clocking scope.
                TokenKind::KwChecker => nested_ends.push(TokenKind::KwEndchecker),
                // §14.14: only a nested interface definition starts its own
                // clock scope. Port types, virtual interfaces and interface
                // classes have no matching endinterface.
                TokenKind::KwInterface if parens == 0
                    && self.kind_ahead(i + 1) != TokenKind::KwClass
                    && !i.checked_sub(1).is_some_and(|prev| {
                        matches!(self.kind_ahead(prev), TokenKind::KwVirtual
                            | TokenKind::KwTypedef | TokenKind::KwExtern)
                    }) =>
                {
                    nested_ends.push(TokenKind::KwEndinterface);
                }
                TokenKind::LParen => parens += 1,
                TokenKind::RParen => parens = parens.saturating_sub(1),
                kind if nested_ends.last() == Some(&kind) => {
                    nested_ends.pop();
                }
                _ => {}
            }
            if nested_ends.is_empty()
                && tok.kind == TokenKind::KwGlobal
                && self.kind_ahead(i + 1) == TokenKind::KwClocking
            {
                let clock = self.read_clocking_event(i + 2);
                if found.is_some() {
                    duplicate = true;
                } else {
                    found = Some(clock);
                }
                i += 2;
                continue;
            }
            i += 1;
        }
        GlobalClockScan {
            clock: found,
            duplicate,
        }
    }

    /// Make the global clocking of the design element that starts here the
    /// current one, reporting a second declaration (§14.14 allows one). The
    /// previous one is returned for the caller to put back at the end.
    pub(super) fn enter_global_clock_scope(&mut self, end: TokenKind) -> Option<GlobalClock> {
        let scan = self.scan_global_clocking(end);
        if scan.duplicate {
            self.error(
                "a design element has at most one global clocking (IEEE 1800-2023 §14.14)"
                    .to_string(),
            );
        }
        std::mem::replace(&mut self.global_clock, scan.clock)
    }

    pub(super) fn kind_ahead(&self, n: usize) -> TokenKind {
        self.tokens
            .get(self.pos + n)
            .map(|t| t.kind)
            .unwrap_or(TokenKind::Eof)
    }

    /// The clocking event that starts at look-ahead offset `n` (after
    /// `global clocking`): `[name] @ ( [edge] signal )`.
    fn read_clocking_event(&self, mut n: usize) -> GlobalClock {
        let mut unresolved = GlobalClock {
            edge: None,
            signal: None,
            event: None,
        };
        if matches!(
            self.kind_ahead(n),
            TokenKind::Identifier | TokenKind::EscapedIdentifier
        ) {
            n += 1;
        }
        if self.kind_ahead(n) != TokenKind::At {
            return unresolved;
        }
        unresolved.event = Some(self.pos + n + 1);
        if self.kind_ahead(n + 1) != TokenKind::LParen {
            return unresolved;
        }
        n += 2;
        let edge = match self.kind_ahead(n) {
            TokenKind::KwPosedge => Some(crate::ast::stmt::Edge::Posedge),
            TokenKind::KwNegedge => Some(crate::ast::stmt::Edge::Negedge),
            TokenKind::KwEdge => Some(crate::ast::stmt::Edge::Edge),
            _ => None,
        };
        if edge.is_some() {
            n += 1;
        }
        // Exactly one simple identifier, then the closing parenthesis.
        if self.kind_ahead(n) != TokenKind::Identifier || self.kind_ahead(n + 1) != TokenKind::RParen
        {
            return unresolved;
        }
        let name = self
            .tokens
            .get(self.pos + n)
            .map(|t| self.token_text(t).into_owned());
        GlobalClock {
            edge,
            signal: name,
            event: unresolved.event,
        }
    }

    /// Whether `expr` is a call of `$global_clock`.
    fn is_global_clock_call(expr: &Expression) -> bool {
        matches!(&expr.kind, ExprKind::SystemCall(__d)
            if __d.name.as_str() == "$global_clock" && __d.args.is_empty())
    }

    /// Resolve a `$global_clock` event term to the declared event: the edge
    /// is set and the expression becomes the clocking's signal. Anything
    /// else is left as it is.
    pub(super) fn resolve_global_clock_term(
        &mut self,
        edge: &mut Option<Edge>,
        expr: &mut Expression,
    ) {
        if edge.is_some() || !Self::is_global_clock_call(expr) {
            return;
        }
        let span = expr.span;
        match self.global_clock.clone() {
            Some(GlobalClock {
                edge: e,
                signal: Some(name),
                ..
            }) => {
                *edge = e;
                *expr = Expression::new(
                    ExprKind::Ident(Box::new(crate::ast::expr::HierarchicalIdentifier {
                        root: None,
                        module_scoped: false,
                        path: vec![crate::ast::expr::HierPathSegment {
                            name: crate::ast::Identifier { name, span },
                            selects: Vec::new(),
                            scoped: false,
                        }],
                        span,
                        cached_signal_id: crate::ast::cache::SignalCache::new(None),
                        cached_resolved_name: crate::ast::cache::NameCache::new(),
                        bound: crate::ast::binding::Bound::UNSET,
                    })),
                    span,
                );
            }
            Some(_) => self.diagnostics.push(crate::diagnostics::Diagnostic::warning(
                "`$global_clock` is not resolved: the global clocking event is not a single \
                 edge on a simple signal (IEEE 1800-2023 §14.14)",
                span,
            )),
            None => self.diagnostics.push(crate::diagnostics::Diagnostic::warning(
                "`$global_clock` is not resolved: no `global clocking` is declared in this \
                 design element, and a declaration in an enclosing instance is not looked up \
                 (IEEE 1800-2023 §14.14)",
                span,
            )),
        }
    }

    /// The terms that an event term stands for: those of the global clocking's
    /// event for `$global_clock`, each with the guards of both, and otherwise
    /// the term itself.
    pub(super) fn resolve_global_clock_event(&mut self, mut event: EventExpr) -> Vec<EventExpr> {
        let declared = match &self.global_clock {
            Some(GlobalClock {
                signal: None,
                event: Some(at),
                ..
            }) if event.edge.is_none() && Self::is_global_clock_call(&event.expr) => *at,
            _ => {
                self.resolve_global_clock_term(&mut event.edge, &mut event.expr);
                return vec![event];
            }
        };
        // Read the declaration again from here. `$global_clock` in its own
        // event names nothing.
        let (pos, diagnostics) = (self.pos, self.diagnostics.len());
        let clock = self.global_clock.take();
        self.pos = declared;
        let terms = if self.at(TokenKind::LParen) {
            self.parse_sva_clock_event()
        } else {
            self.parse_event_expression_term()
        };
        let read = self.diagnostics.len() == diagnostics && !terms.is_empty();
        self.pos = pos;
        self.diagnostics.truncate(diagnostics);
        self.global_clock = clock;
        if !read {
            self.resolve_global_clock_term(&mut event.edge, &mut event.expr);
            return vec![event];
        }
        let span = event.span;
        terms
            .into_iter()
            .map(|mut term| {
                term.iff = match (term.iff, event.iff.clone()) {
                    (Some(left), Some(right)) => Some(Expression::new(
                        ExprKind::Binary {
                            op: BinaryOp::LogAnd,
                            left: Box::new(left),
                            right: Box::new(right),
                        },
                        span,
                    )),
                    (left, right) => left.or(right),
                };
                term.span = span;
                term
            })
            .collect()
    }

    /// §16.9.4: a global clocking past sampled value function is defined as
    /// the sampled value function clocked by the global clock:
    /// `$past_gclk(v)` is `$past(v,,, @$global_clock)` and `$rose_gclk(v)`
    /// is `$rose(v, @$global_clock)`, as are `$fell_gclk`, `$stable_gclk` and
    /// `$changed_gclk`. The call is rewritten to that form when the global
    /// clock resolves; otherwise it is left as it is, with the warning
    /// `resolve_global_clock_term` gives.
    ///
    /// A future sampled value function (`$future_gclk` and the others of
    /// `is_future_gclk`) has no such form: the call keeps its name and gets
    /// the global clock as a clocking argument after its operand.
    pub(super) fn desugar_gclk(
        &mut self,
        name: &mut String,
        args: &mut Vec<Expression>,
        span: crate::ast::Span,
    ) {
        let base = match name.as_str() {
            "$past_gclk" => "$past",
            "$rose_gclk" => "$rose",
            "$fell_gclk" => "$fell",
            "$stable_gclk" => "$stable",
            "$changed_gclk" => "$changed",
            n if Self::is_future_gclk(n) => n,
            _ => return,
        };
        if args.len() != 1 {
            return;
        }
        let mut global_clock = Expression::new(
            ExprKind::SystemCall(Box::new(SystemCallData {
                name: "$global_clock".to_string(),
                args: Vec::new(),
            })),
            span,
        );
        let events = self.resolve_global_clock_event(EventExpr {
            edge: None,
            expr: global_clock.clone(),
            iff: None,
            span,
        });
        if events.iter().any(|e| Self::is_global_clock_call(&e.expr)) {
            return;
        }
        if Self::is_future_gclk(base)
            && (events.len() > 1 || events.iter().any(|e| e.iff.is_some()))
        {
            self.resolve_global_clock_term(&mut None, &mut global_clock);
            return;
        }
        let clocking = Self::clocking_argument(events, span);
        if base == "$past" {
            let empty = || Expression::new(ExprKind::Empty, span);
            args.extend([empty(), empty(), clocking]);
        } else {
            args.push(clocking);
        }
        let base = base.to_string();
        *name = base;
    }

    /// The global clocking future sampled value functions (§16.9.4).
    pub(super) fn is_future_gclk(name: &str) -> bool {
        matches!(
            name,
            "$future_gclk" | "$rising_gclk" | "$falling_gclk" | "$steady_gclk" | "$changing_gclk"
        )
    }

    /// The arguments of system call `name`, which starts at `span`. §16.9.4:
    /// the future sampled value functions shall not be nested.
    pub(super) fn parse_sampled_call_args(
        &mut self,
        name: &str,
        span: crate::ast::Span,
    ) -> Vec<Expression> {
        let clocked = matches!(name, "$past" | "$rose" | "$fell" | "$stable" | "$changed");
        if !Self::is_future_gclk(name) {
            return self.parse_call_args_inner(clocked);
        }
        if self.in_future_gclk {
            self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                format!(
                    "`{name}` inside a global clocking future sampled value function: these \
                     functions shall not be nested (IEEE 1800-2023 §16.9.4)"
                ),
                span,
            ));
        }
        let outer = std::mem::replace(&mut self.in_future_gclk, true);
        let args = self.parse_call_args_inner(clocked);
        self.in_future_gclk = outer;
        args
    }
}
