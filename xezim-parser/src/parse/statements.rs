//! Statement parsing (IEEE 1800-2017 §A.6)

use super::{Parser, compact_syntax_list};
use crate::ast::expr::{BinaryOp, CallData, ExprKind, Expression, NumberBase, NumberLiteral, SvaClockedData, SystemCallData};
use crate::ast::stmt::*;
use crate::ast::types::{DataType, Lifetime, SimpleType};
use crate::lexer::token::TokenKind;
use std::collections::HashMap;

impl<'a> Parser<'a> {
    pub(super) fn parse_statement(&mut self) -> Statement {
        let start = self.current_span().start;

        // IEEE 1800-2023 §9.3.1: optional statement label
        //   <label> : <statement_item> ;
        // Most common in test/coverage code as a name for assert / cover /
        // assume sites. We discard the label (no AST node hosts it today)
        // and parse the underlying statement.
        if (self.at(TokenKind::Identifier) || self.at(TokenKind::EscapedIdentifier))
            && self.peek_kind() == TokenKind::Colon
        {
            let after_colon = self.peek_kind_n(2);
            let stmt_starter = matches!(
                after_colon,
                TokenKind::KwAssert | TokenKind::KwAssume | TokenKind::KwCover
                    | TokenKind::KwRestrict
                    | TokenKind::KwExpect | TokenKind::KwBegin | TokenKind::KwFork
                    | TokenKind::KwIf | TokenKind::KwCase | TokenKind::KwCasex
                    | TokenKind::KwCasez | TokenKind::KwFor | TokenKind::KwForeach
                    | TokenKind::KwWhile | TokenKind::KwDo | TokenKind::KwRepeat
                    | TokenKind::KwForever
                    // §9.3.5 allows a label on ANY statement_item. In
                    // statement position `ident :` has no other legal
                    // reading (case-arm colons are consumed by the case
                    // parser before the body is parsed), so the plain
                    // starters are accepted too: a labelled task enable
                    // (`proc_mst_r : mon_slv_port_r();` — every pulp AXI
                    // monitor fork), assignment, system task, timing
                    // control, wait or disable.
                    | TokenKind::Identifier | TokenKind::EscapedIdentifier
                    | TokenKind::SystemIdentifier | TokenKind::Hash
                    | TokenKind::At | TokenKind::KwWait | TokenKind::KwDisable
                    | TokenKind::KwVoid | TokenKind::KwReturn
                    | TokenKind::KwBreak | TokenKind::KwContinue
            );
            if stmt_starter {
                let label = self.parse_identifier();
                self.expect(TokenKind::Colon);
                // §9.3.5: a statement label before `begin` or `fork` names
                // that block (and is validated against any trailing end label),
                // and cannot be combined with a `: block_name` on the same
                // `begin`/`fork`. A prefix label on any other statement wraps
                // it in a named SeqBlock so `disable <label>` resumes after it.
                if after_colon == TokenKind::KwBegin {
                    return self.parse_seq_block_with_label(Some(label));
                }
                if after_colon == TokenKind::KwFork {
                    return self.parse_par_block_with_label(Some(label));
                }
                let inner = self.parse_statement();
                let span = self.span_from(start);
                return Statement::new(
                    StatementKind::SeqBlock {
                        name: Some(label),
                        stmts: vec![inner].into(),
                    },
                    span,
                );
            }
        }

        match self.current_kind() {
            TokenKind::Directive => {
                if self.recover_undefined_macro() {
                    self.eat(TokenKind::Semicolon);
                    return Statement::new(StatementKind::Null, self.span_from(start));
                }
                self.bump();
                self.parse_statement()
            }
            TokenKind::KwBegin => self.parse_seq_block(),
            TokenKind::KwFork => self.parse_par_block(),
            // §11.13: a let declaration is a block item. The block loops take
            // it before reaching here; this covers any other statement list.
            TokenKind::KwLet => {
                self.parse_let_declaration();
                Statement::new(StatementKind::Null, self.span_from(start))
            }
            TokenKind::KwIf
            | TokenKind::KwUnique
            | TokenKind::KwUnique0
            | TokenKind::KwPriority => self.parse_if_or_case(),
            TokenKind::KwCase | TokenKind::KwCasex | TokenKind::KwCasez => {
                self.parse_case_statement()
            }
            TokenKind::KwParameter | TokenKind::KwLocalparam => {
                let is_local = self.at(TokenKind::KwLocalparam);
                let decl = self.parse_parameter_decl_stmt();
                let span = self.span_from(start);
                match decl.kind {
                    crate::ast::decl::ParameterKind::Data {
                        data_type,
                        assignments,
                    } => {
                        let declarators: Vec<VarDeclarator> = assignments
                            .into_iter()
                            .map(|a| VarDeclarator {
                                decl: crate::ast::binding::Bound::UNSET,
                                name: a.name,
                                dimensions: a.dimensions,
                                init: a.init.map(Box::new),
                                span: a.span,
                            })
                            .collect();
                        return Statement::new(
                            StatementKind::ParamDecl {
                                is_local,
                                data_type,
                                declarators,
                            },
                            span,
                        );
                    }
                    crate::ast::decl::ParameterKind::Type { assignments } => {
                        let mut tds: Vec<Statement> = assignments
                            .into_iter()
                            .filter_map(|a| {
                                let dt = a.init?;
                                Some(Statement::new(
                                    StatementKind::Typedef(Box::new(
                                        crate::ast::decl::TypedefDeclaration {
                                            data_type: dt,
                                            name: a.name,
                                            dimensions: Vec::new(),
                                            span: a.span,
                                            forward: false,
                                            forward_kind:
                                                crate::ast::decl::ForwardTypedefKind::None,
                                            iface_selects: Vec::new(),
                                            visibility: None,
                                            decl: crate::ast::binding::Bound::UNSET,
                                        },
                                    )),
                                    a.span,
                                ))
                            })
                            .collect();
                        return match tds.len() {
                            0 => Statement::new(StatementKind::Null, span),
                            1 => tds.pop().unwrap(),
                            _ => Statement::new(
                                StatementKind::SeqBlock {
                                    name: None,
                                    stmts: tds.into(),
                                },
                                span,
                            ),
                        };
                    }
                }
            }
            TokenKind::KwRandcase => self.parse_randcase(),
            TokenKind::KwRandsequence => self.parse_randsequence(),
            // A loop that declares its variables is a scope for them (§12.7).
            TokenKind::KwFor => {
                self.push_let_scope();
                let st = self.parse_for_statement();
                self.pop_let_scope();
                st
            }
            TokenKind::KwForeach => {
                self.push_let_scope();
                let st = self.parse_foreach_statement();
                self.pop_let_scope();
                st
            }
            TokenKind::KwWhile => self.parse_while_statement(),
            TokenKind::KwDo => self.parse_do_while_statement(),
            TokenKind::KwRepeat => self.parse_repeat_statement(),
            TokenKind::KwForever => {
                self.bump();
                let body = self.parse_statement();
                Statement::new(
                    StatementKind::Forever {
                        body: Box::new(body),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::KwReturn => {
                self.bump();
                let expr = if !self.at(TokenKind::Semicolon) {
                    Some(self.parse_expression())
                } else {
                    None
                };
                self.expect(TokenKind::Semicolon);
                Statement::new(StatementKind::Return(expr), self.span_from(start))
            }
            TokenKind::KwBreak => {
                self.bump();
                self.expect(TokenKind::Semicolon);
                Statement::new(StatementKind::Break, self.span_from(start))
            }
            TokenKind::KwContinue => {
                self.bump();
                self.expect(TokenKind::Semicolon);
                Statement::new(StatementKind::Continue, self.span_from(start))
            }
            TokenKind::KwWait_order => {
                // §15.5.4: wait_order ( event {, event} ) action_block
                // action_block ::= statement_or_null [ else statement ]
                self.bump();
                self.expect(TokenKind::LParen);
                let mut events = Vec::new();
                loop {
                    let event = self.parse_expression();
                    match crate::ast::stmt::wait_order_name(&event) {
                        Some(name) => events.push(crate::ast::Identifier { name, span: event.span }),
                        None => self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                            "an event of 'wait_order' must be a hierarchical identifier (IEEE 1800-2017 §15.5.4)",
                            event.span,
                        )),
                    }
                    if self.eat(TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::RParen);
                let pass = if self.eat(TokenKind::Semicolon).is_some() {
                    None
                } else if self.at(TokenKind::KwElse) {
                    None
                } else {
                    Some(Box::new(self.parse_statement()))
                };
                let fail = if self.eat(TokenKind::KwElse).is_some() {
                    Some(Box::new(self.parse_statement()))
                } else {
                    None
                };
                Statement::new(
                    StatementKind::WaitOrder {
                        events,
                        pass,
                        fail,
                        armed: false,
                        idx: 0,
                        span: self.span_from(start),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::KwWait => {
                self.bump();
                if self.eat(TokenKind::KwFork).is_some() {
                    self.expect(TokenKind::Semicolon);
                    Statement::new(StatementKind::WaitFork, self.span_from(start))
                } else {
                    self.expect(TokenKind::LParen);
                    let cond = self.parse_expression();
                    self.expect(TokenKind::RParen);
                    let stmt = self.parse_statement();
                    Statement::new(
                        StatementKind::Wait {
                            condition: cond,
                            stmt: Box::new(stmt),
                        },
                        self.span_from(start),
                    )
                }
            }
            TokenKind::KwStatic | TokenKind::KwAutomatic | TokenKind::KwLocal => {
                let mut lifetime = None;
                if self.at(TokenKind::KwStatic) {
                    lifetime = Some(Lifetime::Static);
                    self.bump();
                } else if self.at(TokenKind::KwAutomatic) {
                    lifetime = Some(Lifetime::Automatic);
                    self.bump();
                } else if self.at(TokenKind::KwLocal) {
                    self.bump();
                } // skip local

                if lifetime.is_none() {
                    if self.at(TokenKind::KwStatic) {
                        lifetime = Some(Lifetime::Static);
                        self.bump();
                    } else if self.at(TokenKind::KwAutomatic) {
                        lifetime = Some(Lifetime::Automatic);
                        self.bump();
                    }
                }
                // XEZIM_RELAX_STATIC_CONST (#624): `static const int k = 3;`
                // puts `const` after the lifetime, which A.2.1.3 does not
                // allow; read it as `const static`, as other tools do.
                if lifetime.is_some()
                    && self.at(TokenKind::KwConst)
                    && crate::RELAX_STATIC_CONST.get()
                {
                    let tok = self.bump();
                    let span = self.token_span(tok);
                    self.diagnostics
                        .push(crate::diagnostics::Diagnostic::warning(
                            "`const` belongs before the lifetime; read as `const static` \
                             (IEEE 1800-2023 §6.20.6, A.2.1.3, XEZIM_RELAX_STATIC_CONST)",
                            span,
                        ));
                }
                // §6.21 with §25.9: the lifetime may qualify a
                // virtual-interface type — `automatic virtual <iface> v`
                // (and `static virtual …`). parse_data_type already reads
                // that type; only the start probe missed it, so the
                // declarator loop met `virtual` where a name belongs.
                let data_type = if self.is_data_type_keyword()
                    || self.at(TokenKind::Identifier)
                    || self.starts_virtual_interface_type()
                {
                    self.parse_data_type()
                } else {
                    DataType::Implicit {
                        signing: None,
                        dimensions: Vec::new(),
                        span: self.span_from(start),
                    }
                };
                let mut declarators = Vec::new();
                loop {
                    let ds = self.current_span().start;
                    let name = self.parse_identifier();
                    let dimensions = self.parse_unpacked_dimensions();
                    let init = if self.eat(TokenKind::Assign).is_some() {
                        Some(self.parse_expression())
                    } else {
                        None
                    };
                    declarators.push(VarDeclarator {
                        decl: crate::ast::binding::Bound::UNSET,
                        name,
                        dimensions,
                        init: init.map(Box::new),
                        span: self.span_from(ds),
                    });
                    if self.eat(TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::Semicolon);
                Statement::new(
                    StatementKind::VarDecl {
                        data_type,
                        lifetime,
                        declarators,
                    },
                    self.span_from(start),
                )
            }
            TokenKind::KwTypedef => {
                let td = self.parse_typedef_declaration();
                Statement::new(StatementKind::Typedef(Box::new(td)), self.span_from(start))
            }
            TokenKind::KwDisable => {
                self.bump();
                if self.eat(TokenKind::KwFork).is_some() {
                    self.expect(TokenKind::Semicolon);
                    Statement::new(StatementKind::DisableFork, self.span_from(start))
                } else {
                    // §9.6.2: a task or block name, possibly hierarchical.
                    let name = self.parse_hierarchical_identifier();
                    self.expect(TokenKind::Semicolon);
                    Statement::new(StatementKind::Disable(name), self.span_from(start))
                }
            }
            TokenKind::KwExpect => {
                let a = self.parse_assertion_statement();
                let span = self.span_from(start);
                match Self::lower_expect(&a, span) {
                    Some(lowered) => lowered,
                    None => Statement::new(StatementKind::Assertion(a), span),
                }
            }
            // §16.14.4: a restriction is for formal tools; a simulator
            // reads it and checks nothing (#614).
            TokenKind::KwRestrict => {
                self.skip_restrict_property();
                Statement::new(StatementKind::Null, self.span_from(start))
            }
            TokenKind::KwAssert | TokenKind::KwAssume | TokenKind::KwCover => {
                let mut a = self.parse_assertion_statement();
                a.procedural = true;
                Statement::new(StatementKind::Assertion(a), self.span_from(start))
            }
            TokenKind::KwAssign => {
                self.bump();
                let lv = self.parse_expression();
                self.expect(TokenKind::Assign);
                let rv = self.parse_expression();
                self.expect(TokenKind::Semicolon);
                Statement::new(
                    StatementKind::ProceduralContinuous(ProceduralContinuous::Assign {
                        lvalue: lv,
                        rvalue: rv,
                    }),
                    self.span_from(start),
                )
            }
            TokenKind::KwForce => {
                self.bump();
                let lv = self.parse_expression();
                self.expect(TokenKind::Assign);
                let rv = self.parse_expression();
                self.expect(TokenKind::Semicolon);
                Statement::new(
                    StatementKind::ProceduralContinuous(ProceduralContinuous::Force {
                        lvalue: lv,
                        rvalue: rv,
                    }),
                    self.span_from(start),
                )
            }
            TokenKind::KwDeassign => {
                self.bump();
                let lv = self.parse_expression();
                self.expect(TokenKind::Semicolon);
                Statement::new(
                    StatementKind::ProceduralContinuous(ProceduralContinuous::Deassign(lv)),
                    self.span_from(start),
                )
            }
            TokenKind::KwCoverpoint => {
                self.bump();
                let expr = self.parse_expression();
                self.expect(TokenKind::Semicolon);
                Statement::new(
                    StatementKind::Coverpoint {
                        name: None,
                        expr,
                        span: self.span_from(start),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::KwCross => {
                self.bump();
                let mut items = Vec::new();
                loop {
                    items.push(self.parse_expression());
                    if self.eat(TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::Semicolon);
                Statement::new(
                    StatementKind::Cross {
                        name: None,
                        items,
                        span: self.span_from(start),
                    },
                    self.span_from(start),
                )
            }
            TokenKind::KwRelease => {
                self.bump();
                let lv = self.parse_expression();
                self.expect(TokenKind::Semicolon);
                Statement::new(
                    StatementKind::ProceduralContinuous(ProceduralContinuous::Release(lv)),
                    self.span_from(start),
                )
            }
            // Timing control: @
            TokenKind::At => {
                let ctrl = self.parse_event_control();
                let stmt = self.parse_statement();
                Statement::new(
                    StatementKind::TimingControl {
                        control: TimingControl::Event(ctrl),
                        stmt: Box::new(stmt),
                    },
                    self.span_from(start),
                )
            }
            // Event trigger: ->, ->>
            TokenKind::Arrow | TokenKind::DoubleArrow => {
                let nonblocking = self.bump().kind == TokenKind::DoubleArrow;
                let target = self.parse_expression();
                self.expect(TokenKind::Semicolon);
                let target_expr = target.clone();
                let name = match target.kind {
                    // Trailing element select parses as Index (`-> ev_arr[1]`):
                    // bake a literal index into the element sync-object name.
                    ExprKind::Index {
                        ref expr,
                        ref index,
                    } => {
                        let base = if let ExprKind::Ident(h) = &expr.kind {
                            h.path.last().map(|s| s.name.name.clone())
                        } else {
                            None
                        };
                        let idx =
                            if let ExprKind::Number(bx_number) = &index.kind
                            {
                                if let crate::ast::expr::NumberLiteral::Integer { value, .. } =
                                    &**bx_number
                                {
                                    Some(value.clone())
                                } else {
                                    None
                                }
                            } else {
                                None
                            };
                        match (base, idx) {
                            (Some(b), Some(i)) => crate::ast::Identifier {
                                name: format!("{}[{}]", b, i),
                                span: self.span_from(start),
                            },
                            (Some(b), None) => crate::ast::Identifier {
                                name: b,
                                span: self.span_from(start),
                            },
                            _ => crate::ast::Identifier {
                                name: "event".to_string(),
                                span: self.span_from(start),
                            },
                        }
                    }
                    ExprKind::Ident(hier) => {
                        hier.path
                            .last()
                            .map(|seg| {
                                // §15.5.5 event-array element trigger
                                // (`-> ev_arr[1]`): bake integer-literal selects
                                // into the name so the element's sync object is
                                // fired, not the base name.
                                let mut nm = seg.name.name.clone();
                                for sel in &seg.selects {
                                    if let ExprKind::Number(bx_number1) = &sel.kind {
                                        if let crate::ast::expr::NumberLiteral::Integer {
                                            value,
                                            ..
                                        } = &**bx_number1
                                        {
                                            nm = format!("{}[{}]", nm, value);
                                        }
                                    }
                                }
                                crate::ast::Identifier {
                                    name: nm,
                                    span: seg.name.span,
                                }
                            })
                            .unwrap_or_else(|| crate::ast::Identifier {
                                name: "event".to_string(),
                                span: self.span_from(start),
                            })
                    }
                    // §15.5 an event that is a CLASS PROPERTY reached through
                    // a handle (`-> h.ce`, `-> this.ce`) parses as a
                    // MemberAccess. This arm used to fall through to the
                    // "event" placeholder below, so the trigger named a
                    // nonexistent event and the real one never fired. Flatten
                    // the chain to a dotted name; the simulator resolves the
                    // receiver to a heap handle.
                    ExprKind::MemberAccess(_) => {
                        fn flatten(e: &Expression, out: &mut Vec<String>) -> bool {
                            match &e.kind {
                                ExprKind::MemberAccess(bx_member_access) => {let (expr, member) = (&bx_member_access.expr, &bx_member_access.member);
                                    if !flatten(expr, out) {
                                        return false;
                                    }
                                    out.push(member.name.clone());
                                    true
                                }
                                // `-> base[idx].field` (and chained selects):
                                // an event member reached through an
                                // associative-array / indexed element (UVM
                                // objection `-> m_events[obj].all_dropped`).
                                // Flatten the base recursively, then bake the
                                // index — a variable ident OR an integer literal
                                // — onto the last part as `base[idx]` so the
                                // simulator's fire-side resolves the receiver to
                                // the same heap handle the wait-side used.
                                // Without this the whole MemberAccess falls
                                // through to the `"event"` placeholder, so a
                                // process suspended on `@(arr[k].ev)` is never
                                // woken by `-> arr[k].ev`.
                                ExprKind::Index { expr, index } => {
                                    if !flatten(expr, out) {
                                        return false;
                                    }
                                    let idx = match &index.kind {
                                        ExprKind::Ident(h)
                                            if h.path.len() == 1
                                                && h.path[0].selects.is_empty() =>
                                        {
                                            h.path[0].name.name.clone()
                                        }
                                        ExprKind::Number(bx_number2) => {
                                            match &**bx_number2 {
                                                crate::ast::expr::NumberLiteral::Integer {
                                                    value,
                                                    ..
                                                } => value.clone(),
                                                _ => return false,
                                            }
                                        }
                                        _ => return false,
                                    };
                                    if let Some(last) = out.last_mut() {
                                        *last = format!("{}[{}]", *last, idx);
                                        true
                                    } else {
                                        false
                                    }
                                }
                                ExprKind::Ident(h) if h.path.len() == 1 => {
                                    out.push(h.path[0].name.name.clone());
                                    true
                                }
                                ExprKind::This => {
                                    out.push("this".to_string());
                                    true
                                }
                                _ => false,
                            }
                        }
                        let mut parts = Vec::new();
                        if flatten(&target, &mut parts) && parts.len() >= 2 {
                            crate::ast::Identifier {
                                name: parts.join("."),
                                span: self.span_from(start),
                            }
                        } else {
                            crate::ast::Identifier {
                                name: "event".to_string(),
                                span: self.span_from(start),
                            }
                        }
                    }
                    _ => crate::ast::Identifier {
                        name: "event".to_string(),
                        span: self.span_from(start),
                    },
                };
                Statement::new(
                    StatementKind::EventTrigger {
                        nonblocking,
                        name,
                        target: Some(Box::new(target_expr)),
                        span: self.span_from(start),
                    },
                    self.span_from(start),
                )
            }
            // Delay control: #
            TokenKind::Hash => {
                self.bump();
                // §11.11: a delay value may be a `(min:typ:max)` triple —
                // `#(100:200:300)`; `+mindelays/+typdelays/+maxdelays` picks
                // which element is used (default `typ`).
                let delay = if self.at(TokenKind::LParen) {
                    self.bump();
                    let first = self.parse_expression();
                    let chosen = if self.eat(TokenKind::Colon).is_some() {
                        let typ = self.parse_expression();
                        let mut chosen = typ;
                        if self.eat(TokenKind::Colon).is_some() {
                            let max = self.parse_expression();
                            chosen = match crate::delay_select() {
                                0 => first, // +mindelays
                                2 => max,   // +maxdelays
                                _ => chosen, // +typdelays / default
                            };
                        }
                        chosen
                    } else {
                        first
                    };
                    self.expect(TokenKind::RParen);
                    chosen
                } else {
                    // A bare delay is a delay_value primary (§9.4.1), not a full
                    // expression: `#5 -> ev;` must be a 5-tick delay followed by
                    // an event trigger. `->` is also the constraint-implication
                    // infix operator, so `parse_expression` swallowed the trigger
                    // as `#(5 -> ev)` and the delay silently became 0.
                    // Binding power 3 stops below `->`, `|->`, `iff` and the
                    // sequence operators, while `#CLK/2` still parses.
                    self.parse_expr_bp(3)
                };
                let stmt = self.parse_statement();
                Statement::new(
                    StatementKind::TimingControl {
                        control: TimingControl::Delay(delay),
                        stmt: Box::new(stmt),
                    },
                    self.span_from(start),
                )
            }
            // §14.11: procedural cycle delay `##N [stmt]` — wait N cycles of
            // the DEFAULT clocking block's clock event. Desugared here to
            // `begin repeat (N) @(__xz_default_clocking); stmt end`; the
            // simulator's event resolution maps the reserved marker identifier
            // to the default clocking block's clock (posedge). Previously the
            // token sequence didn't parse as a statement at all, so `##N` in a
            // testbench was a hard parse error (or, via sequence-expression
            // fallback paths, a silent no-op).
            TokenKind::HashHash => {
                self.bump();
                let count = if self.at(TokenKind::LParen) {
                    self.bump();
                    let e = self.parse_expression();
                    self.expect(TokenKind::RParen);
                    e
                } else {
                    // Same restricted binding power as `#delay` above: a bare
                    // cycle count is a primary, not a full expression.
                    self.parse_expr_bp(3)
                };
                let sp = self.span_from(start);
                let stmt = self.parse_statement();
                let mk_wait = |name: &str| {
                    Statement::new(
                        StatementKind::TimingControl {
                            control: TimingControl::Event(EventControl::Identifier(
                                crate::ast::Identifier {
                                    name: name.to_string(),
                                    span: sp,
                                },
                            )),
                            stmt: Box::new(Statement::new(StatementKind::Null, sp)),
                        },
                        sp,
                    )
                };
                // §14.11: a LITERAL `##0` does not wait a cycle — it
                // SYNCHRONIZES to the clocking event (the simulator's
                // `__xz_default_clocking0` handler is a no-op when the
                // process already executes in that event's time slot).
                // The waits stay FLAT in the statement stream — nesting them
                // under an `if` would leave the suspend-aware lowering.
                // A runtime count that evaluates to 0 keeps the repeat form
                // (and thus waits a cycle) — a known simplification.
                let is_lit_zero = matches!(
                    &count.kind,
                    ExprKind::Number(bx_number3) if matches!(
                        &**bx_number3,
                        crate::ast::expr::NumberLiteral::Integer { value, .. }
                            if value.trim_start_matches('0').is_empty()
                    )
                );
                let wait_stmt = if is_lit_zero {
                    mk_wait("__xz_default_clocking0")
                } else {
                    Statement::new(
                        StatementKind::Repeat {
                            count,
                            body: Box::new(mk_wait("__xz_default_clocking")),
                        },
                        sp,
                    )
                };
                Statement::new(
                    StatementKind::SeqBlock {
                        name: None,
                        stmts: vec![wait_stmt, stmt].into(),
                    },
                    self.span_from(start),
                )
            }
            // §26.3: a local `import pkg::item;` / `import pkg::*;` inside a
            // statement block (UVM's `initial begin import uvm_pkg::…; … end`).
            // It affects name visibility only: kept for the binder and the
            // package-scope pass, a no-op when run.
            TokenKind::KwImport => {
                let imp = self.parse_import_declaration();
                Statement::new(StatementKind::Import(Box::new(imp)), self.span_from(start))
            }
            // §6.20.6 / §6.8: `const` / `var` qualified local variable
            // declaration in a procedural block — `const int k = 3;`,
            // `var logic x;`. Grammar: `[const] [var] [lifetime] data_type …`.
            // The qualifier is consumed; VarDecl carries no const flag, so the
            // §6.20.6 write-once rule is not enforced for block-locals (a known
            // limitation — module-scope consts ARE enforced).
            TokenKind::KwConst | TokenKind::KwVar => {
                let _is_const = self.eat(TokenKind::KwConst).is_some();
                let var_kw = self.eat(TokenKind::KwVar).is_some();
                let lifetime = match self.current_kind() {
                    TokenKind::KwStatic => {
                        self.bump();
                        Some(Lifetime::Static)
                    }
                    TokenKind::KwAutomatic => {
                        self.bump();
                        Some(Lifetime::Automatic)
                    }
                    _ => None,
                };
                let data_type = self.parse_var_data_type(var_kw, start);
                let mut declarators = Vec::new();
                loop {
                    let ds = self.current_span().start;
                    let name = self.parse_identifier();
                    let dimensions = self.parse_unpacked_dimensions();
                    let init = if self.eat(TokenKind::Assign).is_some() {
                        Some(self.parse_ctor_initializer(!dimensions.is_empty()))
                    } else {
                        None
                    };
                    declarators.push(VarDeclarator {
                        decl: crate::ast::binding::Bound::UNSET,
                        name,
                        dimensions,
                        init: init.map(Box::new),
                        span: self.span_from(ds),
                    });
                    if self.eat(TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::Semicolon);
                Statement::new(
                    StatementKind::VarDecl {
                        data_type,
                        lifetime,
                        declarators,
                    },
                    self.span_from(start),
                )
            }
            // §25.9: a `virtual interface` local variable declaration inside a
            // procedural block — `virtual <iface> [#(...)] [.modport] name;`
            // (UVM stores `virtual <bfm>` handles in function-body locals).
            // Only when an identifier (the interface type) and then a declarator
            // name follow, so a stray `virtual` elsewhere isn't misparsed.
            TokenKind::KwVirtual if self.starts_virtual_interface_type() => {
                let data_type = self.parse_data_type();
                let mut declarators = Vec::new();
                loop {
                    let ds = self.current_span().start;
                    let name = self.parse_identifier();
                    let dimensions = self.parse_unpacked_dimensions();
                    let init = if self.eat(TokenKind::Assign).is_some() {
                        Some(self.parse_ctor_initializer(!dimensions.is_empty()))
                    } else {
                        None
                    };
                    declarators.push(VarDeclarator {
                        decl: crate::ast::binding::Bound::UNSET,
                        name,
                        dimensions,
                        init: init.map(Box::new),
                        span: self.span_from(ds),
                    });
                    if self.eat(TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::Semicolon);
                Statement::new(
                    StatementKind::VarDecl {
                        data_type,
                        lifetime: None,
                        declarators,
                    },
                    self.span_from(start),
                )
            }
            // Variable declaration (data type keywords)
            k if self.is_data_type_keyword()
                && k != TokenKind::KwEvent
                && !(self.peek_kind() == TokenKind::IntegerLiteral
                    && self
                        .tokens
                        .get(self.pos + 1)
                        .is_some_and(|t| self.token_text(t) == "'")) =>
            {
                let data_type = self.parse_data_type();
                let lifetime = None;
                let mut declarators = Vec::new();
                loop {
                    let ds = self.current_span().start;
                    let name = self.parse_identifier();
                    let dimensions = self.parse_unpacked_dimensions();
                    let init = if self.eat(TokenKind::Assign).is_some() {
                        Some(self.parse_ctor_initializer(!dimensions.is_empty()))
                    } else {
                        None
                    };
                    declarators.push(VarDeclarator {
                        decl: crate::ast::binding::Bound::UNSET,
                        name,
                        dimensions,
                        init: init.map(Box::new),
                        span: self.span_from(ds),
                    });
                    if self.eat(TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::Semicolon);
                Statement::new(
                    StatementKind::VarDecl {
                        data_type,
                        lifetime,
                        declarators,
                    },
                    self.span_from(start),
                )
            }
            TokenKind::KwInput | TokenKind::KwOutput | TokenKind::KwInout | TokenKind::KwRef => {
                let start = self.current_span().start;
                self.bump();
                while !self.at(TokenKind::Semicolon) && !self.at(TokenKind::Eof) {
                    self.bump();
                }
                self.expect(TokenKind::Semicolon);
                Statement::new(StatementKind::Null, self.span_from(start))
            }
            // Null statement
            TokenKind::Semicolon => {
                self.bump();
                Statement::new(StatementKind::Null, self.span_from(start))
            }
            // Event declaration
            TokenKind::KwEvent => {
                // §6.17/§15.5: block-local `event e;` declares a real event —
                // it was parsed and DISCARDED, so a later `->e` errored.
                let ev_span = self.current_span();
                self.bump();
                let mut declarators = Vec::new();
                loop {
                    let name = self.parse_identifier();
                    let ds = name.span.start;
                    // §6.17 events are first-class objects: arrays
                    // (`event ev[3]`), queues (`event q[$:5]`) and handle
                    // initializers all parse like any variable declarator.
                    let dimensions = self.parse_unpacked_dimensions();
                    let init = if self.eat(TokenKind::Assign).is_some() {
                        Some(self.parse_ctor_initializer(!dimensions.is_empty()))
                    } else {
                        None
                    };
                    declarators.push(VarDeclarator {
                        decl: crate::ast::binding::Bound::UNSET,
                        name,
                        dimensions,
                        init: init.map(Box::new),
                        span: self.span_from(ds),
                    });
                    if self.eat(TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::Semicolon);
                Statement::new(
                    StatementKind::VarDecl {
                        data_type: DataType::Simple {
                            kind: SimpleType::Event,
                            span: ev_span,
                        },
                        lifetime: None,
                        declarators,
                    },
                    self.span_from(start),
                )
            }
            // User-defined type variable declaration: TypeName var [= expr];
            // Detected by: Identifier followed by Identifier, Hash (if followed by identifier),
            // or DoubleColon (if followed by identifier).
            // Expressions starting with Identifier: class_scope::member, pkg::member, obj.member
            // Also: `typedef_t [packed-dims] var;` — distinguish from `arr[idx] = ...`
            // by requiring an Identifier after the balanced [..] block.
            TokenKind::Identifier
                if !self.peek_is_class_scope()
                    && (matches!(
                        self.peek_kind(),
                        TokenKind::Identifier | TokenKind::Hash | TokenKind::DoubleColon
                    ) || self.peek_is_packed_dims_then_identifier()) =>
            {
                let data_type = self.parse_data_type();
                let mut declarators = Vec::new();
                loop {
                    let ds = self.current_span().start;
                    let name = self.parse_identifier();
                    let dimensions = self.parse_unpacked_dimensions();
                    let init = if self.eat(TokenKind::Assign).is_some() {
                        Some(self.parse_ctor_initializer(!dimensions.is_empty()))
                    } else {
                        None
                    };
                    declarators.push(VarDeclarator {
                        decl: crate::ast::binding::Bound::UNSET,
                        name,
                        dimensions,
                        init: init.map(Box::new),
                        span: self.span_from(ds),
                    });
                    if self.eat(TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::Semicolon);
                Statement::new(
                    StatementKind::VarDecl {
                        data_type,
                        lifetime: None,
                        declarators,
                    },
                    self.span_from(start),
                )
            }
            // Expression statement (assignment, call, inc/dec)
            _ => {
                // Parse LHS expression, but stop at <= to allow nonblocking assignment
                let expr = self.parse_lvalue_or_expr();
                // Check for blocking/nonblocking assignment
                if self.at(TokenKind::Assign)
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
                        TokenKind::ArithShiftLeftAssign,
                        TokenKind::ArithShiftRightAssign,
                    ])
                {
                    let op_kind = self.current_kind().clone();
                    self.bump();
                    // §9.4.5 intra-assignment timing (only on plain `=`).
                    if op_kind == TokenKind::Assign {
                        self.skip_intra_assignment_timing(true);
                    }
                    let rhs = self.parse_expression();
                    self.expect(TokenKind::Semicolon);
                    // Expand compound assignments: lhs += rhs => lhs = lhs + rhs
                    let rvalue = match op_kind {
                        TokenKind::PlusAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::Add,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            self.span_from(start),
                        ),
                        TokenKind::MinusAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::Sub,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            self.span_from(start),
                        ),
                        TokenKind::StarAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::Mul,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            self.span_from(start),
                        ),
                        TokenKind::SlashAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::Div,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            self.span_from(start),
                        ),
                        TokenKind::PercentAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::Mod,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            self.span_from(start),
                        ),
                        TokenKind::AndAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::BitAnd,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            self.span_from(start),
                        ),
                        TokenKind::OrAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::BitOr,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            self.span_from(start),
                        ),
                        TokenKind::XorAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::BitXor,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            self.span_from(start),
                        ),
                        TokenKind::ShiftLeftAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::ShiftLeft,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            self.span_from(start),
                        ),
                        TokenKind::ShiftRightAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::ShiftRight,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            self.span_from(start),
                        ),
                        TokenKind::ArithShiftLeftAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::ArithShiftLeft,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            self.span_from(start),
                        ),
                        TokenKind::ArithShiftRightAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::ArithShiftRight,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            self.span_from(start),
                        ),
                        _ => rhs, // TokenKind::Assign - plain assignment
                    };
                    Statement::new(
                        StatementKind::BlockingAssign {
                            lvalue: expr,
                            rvalue,
                        },
                        self.span_from(start),
                    )
                } else if self.at(TokenKind::Leq) {
                    // Nonblocking assignment: lvalue <= rvalue
                    self.bump();
                    // §9.4.5: library and include text can reach the parser
                    // without the simulator's source-level delay rewrite.
                    // Keep the same marker shape for scaling and scheduling.
                    let delay = if self.eat(TokenKind::Hash).is_some() {
                        Some(if self.eat(TokenKind::LParen).is_some() {
                            let first = self.parse_expression();
                            let delay = self.parse_mintypmax_rest(first);
                            self.expect(TokenKind::RParen);
                            delay
                        } else {
                            self.parse_delay_value()
                        })
                    } else {
                        self.skip_intra_assignment_timing(false);
                        None
                    };
                    let mut rvalue = self.parse_expression();
                    if let Some(delay) = delay {
                        rvalue = Expression::new(
                            ExprKind::SystemCall(Box::new(SystemCallData {
                                name: "$__xz_intra_delay".to_string(),
                                args: vec![delay, rvalue],
                            })),
                            self.span_from(start),
                        );
                    }
                    self.expect(TokenKind::Semicolon);
                    Statement::new(
                        StatementKind::NonblockingAssign {
                            lvalue: expr,
                            delay: None,
                            rvalue,
                        },
                        self.span_from(start),
                    )
                } else {
                    self.expect(TokenKind::Semicolon);
                    // §13.5 / A.6.9: a statement that is only a name is a
                    // subroutine call written without parentheses —
                    // `t;`, `u.t;`, `a.b.t;`, `pkg::t;`, `obj.m;`. Give it the
                    // same zero-argument `Call` shape as `t();`, so every
                    // later stage (blocking analysis, inlining, lint) sees a
                    // call instead of a bare read that does nothing.
                    let expr = match &expr.kind {
                        ExprKind::Ident(_) | ExprKind::MemberAccess(_) => {
                            let span = expr.span;
                            Expression::new(
                                ExprKind::Call(Box::new(CallData {
                                    func: Box::new(expr),
                                    args: Vec::new(),
                                })),
                                span,
                            )
                        }
                        _ => expr,
                    };
                    Statement::new(StatementKind::Expr(expr), self.span_from(start))
                }
            }
        }
    }

    /// One block item or statement of a sequential/parallel block or a
    /// subroutine body. IEEE 1800-2023 §11.13: a `let` may be declared in
    /// any of those (`block_item_declaration ::= ... | let_declaration`,
    /// A.2.8); it adds no statement (in a fork it must not become a
    /// process), it is expanded where it is used.
    pub(super) fn parse_block_item(&mut self, stmts: &mut Vec<Statement>) {
        // A compiler directive is not a statement: the statement grammar (A.6)
        // has no directive production. Closing directives — `endprotect` and
        // `endprotected` (legacy protected envelopes), `endcelldefine`
        // (§22.10), `end_keywords` (§22.14) — delimit a region, so dispatching
        // one to `parse_statement` consumed the block's own terminator and
        // desynced the rest of the file (measured: one stray `endprotect`
        // inside an if-block produced 15 cascade errors).
        let mut skipped_directive = false;
        while self.at(TokenKind::Directive) {
            let text = self.current_text();
            let bare = text.trim_start_matches('`');
            if !CLOSING_DIRECTIVES.contains(&bare) {
                break;
            }
            self.bump();
            skipped_directive = true;
        }
        // The skip may have landed on the block's terminator, where there is
        // no statement to collect. Return only for a token that also ends the
        // caller's loop -- a function/task body loops on `endfunction`/
        // `endtask`, not `end` (declarations.rs:519, :647) -- because returning
        // with the cursor unmoved would make that loop re-enter forever.
        if skipped_directive
            && self.at_any(&[
                TokenKind::KwEnd,
                TokenKind::KwJoin,
                TokenKind::KwJoin_any,
                TokenKind::KwJoin_none,
                TokenKind::KwEndfunction,
                TokenKind::KwEndtask,
                TokenKind::Eof,
            ])
        {
            return;
        }
        if self.at(TokenKind::KwLet) {
            self.parse_let_declaration();
            return;
        }
        let st = self.parse_statement();
        self.hide_let_names_of_stmt(&st);
        stmts.push(st);
    }

    fn parse_seq_block(&mut self) -> Statement {
        self.parse_seq_block_with_label(None)
    }

    fn parse_seq_block_with_label(&mut self, prefix_label: Option<crate::ast::Identifier>) -> Statement {
        let start = self.current_span().start;
        self.expect(TokenKind::KwBegin);
        let block_name = if self.eat(TokenKind::Colon).is_some() {
            Some(self.parse_identifier())
        } else {
            None
        };
        if let (Some(_), Some(bn)) = (&prefix_label, &block_name) {
            self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                format!(
                    "statement label and block name '{}' cannot both be specified on the same begin block (IEEE 1800-2023 §9.3.5)",
                    bn.name
                ),
                bn.span,
            ));
        }
        let name = block_name.or(prefix_label);
        let mut stmts = Vec::new();
        self.push_let_scope();
        while !self.at(TokenKind::KwEnd) && !self.at(TokenKind::Eof) {
            self.parse_block_item(&mut stmts);
        }
        self.pop_let_scope();
        self.check_block_redeclarations(&mut stmts);
        self.expect(TokenKind::KwEnd);
        // §9.3.4: an end label must match the block name (if any).
        match name {
            Some(ref n) => {
                let _ = self.parse_block_end_label_checked(&n.name);
            }
            None => {
                if let Some(l) = self.parse_end_label() {
                    self.unnamed_block_end_label(&l);
                }
            }
        }
        // Freeze only the used statement slots. Growth capacity is useful
        // while parsing, but otherwise stays resident in every shared block.
        let stmts = compact_syntax_list(stmts);
        Statement::new(
            StatementKind::SeqBlock { name, stmts: stmts.into() },
            self.span_from(start),
        )
    }

    fn parse_par_block(&mut self) -> Statement {
        self.parse_par_block_with_label(None)
    }

    fn parse_par_block_with_label(&mut self, prefix_label: Option<crate::ast::Identifier>) -> Statement {
        let start = self.current_span().start;
        self.expect(TokenKind::KwFork);
        let block_name = if self.eat(TokenKind::Colon).is_some() {
            Some(self.parse_identifier())
        } else {
            None
        };
        if let (Some(_), Some(bn)) = (&prefix_label, &block_name) {
            self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                format!(
                    "statement label and block name '{}' cannot both be specified on the same fork block (IEEE 1800-2023 §9.3.5)",
                    bn.name
                ),
                bn.span,
            ));
        }
        let name = block_name.or(prefix_label);
        let mut stmts = Vec::new();
        self.push_let_scope();
        while !self.at_any(&[
            TokenKind::KwJoin,
            TokenKind::KwJoin_any,
            TokenKind::KwJoin_none,
            TokenKind::Eof,
        ]) {
            self.parse_block_item(&mut stmts);
        }
        self.pop_let_scope();
        self.check_block_redeclarations(&mut stmts);
        let join_type = match self.current_kind() {
            TokenKind::KwJoin_any => {
                self.bump();
                JoinType::JoinAny
            }
            TokenKind::KwJoin_none => {
                self.bump();
                JoinType::JoinNone
            }
            _ => {
                self.expect(TokenKind::KwJoin);
                JoinType::Join
            }
        };
        // §9.3.4: a fork/join end label must match the fork name (if any).
        match name {
            Some(ref n) => {
                let _ = self.parse_block_end_label_checked(&n.name);
            }
            None => {
                if let Some(l) = self.parse_end_label() {
                    self.unnamed_block_end_label(&l);
                }
            }
        }
        let stmts = compact_syntax_list(stmts);
        Statement::new(
            StatementKind::ParBlock {
                name,
                join_type,
                stmts: stmts.into(),
            },
            self.span_from(start),
        )
    }

    fn parse_if_or_case(&mut self) -> Statement {
        let up = self.parse_unique_priority();
        if self.at(TokenKind::KwIf) {
            self.parse_if_with_priority(up)
        } else if self.at_any(&[TokenKind::KwCase, TokenKind::KwCasex, TokenKind::KwCasez]) {
            self.parse_case_with_priority(up)
        } else {
            self.parse_if_with_priority(up)
        }
    }

    fn parse_unique_priority(&mut self) -> Option<UniquePriority> {
        match self.current_kind() {
            TokenKind::KwUnique => {
                self.bump();
                Some(UniquePriority::Unique)
            }
            TokenKind::KwUnique0 => {
                self.bump();
                Some(UniquePriority::Unique0)
            }
            TokenKind::KwPriority => {
                self.bump();
                Some(UniquePriority::Priority)
            }
            _ => None,
        }
    }

    fn parse_if_with_priority(&mut self, up: Option<UniquePriority>) -> Statement {
        let start = self.current_span().start;
        self.expect(TokenKind::KwIf);
        self.expect(TokenKind::LParen);
        // Clear any stale bindings (e.g. from a `matches` in a prior
        // conditional expression) before this condition.
        self.pending_pattern_bindings.clear();
        let condition = self.parse_expression();
        self.expect(TokenKind::RParen);
        // §12.6.2: `if (expr matches pattern)` — the pattern's `.v` bindings are
        // visible in the then-branch. They are bound at RUNTIME from the matched
        // subject; a synthesized declaration here would re-initialise them to X
        // and clobber the binding. Elaboration knows they are declared.
        self.pending_pattern_bindings.clear();
        let then_stmt = self.parse_statement();
        let else_stmt = if self.eat(TokenKind::KwElse).is_some() {
            Some(Box::new(self.parse_statement()))
        } else {
            None
        };
        Statement::new(
            StatementKind::If {
                condition,
                then_stmt: Box::new(then_stmt),
                else_stmt,
                unique_priority: up,
            },
            self.span_from(start),
        )
    }

    fn parse_case_statement(&mut self) -> Statement {
        self.parse_case_with_priority(None)
    }

    fn parse_case_with_priority(&mut self, up: Option<UniquePriority>) -> Statement {
        let start = self.current_span().start;
        let kind = match self.bump().kind {
            TokenKind::KwCasex => CaseKind::Casex,
            TokenKind::KwCasez => CaseKind::Casez,
            _ => CaseKind::Case,
        };
        self.expect(TokenKind::LParen);
        let expr = self.parse_expression();
        self.expect(TokenKind::RParen);
        // Check for "inside" keyword
        let kind = if kind == CaseKind::Case && self.eat(TokenKind::KwInside).is_some() {
            CaseKind::CaseInside
        } else if matches!(kind, CaseKind::Casex | CaseKind::Casez)
            && self.at(TokenKind::KwInside)
            && crate::RELAX_CASEX_INSIDE.get()
        {
            // XEZIM_RELAX_CASEX_INSIDE (#626): only `case` takes `inside`
            // (A.6.7); read `casex (e) inside` as `case (e) inside`.
            let tok = self.bump();
            let span = self.token_span(tok);
            self.diagnostics
                .push(crate::diagnostics::Diagnostic::warning(
                    "`inside` follows only `case`; read as `case (...) inside` \
                     (IEEE 1800-2023 §12.5.4, A.6.7, XEZIM_RELAX_CASEX_INSIDE)",
                    span,
                ));
            CaseKind::CaseInside
        } else {
            kind
        };

        // IEEE 1800-2017 §12.6.1: pattern case statement
        // `case (expr) matches { pattern [&&& expr] : stmt } endcase`.
        // The pattern and its optional `&&& <guard>` are retained on the
        // CaseItem so the simulator can test them and bind the `.v` pattern
        // variables (which it injects as locals for the item's statement —
        // hence no VarDecl wrapper here, which would reset them to X).
        if self.eat(TokenKind::KwMatches).is_some() {
            let mut items = Vec::new();
            while !self.at(TokenKind::KwEndcase) && !self.at(TokenKind::Eof) {
                let istart = self.current_span().start;
                let before = self.pos;
                if self.eat(TokenKind::KwDefault).is_some() {
                    self.eat(TokenKind::Colon);
                    let stmt = self.parse_statement();
                    items.push(CaseItem {
                        patterns: Vec::new(),
                        is_default: true,
                        stmt,
                        span: self.span_from(istart),
                        pattern: None,
                        guard: None,
                    });
                } else {
                    self.pending_pattern_bindings.clear();
                    let pattern = self.parse_pattern();
                    // Optional pattern guard: `&&& <expression>`.
                    // `&&&` lexes as LogAnd (`&&`) followed by BitAnd (`&`).
                    let guard =
                        if self.at(TokenKind::LogAnd) && self.peek_kind() == TokenKind::BitAnd {
                            self.bump();
                            self.bump();
                            Some(self.parse_expression())
                        } else {
                            None
                        };
                    self.expect(TokenKind::Colon);
                    self.pending_pattern_bindings.clear();
                    let stmt = self.parse_statement();
                    items.push(CaseItem {
                        patterns: Vec::new(),
                        is_default: false,
                        stmt,
                        span: self.span_from(istart),
                        pattern: Some(Box::new(pattern)),
                        guard: guard.map(Box::new),
                    });
                }
                if self.pos == before {
                    self.bump();
                }
            }
            self.expect(TokenKind::KwEndcase);
            return Statement::new(
                StatementKind::Case {
                    unique_priority: up,
                    kind,
                    expr,
                    items,
                },
                self.span_from(start),
            );
        }

        let mut items = Vec::new();
        while !self.at(TokenKind::KwEndcase) && !self.at(TokenKind::Eof) {
            let istart = self.current_span().start;
            if self.eat(TokenKind::KwDefault).is_some() {
                self.eat(TokenKind::Colon);
                let stmt = self.parse_statement();
                items.push(CaseItem {
                    patterns: Vec::new(),
                    is_default: true,
                    stmt,
                    span: self.span_from(istart),
                    pattern: None,
                    guard: None,
                });
            } else {
                let mut patterns = Vec::new();
                loop {
                    if matches!(kind, CaseKind::CaseInside) && self.at(TokenKind::LBracket) {
                        patterns.push(self.parse_case_inside_range());
                    } else {
                        patterns.push(self.parse_expression());
                    }
                    if self.eat(TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::Colon);
                let stmt = self.parse_statement();
                items.push(CaseItem {
                    patterns,
                    is_default: false,
                    stmt,
                    span: self.span_from(istart),
                    pattern: None,
                    guard: None,
                });
            }
        }
        self.expect(TokenKind::KwEndcase);
        Statement::new(
            StatementKind::Case {
                unique_priority: up,
                kind,
                expr,
                items,
            },
            self.span_from(start),
        )
    }

    /// At an identifier followed by one or more balanced `[...]` groups and
    /// then an identifier: `typedef_t [packed-dims] var`, a declaration, as
    /// opposed to `arr[idx] = ...`. §7.4.1: a typedef may carry SEVERAL
    /// packed dims (`s_t [1:0][1:0] m;`), so every consecutive balanced group
    /// is walked before judging.
    fn peek_is_packed_dims_then_identifier(&self) -> bool {
        if self.peek_kind() != TokenKind::LBracket {
            return false;
        }
        let mut depth: i32 = 0;
        let mut k: usize = 0;
        let mut next_after = TokenKind::Eof;
        loop {
            let kind = self.peek_kind_n(k + 1);
            match kind {
                TokenKind::LBracket => depth += 1,
                TokenKind::RBracket => {
                    depth -= 1;
                    if depth == 0 {
                        next_after = self.peek_kind_n(k + 2);
                        if next_after != TokenKind::LBracket {
                            break;
                        }
                    }
                }
                TokenKind::Eof => break,
                _ => {}
            }
            k += 1;
            if k > 64 {
                break;
            }
        }
        matches!(next_after, TokenKind::Identifier)
    }

    fn parse_for_statement(&mut self) -> Statement {
        let start = self.current_span().start;
        self.expect(TokenKind::KwFor);
        self.expect(TokenKind::LParen);
        // Init — IEEE 1800-2023 §12.7.1 allows a comma-separated list, each
        // entry either a fresh `<type> name = expr` or a bare `lv = rv`.
        // Used by macros like svlib's `foreach_line` that expand to
        //   for (int x =(fid), int y=(start), string z="" ; ... ; ...)
        let mut init = Vec::new();
        // §12.7.1: `for (int j = 0, k = 10; …)` — a bare `name = expr` after
        // a typed entry CONTINUES that declaration with the same data type
        // (the grammar forbids mixing declarations and plain assignments).
        let mut decl_dt: Option<DataType> = None;
        if !self.at(TokenKind::Semicolon) {
            loop {
                // Optional `var`/`const` lifetime/qualifier prefix on a typed
                // init declaration: `for (var int i = 1, bit c = 0; …)`.
                let var_prefix =
                    matches!(self.current_kind(), TokenKind::KwVar | TokenKind::KwConst);
                if var_prefix {
                    self.bump();
                    // §12.7.1: a for-loop variable declaration names a data
                    // type; `var` with only a range or signing has none.
                    if crate::strict_checks()
                        && matches!(
                            self.current_kind(),
                            TokenKind::LBracket | TokenKind::KwSigned | TokenKind::KwUnsigned
                        )
                    {
                        self.error(
                            "a for-loop variable declaration needs a data type \
                             (IEEE 1800-2017 §12.7.1)",
                        );
                    }
                }
                if var_prefix
                    || self.is_data_type_keyword()
                    || (self.at(TokenKind::Identifier)
                        && (matches!(
                            self.peek_kind(),
                            TokenKind::Identifier | TokenKind::DoubleColon | TokenKind::Hash
                        ) || self.peek_is_packed_dims_then_identifier()))
                {
                    let dt = self.parse_data_type();
                    let name = self.parse_identifier();
                    self.expect(TokenKind::Assign);
                    let val = self.parse_expression();
                    decl_dt = Some(dt.clone());
                    init.push(ForInit::VarDecl {
                        data_type: dt,
                        name,
                        init: val,
                    });
                } else if decl_dt.is_some()
                    && self.at(TokenKind::Identifier)
                    && self.peek_kind() == TokenKind::Assign
                {
                    let name = self.parse_identifier();
                    self.expect(TokenKind::Assign);
                    let val = self.parse_expression();
                    init.push(ForInit::VarDecl {
                        data_type: decl_dt.clone().unwrap(),
                        name,
                        init: val,
                    });
                } else {
                    let lv = self.parse_expression();
                    self.expect(TokenKind::Assign);
                    let rv = self.parse_expression();
                    init.push(ForInit::Assign {
                        lvalue: lv,
                        rvalue: rv,
                    });
                }
                if self.eat(TokenKind::Comma).is_none() {
                    break;
                }
            }
        }
        self.expect(TokenKind::Semicolon);
        for it in &init {
            if let ForInit::VarDecl { name, .. } = it {
                let n = name.name.clone();
                self.hide_let_name(&n);
            }
        }
        let condition = if !self.at(TokenKind::Semicolon) {
            Some(self.parse_expression())
        } else {
            None
        };
        self.expect(TokenKind::Semicolon);
        let mut step = Vec::new();
        if !self.at(TokenKind::RParen) {
            loop {
                // Step can be assignment (i = i + 1 / i += 2) or expression (i++).
                let expr = self.parse_lvalue_or_expr();
                if self.at(TokenKind::Assign)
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
                        TokenKind::ArithShiftLeftAssign,
                        TokenKind::ArithShiftRightAssign,
                    ])
                {
                    let op_kind = self.current_kind();
                    self.bump();
                    let rhs = self.parse_expression();
                    let span = self.span_from(start);
                    let rvalue = match op_kind {
                        TokenKind::PlusAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::Add,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            span,
                        ),
                        TokenKind::MinusAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::Sub,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            span,
                        ),
                        TokenKind::StarAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::Mul,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            span,
                        ),
                        TokenKind::SlashAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::Div,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            span,
                        ),
                        TokenKind::PercentAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::Mod,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            span,
                        ),
                        TokenKind::AndAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::BitAnd,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            span,
                        ),
                        TokenKind::OrAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::BitOr,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            span,
                        ),
                        TokenKind::XorAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::BitXor,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            span,
                        ),
                        TokenKind::ShiftLeftAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::ShiftLeft,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            span,
                        ),
                        TokenKind::ShiftRightAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::ShiftRight,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            span,
                        ),
                        TokenKind::ArithShiftLeftAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::ArithShiftLeft,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            span,
                        ),
                        TokenKind::ArithShiftRightAssign => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::ArithShiftRight,
                                left: Box::new(expr.clone()),
                                right: Box::new(rhs),
                            },
                            span,
                        ),
                        _ => rhs,
                    };
                    step.push(Expression::new(
                        ExprKind::AssignExpr {
                            lvalue: Box::new(expr),
                            rvalue: Box::new(rvalue),
                        },
                        span,
                    ));
                } else {
                    step.push(expr);
                }
                if !self.eat(TokenKind::Comma).is_some() {
                    break;
                }
            }
        }
        self.expect(TokenKind::RParen);
        let body = self.parse_statement();
        Statement::new(
            StatementKind::For {
                init,
                condition,
                step,
                body: Box::new(body),
            },
            self.span_from(start),
        )
    }

    fn parse_foreach_statement(&mut self) -> Statement {
        let start = self.current_span().start;
        self.expect(TokenKind::KwForeach);
        self.expect(TokenKind::LParen);

        // Array name: a ps_or_hierarchical_array_identifier (§12.7.3) —
        // hierarchical, package- or class-scoped, with any selects on
        // the way to the array itself. The trailing `[loop_variables]`
        // is read below, so the name parse leaves it in place.
        let array_hier = self.parse_hierarchical_identifier();
        let array_expr = if self.at(TokenKind::Hash) && self.peek_kind() == TokenKind::LParen {
            self.parse_foreach_parameterized_scope(array_hier, start)
        } else {
            Expression::new(ExprKind::Ident(Box::new(array_hier)), self.span_from(start))
        };

        let mut vars = Vec::new();
        self.expect(TokenKind::LBracket);
        loop {
            if self.at(TokenKind::RBracket) {
                break;
            }
            if self.at(TokenKind::Comma) {
                vars.push(None);
            } else {
                vars.push(Some(self.parse_identifier()));
            }
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::RBracket);

        self.expect(TokenKind::RParen);
        for v in vars.iter().flatten() {
            let n = v.name.clone();
            self.hide_let_name(&n);
        }
        let body = self.parse_statement();
        Statement::new(
            StatementKind::Foreach {
                array: array_expr,
                vars,
                body: Box::new(body),
            },
            self.span_from(start),
        )
    }

    /// §8.25 with §12.7.3: the array of a `foreach` may be named through
    /// a parameterized class scope — `foreach (p::lib#(W)::seqs[i])`,
    /// `foreach (lib#(W)::seqs[i])`, nested specializations, a selected
    /// row (`…::a[k][i]`) or a member below one (`…::o.arr[i]`).
    /// `parse_hierarchical_identifier` stops at the `#`, so lower the
    /// path it read to the MemberAccess chain the expression parser
    /// builds for the same spelling, then keep reading `#(…)`, `::`/`.`
    /// members and internal selects as it does: the array expression is
    /// then exactly the `MemberAccess(Specialization(…), member)` shape
    /// every other `cls#(params)::member` reference carries, and the
    /// simulator keys the static collection per specialization from it.
    /// An unparameterized array keeps its flat `Ident` shape untouched.
    fn parse_foreach_parameterized_scope(
        &mut self,
        hier: crate::ast::expr::HierarchicalIdentifier,
        start: u32,
    ) -> Expression {
        use crate::ast::expr::{HierPathSegment, HierarchicalIdentifier};
        let span = hier.span;
        let mut segments = hier.path.into_iter();
        let first = segments.next().expect("hierarchical path is non-empty");
        let mut expr = Expression::new(
            ExprKind::Ident(Box::new(HierarchicalIdentifier {
                root: hier.root,
                module_scoped: hier.module_scoped,
                path: vec![HierPathSegment {
                    name: first.name,
                    selects: Vec::new(),
                    scoped: first.scoped,
                }],
                span,
                cached_signal_id: crate::ast::cache::SignalCache::new(None),
                cached_resolved_name: crate::ast::cache::NameCache::new(),
                bound: hier.bound,
            })),
            self.span_from(start),
        );
        for sel in first.selects {
            expr = Expression::new(
                ExprKind::Index {
                    expr: Box::new(expr),
                    index: Box::new(sel),
                },
                self.span_from(start),
            );
        }
        for seg in segments {
            expr = Expression::new(
                ExprKind::MemberAccess(Box::new(crate::ast::expr::MemberAccessData {
                    expr: Box::new(expr),
                    member: seg.name,
                    scoped: seg.scoped,
                })),
                self.span_from(start),
            );
            for sel in seg.selects {
                expr = Expression::new(
                    ExprKind::Index {
                        expr: Box::new(expr),
                        index: Box::new(sel),
                    },
                    self.span_from(start),
                );
            }
        }
        loop {
            if self.at(TokenKind::Hash) && self.peek_kind() == TokenKind::LParen {
                let text = self.parse_hash_param_text();
                expr = Expression::new(
                    ExprKind::Specialization(Box::new(crate::ast::expr::SpecializationData {
                        base: Box::new(expr),
                        type_args_text: text,
                    })),
                    self.span_from(start),
                );
                // A class scope names a member of the specialization;
                // `foreach (lib#(W)[i])` names no array at all.
                if !self.at(TokenKind::DoubleColon) {
                    self.error(
                        "expected `::` and a member name after a parameterized \
                         class scope in a foreach array (IEEE 1800-2023 §8.25, §12.7.3)",
                    );
                    break;
                }
            } else if self.at(TokenKind::DoubleColon) || self.at(TokenKind::Dot) {
                let scoped = self.at(TokenKind::DoubleColon);
                self.bump();
                let member = self.parse_identifier();
                expr = Expression::new(
                    ExprKind::MemberAccess(Box::new(crate::ast::expr::MemberAccessData {
                        expr: Box::new(expr),
                        member,
                        scoped,
                    })),
                    self.span_from(start),
                );
            } else if self.at(TokenKind::LBracket) && self.bracket_is_internal_select() {
                // A select on the way to the array (`a[k][i]`,
                // `o[k].arr[i]`): a chain link follows its `]`. The
                // final bracket holds the loop variables and is left
                // for the caller, as in parse_hierarchical_identifier.
                self.bump();
                let idx = self.parse_expression();
                self.expect(TokenKind::RBracket);
                expr = Expression::new(
                    ExprKind::Index {
                        expr: Box::new(expr),
                        index: Box::new(idx),
                    },
                    self.span_from(start),
                );
            } else {
                break;
            }
        }
        expr
    }

    /// The current `[` opens an internal select — past its balanced
    /// `]` a `.`, `::` or another `[` continues the name — rather than
    /// the final bracket of a `foreach` header.
    fn bracket_is_internal_select(&self) -> bool {
        let mut p = self.pos + 1;
        let mut depth = 1;
        while depth > 0 && p < self.tokens.len() {
            match self.tokens[p].kind {
                TokenKind::LBracket => depth += 1,
                TokenKind::RBracket => depth -= 1,
                _ => {}
            }
            p += 1;
        }
        self.tokens.get(p).is_some_and(|t| {
            matches!(
                t.kind,
                TokenKind::Dot | TokenKind::DoubleColon | TokenKind::LBracket
            )
        })
    }

    fn parse_while_statement(&mut self) -> Statement {
        let start = self.current_span().start;
        self.expect(TokenKind::KwWhile);
        self.expect(TokenKind::LParen);
        let condition = self.parse_expression();
        self.expect(TokenKind::RParen);
        let body = self.parse_statement();
        Statement::new(
            StatementKind::While {
                condition,
                body: Box::new(body),
            },
            self.span_from(start),
        )
    }

    fn parse_do_while_statement(&mut self) -> Statement {
        let start = self.current_span().start;
        self.expect(TokenKind::KwDo);
        let body = self.parse_statement();
        self.expect(TokenKind::KwWhile);
        self.expect(TokenKind::LParen);
        let condition = self.parse_expression();
        self.expect(TokenKind::RParen);
        self.expect(TokenKind::Semicolon);
        Statement::new(
            StatementKind::DoWhile {
                body: Box::new(body),
                condition,
            },
            self.span_from(start),
        )
    }

    fn parse_repeat_statement(&mut self) -> Statement {
        let start = self.current_span().start;
        self.expect(TokenKind::KwRepeat);
        self.expect(TokenKind::LParen);
        let count = self.parse_expression();
        self.expect(TokenKind::RParen);
        let body = self.parse_statement();
        Statement::new(
            StatementKind::Repeat {
                count,
                body: Box::new(body),
            },
            self.span_from(start),
        )
    }

    /// IEEE 1800-2017 §9.4.5: intra-assignment timing control that may appear
    /// between the `=`/`<=` and the RHS expression — `#delay`, `@event`, or
    /// `repeat(N) @event`. Parsed and discarded (the value is assigned; the
    /// wait/repeat is not modeled), so `a = repeat(3) @(posedge clk) b;`
    /// parses instead of erroring on the leading `repeat`.
    pub(super) fn skip_intra_assignment_timing(&mut self, blocking: bool) {
        let atom = self.current_kind();
        let timing = matches!(
            atom,
            TokenKind::KwRepeat | TokenKind::At | TokenKind::Hash
        );
        if blocking && timing && self.always_comb_latch_depth > 0 {
            // A blocking intra-assignment control suspends the procedure.
            self.error(
                "timing control is not allowed in an always_comb or always_latch process \
                 (IEEE 1800-2017 §9.2.2.2/§9.2.2.3)",
            );
        }
        match self.current_kind() {
            TokenKind::KwRepeat => {
                self.bump();
                if self.eat(TokenKind::LParen).is_some() {
                    let _ = self.parse_expression();
                    self.expect(TokenKind::RParen);
                }
                if self.at(TokenKind::At) {
                    let _ = self.parse_event_control();
                }
            }
            TokenKind::At => {
                let _ = self.parse_event_control();
            }
            TokenKind::Hash => {
                self.bump();
                if self.eat(TokenKind::LParen).is_some() {
                    let first = self.parse_expression();
                    let _ = self.parse_mintypmax_rest(first);
                    self.expect(TokenKind::RParen);
                } else {
                    // `#5`, `#delay_id`, `#1.5ns` — consume the single delay
                    // token (number / time / identifier).
                    self.bump();
                }
            }
            _ => {}
        }
    }

    pub(super) fn parse_event_control(&mut self) -> EventControl {
        self.expect(TokenKind::At);
        if self.eat(TokenKind::Star).is_some() {
            return EventControl::Star;
        }
        if self.eat(TokenKind::LParen).is_some() {
            if self.eat(TokenKind::Star).is_some() {
                self.expect(TokenKind::RParen);
                return EventControl::ParenStar;
            }
            let events = self.parse_event_expression_list();
            self.expect(TokenKind::RParen);
            EventControl::EventExpr(events)
        } else if self.at(TokenKind::KwThis) && crate::RELAX_EVENT_THIS.get() {
            // XEZIM_RELAX_EVENT_THIS (#625): a hierarchical identifier cannot
            // start with `this` (A.6.5), so `@this.ev` needs parentheses;
            // read it as `@(this.ev)`, as other tools do.
            let span = self.current_span();
            self.diagnostics
                .push(crate::diagnostics::Diagnostic::warning(
                    "an event control on `this.` needs parentheses; read as `@(this. ...)` \
                     (IEEE 1800-2017 §9.4.2, A.6.5, XEZIM_RELAX_EVENT_THIS)",
                    span,
                ));
            EventControl::EventExpr(self.parse_event_expression_term())
        } else {
            let start = self.current_span().start;
            let expr = self.parse_hierarchical_identifier_expr();
            // §9.4.2: `@name` is `@(name)`. A plain identifier keeps the bare
            // form; a member name (`@vif.cb`, `@h.ev`) takes the one-term
            // event expression the parenthesized spelling builds, so it
            // resolves through bound vifs and clocking blocks the same way.
            // As a bare form `@vif.cb` had no sensitivity and returned at once.
            if matches!(expr.kind, ExprKind::Ident(_)) {
                EventControl::HierIdentifier(expr)
            } else {
                EventControl::EventExpr(vec![EventExpr {
                    edge: None,
                    expr,
                    iff: None,
                    span: self.span_from(start),
                }])
            }
        }
    }

    /// §9.4.2 / A.6.5: flatten parenthesized unions into event terms,
    /// retaining a separate edge and iff for each term.
    pub(super) fn parse_event_expression_list(&mut self) -> Vec<EventExpr> {
        let mut events = self.parse_event_expression_term();
        while self.eat(TokenKind::KwOr).is_some() || self.eat(TokenKind::Comma).is_some() {
            events.extend(self.parse_event_expression_term());
        }
        events
    }

    pub(super) fn parse_event_expression_term(&mut self) -> Vec<EventExpr> {
        let start = self.current_span().start;
        // A parenthesized event expression can contain edge keywords and
        // unions. A parenthesized arithmetic expression must still reach
        // the expression parser, including operators after its closing ')'.
        if self.at(TokenKind::LParen) {
            let saved = self.pos;
            let diagnostics = self.diagnostics.len();
            self.bump();
            let group = self.parse_event_expression_list();
            let closed = self.eat(TokenKind::RParen).is_some();
            if closed
                && self.diagnostics.len() == diagnostics
                && (group.len() > 1 || group.iter().any(|e| e.edge.is_some() || e.iff.is_some()))
            {
                return group;
            }
            self.pos = saved;
            self.diagnostics.truncate(diagnostics);
        }
        let edge = match self.current_kind() {
            TokenKind::KwPosedge => {
                self.bump();
                Some(Edge::Posedge)
            }
            TokenKind::KwNegedge => {
                self.bump();
                Some(Edge::Negedge)
            }
            TokenKind::KwEdge => {
                self.bump();
                Some(Edge::Edge)
            }
            _ => None,
        };
        let parsed = self.parse_expression();
        let (expr, iff) = match parsed.kind {
            ExprKind::Binary {
                op: BinaryOp::Iff,
                left,
                right,
            } => (*left, Some(*right)),
            other => {
                let expr = Expression::new(other, parsed.span);
                let iff = self.eat(TokenKind::KwIff).map(|_| self.parse_expression());
                (expr, iff)
            }
        };
        // §14.14: `$global_clock` is the event of the global clocking.
        let span = self.span_from(start);
        self.resolve_global_clock_event(EventExpr {
            edge,
            expr,
            iff,
            span,
        })
    }

    /// §16.14.4 `restrict property ( property_spec ) ;`: a constraint for
    /// formal tools, which a simulator does not check. Consumed whole.
    pub(super) fn skip_restrict_property(&mut self) {
        self.bump(); // restrict
        self.expect(TokenKind::KwProperty);
        if self.eat(TokenKind::LParen).is_some() {
            let mut depth = 1usize;
            while depth > 0 && !self.at(TokenKind::Eof) {
                match self.current_kind() {
                    TokenKind::LParen => depth += 1,
                    TokenKind::RParen => depth -= 1,
                    _ => {}
                }
                self.bump();
            }
        }
        self.expect(TokenKind::Semicolon);
    }

    /// §16.4: the pass and fail statements of a deferred immediate assertion
    /// (`assert #0`, `assert final`) are each a single subroutine call: a
    /// task, task method, void function or system task call, or a function
    /// call cast to `void`. A null statement omits the action. A simple
    /// immediate assertion takes any statement.
    fn check_deferred_action(&mut self, deferred: Option<DeferredAssertion>, s: &Statement) {
        if deferred.is_none() || !crate::strict_checks() {
            return;
        }
        let valid_action = match &s.kind {
            StatementKind::Null => true,
            StatementKind::Expr(e) => {
                let mut e = e;
                while let ExprKind::Paren(p) = &e.kind {
                    e = p;
                }
                matches!(
                    e.kind,
                    ExprKind::Call(_)
                        | ExprKind::SystemCall(_)
                        | ExprKind::Ident(_)
                        | ExprKind::MemberAccess(_)
                )
            }
            _ => false,
        };
        if !valid_action {
            self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                "the pass and fail statements of a deferred assertion must each be a single \
                 subroutine call (IEEE 1800-2017 §16.4)",
                s.span,
            ));
        }
    }

    pub(super) fn parse_assertion_statement(&mut self) -> AssertionStatement {
        let start = self.current_span().start;
        let kind = match self.bump().kind {
            TokenKind::KwAssume => AssertionKind::Assume,
            TokenKind::KwCover => AssertionKind::Cover,
            _ => AssertionKind::Assert,
        };
        // Handle `assert final` and `assert #0`
        let mut deferred = self
            .eat(TokenKind::KwFinal)
            .map(|_| crate::ast::stmt::DeferredAssertion::Final);
        if self.at(TokenKind::Hash) {
            deferred = Some(crate::ast::stmt::DeferredAssertion::Observed);
            self.bump();
            // Skip delay value (could be `#0` or `#(0)`)
            if self.at(TokenKind::LParen) {
                let mut d = 1;
                self.bump();
                while !self.at(TokenKind::Eof) && d > 0 {
                    match self.current_kind() {
                        TokenKind::LParen => d += 1,
                        TokenKind::RParen => d -= 1,
                        _ => {}
                    }
                    self.bump();
                }
            } else {
                self.bump();
            }
        }
        // §16.14.3 `cover sequence (...)` runs on the concurrent-cover
        // machinery and counts every match of the sequence.
        let is_sequence = kind == AssertionKind::Cover && self.eat(TokenKind::KwSequence).is_some();
        let is_property = is_sequence || self.eat(TokenKind::KwProperty).is_some();
        self.expect(TokenKind::LParen);
        // LRM §16.6 property_spec grammar:
        //   [ clocking_event ] [ disable iff ( expr_or_dist ) ] property_expr
        // Parse the optional clocking event FIRST, then the optional
        // `disable iff` clause, so BOTH orderings work:
        //   @(posedge clk) disable iff (!rst_n) body   (explicit clock)
        //   disable iff (!rst_n) body                  (default clocking)
        // Captured as Binary{SvaDisableIff, guard, body}: the executor
        // cancels every attempt in flight while the guard is true.
        let clk_event = if self.at(TokenKind::At) {
            self.bump(); // @
            Some(self.parse_sva_clock_event())
        } else {
            None
        };
        let disable_guard = if self.at(TokenKind::KwDisable) && self.peek_kind() == TokenKind::KwIff
        {
            self.bump(); // disable
            self.bump(); // iff
            let _ = self.eat(TokenKind::LParen);
            let g = self.parse_expression();
            let _ = self.eat(TokenKind::RParen);
            Some(g)
        } else {
            None
        };
        // Property context: `and` / `or` are property operators here
        // (§16.12.3 / §16.12.4), not event-list separators.
        let prev_sva = self.in_sva_seq;
        self.in_sva_seq = true;
        let body_inner = self.parse_expression();
        self.in_sva_seq = prev_sva;
        // §16.10: an assertion's own property declares no local variables.
        self.check_sva_match_assignments(&body_inner, &[]);
        let body = if let Some(g) = disable_guard {
            let span = body_inner.span;
            Expression::new(
                ExprKind::Binary {
                    op: crate::ast::expr::BinaryOp::SvaDisableIff,
                    left: Box::new(g),
                    right: Box::new(body_inner),
                },
                span,
            )
        } else {
            body_inner
        };
        self.expect(TokenKind::RParen);
        let action = if !self.at(TokenKind::Semicolon) && !self.at(TokenKind::KwElse) {
            let s = self.parse_statement();
            self.check_deferred_action(deferred, &s);
            Some(Box::new(s))
        } else {
            if self.at(TokenKind::Semicolon) {
                self.bump();
            }
            None
        };
        let else_action = if self.eat(TokenKind::KwElse).is_some() {
            let s = self.parse_statement();
            self.check_deferred_action(deferred, &s);
            Some(Box::new(s))
        } else {
            None
        };
        self.eat(TokenKind::Semicolon);
        let expr = if let Some(events) = clk_event {
            Expression::new(
                ExprKind::SvaClocked(Box::new(SvaClockedData {
                    events,
                    body: Box::new(body),
                })),
                self.span_from(start),
            )
        } else {
            body
        };
        AssertionStatement {
            kind,
            expr,
            action,
            else_action,
            is_property,
            is_sequence,
            deferred,
            label: None,
            procedural: false,
            inferred_clock: None,
            span: self.span_from(start),
        }
    }

    /// §16.17 `expect (@(clk) b0 ##d1 b1 ...) pass else fail;` BLOCKS the
    /// process: one attempt starts at the next clocking event and the
    /// statement completes when that attempt passes or fails. A property that
    /// is a chain of boolean expressions separated by constant cycle delays
    /// is lowered here to the equivalent procedural wait-and-check sequence.
    /// A delay RANGE (`##[lo:hi]`, `##[lo:$]`, `##[*]`, `##[+]`) is lowered
    /// only on the LAST boolean: the check retries each cycle until it holds
    /// or the range is exhausted. A range earlier in the chain would need
    /// backtracking (a later boolean failing can be rescued by a later match
    /// of the ranged one), so that shape returns `None`. Any other shape (no
    /// explicit clock, `disable iff`, repetition, sampled-value functions,
    /// implication) also returns `None` and keeps the assertion form.
    fn lower_expect(a: &AssertionStatement, span: crate::ast::Span) -> Option<Statement> {
        let ExprKind::SvaClocked(bx_sva_clocked) = &a.expr.kind else {
            return None;
        };
        let (events, body) = (&bx_sva_clocked.events, &bx_sva_clocked.body);
        // (earliest cycles before, latest cycles before or None for `$`, bool)
        let mut steps: Vec<(u64, Option<u64>, Expression)> = Vec::new();
        let mut pending = (0u64, Some(0u64));
        if !Self::expect_steps(body, &mut steps, &mut pending)
            || pending != (0, Some(0))
            || steps.is_empty()
        {
            return None;
        }
        // Only the last step may carry a true range, and a bounded range is
        // unrolled, so cap its width.
        let last = steps.len() - 1;
        for (i, (lo, hi, _)) in steps.iter().enumerate() {
            match hi {
                Some(hi) if hi < lo => return None,
                Some(hi) if hi > lo && (i != last || hi - lo > 4096) => return None,
                None if i != last => return None,
                _ => {}
            }
        }
        let stmt = |kind: StatementKind| Statement::new(kind, span);
        let wait = stmt(StatementKind::TimingControl {
            control: TimingControl::Event(EventControl::EventExpr(events.clone())),
            stmt: Box::new(stmt(StatementKind::Null)),
        });
        let pass = a
            .action
            .as_deref()
            .cloned()
            .unwrap_or_else(|| stmt(StatementKind::Null));
        // §16.17: with no else clause a failure calls `$error`.
        let fail = a.else_action.as_deref().cloned().unwrap_or_else(|| {
            stmt(StatementKind::Expr(Expression::new(
                ExprKind::SystemCall(Box::new(SystemCallData {
                    name: "$error".to_string(),
                    args: vec![Expression::new(
                        ExprKind::StringLiteral("expect property failed".to_string()),
                        span,
                    )],
                })),
                span,
            )))
        });
        let repeat_wait = |n: u64| {
            let count = Expression::new(
                ExprKind::Number(Box::new(NumberLiteral::Integer {
                    size: None,
                    signed: false,
                    base: NumberBase::Decimal,
                    value: n.to_string(),
                    cached_val: crate::ast::cache::LiteralCache::new(None),
                })),
                span,
            );
            stmt(StatementKind::Repeat {
                count,
                body: Box::new(wait.clone()),
            })
        };
        let mut inner = pass;
        for (lo, hi, cond) in steps.into_iter().rev() {
            inner = match hi {
                // Fixed delay: check once.
                Some(hi) if hi == lo => stmt(StatementKind::If {
                    unique_priority: None,
                    condition: cond,
                    then_stmt: Box::new(inner),
                    else_stmt: Some(Box::new(fail.clone())),
                }),
                // Bounded range on the last boolean: retry each cycle.
                Some(hi) => {
                    let mut chain = stmt(StatementKind::If {
                        unique_priority: None,
                        condition: cond.clone(),
                        then_stmt: Box::new(inner.clone()),
                        else_stmt: Some(Box::new(fail.clone())),
                    });
                    for _ in lo..hi {
                        chain = stmt(StatementKind::If {
                            unique_priority: None,
                            condition: cond.clone(),
                            then_stmt: Box::new(inner.clone()),
                            else_stmt: Some(Box::new(stmt(StatementKind::SeqBlock {
                                name: None,
                                stmts: vec![wait.clone(), chain].into(),
                            }))),
                        });
                    }
                    chain
                }
                // Unbounded range on the last boolean: retry until it holds.
                // The action belongs to the user's enclosing loop. Run it
                // outside the synthetic loop so break and continue keep their target.
                None => {
                    let retry = stmt(StatementKind::Forever {
                        body: Box::new(stmt(StatementKind::If {
                            unique_priority: None,
                            condition: cond,
                            then_stmt: Box::new(stmt(StatementKind::Break)),
                            else_stmt: Some(Box::new(wait.clone())),
                        })),
                    });
                    stmt(StatementKind::SeqBlock {
                        name: None,
                        stmts: vec![retry, inner].into(),
                    })
                }
            };
            if lo > 0 {
                inner = stmt(StatementKind::SeqBlock {
                    name: None,
                    stmts: vec![repeat_wait(lo), inner].into(),
                });
            }
        }
        Some(stmt(StatementKind::SeqBlock {
            name: None,
            stmts: vec![wait, inner].into(),
        }))
    }

    /// Flatten `b0 ##d1 b1 ##[lo:hi] b2` (as parsed: `SeqAnd` over
    /// `HashHash` nodes) into `(earliest, latest, boolean)` steps, where a
    /// fixed delay `##d` is `(d, Some(d))` and `##[lo:$]` is `(lo, None)`.
    /// False for anything that is not a constant-delay chain of plain
    /// boolean expressions.
    fn expect_steps(
        e: &Expression,
        out: &mut Vec<(u64, Option<u64>, Expression)>,
        pending: &mut (u64, Option<u64>),
    ) -> bool {
        fn const_u64(e: &Expression) -> Option<u64> {
            use crate::ast::expr::{NumberBase, NumberLiteral};
            let ExprKind::Number(bx_number) = &e.kind else {
                return None;
            };
            let NumberLiteral::Integer { value, base, size, signed, .. } = &**bx_number else {
                return None;
            };
            let radix = match base {
                NumberBase::Binary => 2,
                NumberBase::Octal => 8,
                NumberBase::Decimal => 10,
                NumberBase::Hex => 16,
            };
            let mut n = u64::from_str_radix(&value.replace('_', ""), radix).ok()?;
            if let Some(width @ 1..=64) = *size {
                n &= u64::MAX >> (64 - width);
                if *signed && n >> (width - 1) != 0 {
                    return None;
                }
            }
            Some(n)
        }
        match &e.kind {
            ExprKind::Binary {
                op: BinaryOp::SeqAnd,
                left,
                right,
            } => Self::expect_steps(left, out, pending) && Self::expect_steps(right, out, pending),
            ExprKind::Binary {
                op: BinaryOp::HashHash,
                left,
                right,
            } => {
                let (lo, hi) = match &left.kind {
                    ExprKind::Range(range_lo, range_hi) => {
                        let Some(lo) = const_u64(range_lo) else {
                            return false;
                        };
                        let hi = match &range_hi.kind {
                            ExprKind::Dollar => None,
                            _ => match const_u64(range_hi) {
                                Some(hi) => Some(hi),
                                None => return false,
                            },
                        };
                        (lo, hi)
                    }
                    _ => match const_u64(left) {
                        Some(n) => (n, Some(n)),
                        None => return false,
                    },
                };
                let Some(sum) = pending.0.checked_add(lo) else { return false };
                pending.0 = sum;
                pending.1 = match (pending.1, hi) {
                    (Some(a), Some(b)) => {
                        let Some(sum) = a.checked_add(b) else { return false };
                        Some(sum)
                    },
                    _ => None,
                };
                Self::expect_steps(right, out, pending)
            }
            ExprKind::Paren(inner) if !Self::expect_bool(inner) => {
                Self::expect_steps(inner, out, pending)
            }
            _ if Self::expect_bool(e) => {
                let (lo, hi) = std::mem::replace(pending, (0, Some(0)));
                out.push((lo, hi, e.clone()));
                true
            }
            _ => false,
        }
    }

    /// A plain boolean expression: no sequence/property operator and no
    /// sampled-value function (those need the assertion engine's history).
    fn expect_bool(e: &Expression) -> bool {
        use crate::ast::expr::UnaryOp;
        match &e.kind {
            ExprKind::Number(_) | ExprKind::Ident(_) | ExprKind::StringLiteral(_) => true,
            ExprKind::Paren(x) => Self::expect_bool(x),
            ExprKind::Unary { op, operand } => {
                !matches!(
                    op,
                    UnaryOp::HashHash | UnaryOp::SEventually | UnaryOp::SAlways
                ) && Self::expect_bool(operand)
            }
            ExprKind::Binary { op, left, right } => {
                !matches!(
                    op,
                    BinaryOp::Assign
                        | BinaryOp::OrMinusArrow
                        | BinaryOp::OrFatArrow
                        | BinaryOp::HashHash
                        | BinaryOp::Iff
                        | BinaryOp::Throughout
                        | BinaryOp::Within
                        | BinaryOp::Intersect
                        | BinaryOp::SeqAnd
                        | BinaryOp::SeqOr
                        | BinaryOp::Until
                        | BinaryOp::SUntil
                        | BinaryOp::SvaAnd
                        | BinaryOp::SvaDisableIff
                ) && Self::expect_bool(left)
                    && Self::expect_bool(right)
            }
            ExprKind::Conditional {
                condition,
                then_expr,
                else_expr,
            } => {
                Self::expect_bool(condition)
                    && Self::expect_bool(then_expr)
                    && Self::expect_bool(else_expr)
            }
            ExprKind::Index { expr, index } => Self::expect_bool(expr) && Self::expect_bool(index),
            ExprKind::RangeSelect(bx_range_select) => { let (expr, left, right) = (&bx_range_select.expr, &bx_range_select.left, &bx_range_select.right); Self::expect_bool(expr) && Self::expect_bool(left) && Self::expect_bool(right) },
            ExprKind::MemberAccess(bx_member_access1) => { let expr = &bx_member_access1.expr; Self::expect_bool(expr) },
            ExprKind::Concatenation(xs) => xs.iter().all(Self::expect_bool),
            ExprKind::SystemCall(bx_system_call) => {let (name, args) = (&bx_system_call.name, &bx_system_call.args);
                !matches!(
                    name.as_str(),
                    "$rose" | "$fell" | "$stable" | "$changed" | "$past" | "$sampled"
                ) && args.iter().all(Self::expect_bool)
            }
            _ => false,
        }
    }

    /// `randcase { weight : statement }+ endcase`
    /// Lowered to `if (w0 != 0) s0 else if (w1 != 0) s1 else ...`.
    fn parse_randcase(&mut self) -> Statement {
        let start = self.current_span().start;
        self.expect(TokenKind::KwRandcase);
        let mut items: Vec<(Expression, Statement)> = Vec::new();
        while !self.at(TokenKind::KwEndcase) && !self.at(TokenKind::Eof) {
            let w = self.parse_expression();
            self.expect(TokenKind::Colon);
            let s = self.parse_statement();
            items.push((w, s));
        }
        self.expect(TokenKind::KwEndcase);
        let span = self.span_from(start);
        // §18.16: the branch is drawn at RUNTIME, weighted by the (possibly
        // non-constant) weight expressions.
        Statement::new(StatementKind::RandCase { items }, span)
    }

    /// `randsequence ( [name] ) production_list endsequence` (§18.17,
    /// Syntax 18-13: the production identifier is optional; when omitted
    /// the first production is the entry production).
    /// Lowered by recursively expanding the entry production.
    fn parse_randsequence(&mut self) -> Statement {
        let start = self.current_span().start;
        // §18.17.7 implicit value names are scoped to one production of
        // this randsequence; save any enclosing production's set (a
        // randsequence inside a code block) and restore it afterwards.
        let saved_rs_values = std::mem::take(&mut self.rs_values);
        self.expect(TokenKind::KwRandsequence);
        let main_name = if self.eat(TokenKind::LParen).is_some() {
            if self.at(TokenKind::RParen) {
                self.bump();
                // Omitted identifier: resolved to the first production
                // below (the `first_name` fallback).
                String::new()
            } else {
                let id = self.parse_identifier();
                self.expect(TokenKind::RParen);
                id.name
            }
        } else {
            "main".to_string()
        };

        let mut prods = ProdMap::default();
        let mut first_name: Option<String> = None;
        while !self.at(TokenKind::KwEndsequence) && !self.at(TokenKind::Eof) {
            // production: [data_type] name [( param_list )] [: production_item] ;
            let return_type = if self.eat(TokenKind::KwVoid).is_some() {
                None
            } else if self.is_data_type_keyword()
                || (self.at(TokenKind::Identifier) && self.peek_kind() == TokenKind::Identifier)
            {
                Some(self.parse_data_type())
            } else {
                None
            };
            if !self.at(TokenKind::Identifier) {
                // Skip unknown token to avoid infinite loop
                self.bump();
                continue;
            }
            let pname = self.parse_identifier().name;
            // Parameter list: `( [ref] data_type name, ... )`. Captured so
            // call-sites can bind args to fresh locals before executing the
            // body (IEEE 1800 §18.17.7).
            let mut params: Vec<(DataType, String)> = Vec::new();
            if self.eat(TokenKind::LParen).is_some() {
                while !self.at(TokenKind::RParen) && !self.at(TokenKind::Eof) {
                    // Optional direction qualifier
                    if matches!(
                        self.current_kind(),
                        TokenKind::KwInput
                            | TokenKind::KwOutput
                            | TokenKind::KwInout
                            | TokenKind::KwRef
                    ) {
                        self.bump();
                    }
                    let dt = if self.is_data_type_keyword() {
                        self.parse_data_type()
                    } else {
                        // Fallback: treat as int.
                        DataType::IntegerAtom {
                            kind: crate::ast::types::IntegerAtomType::Int,
                            signing: None,
                            span: self.current_span(),
                        }
                    };
                    if !self.at(TokenKind::Identifier) {
                        self.bump();
                        continue;
                    }
                    let pn = self.parse_identifier().name;
                    params.push((dt, pn));
                    if self.eat(TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::RParen);
            }
            // Value names referenced anywhere in this production — direct
            // items and items nested in if/case/repeat arms alike — stay
            // visible to its later code blocks (§18.17.7).
            self.rs_values.clear();
            let alt = if self.eat(TokenKind::Colon).is_some() {
                let a = self.parse_rs_alt();
                a
            } else {
                RsAlt {
                    alts: vec![(RsSeq { items: Vec::new() }, None)],
                }
            };
            self.eat(TokenKind::Semicolon);
            if first_name.is_none() {
                first_name = Some(pname.clone());
            }
            prods.insert(pname, RsProduction { return_type, params, alt });
        }
        self.expect(TokenKind::KwEndsequence);
        self.rs_values = saved_rs_values;
        let span = self.span_from(start);
        let main = if prods.contains_key(&main_name) {
            main_name
        } else if let Some(f) = first_name {
            f
        } else {
            return Statement::new(StatementKind::Null, span);
        };
        let mut depth = RsDepth::default();
        let body = expand_rs_ref(&prods, &main, &mut depth, span, None);
        // Wrap in `repeat (1) ...` so a `break` inside a production aborts the
        // sequence without leaking the break_flag out to enclosing code.
        let one = Expression::new(
            ExprKind::Number(Box::new(NumberLiteral::Integer {
                size: None,
                signed: true,
                base: NumberBase::Decimal,
                value: "1".into(),
                cached_val: crate::ast::cache::LiteralCache::new(None),
            })),
            span,
        );
        Statement::new(
            StatementKind::Repeat {
                count: one,
                body: Box::new(body),
            },
            span,
        )
    }

    /// rs_alt ::= rs_seq ('|' rs_seq)* with optional `:= weight` after each seq.
    fn parse_rs_alt(&mut self) -> RsAlt {
        let mut alts = Vec::new();
        loop {
            let mut seq = self.parse_rs_seq();
            let weight = if self.eat(TokenKind::ColonAssign).is_some() {
                // §18.17.1: `|` separates ALTERNATIVES here, so the weight must
                // not be parsed as a bitwise-OR expression — bind tighter than
                // `|` (bp 17/18) so `a := 0 | b := 1` yields two alternatives
                // rather than one weight of `0 | b`.
                Some(self.parse_expr_bp(19))
            } else {
                None
            };
            // §18.17.1: `rs_rule ::= rs_production_list [:= weight
            // [rs_code_block]]` — the code block after a weight belongs to
            // this alternative (`add := 5 {return "+";}`, §18.17.7). It was
            // left unconsumed, so the return never executed and the
            // following tokens desynced the production list.
            if weight.is_some() && self.at(TokenKind::LBrace) {
                seq.items.push(self.parse_rs_prod());
            }
            alts.push((seq, weight));
            if self.eat(TokenKind::BitOr).is_none() {
                break;
            }
        }
        RsAlt { alts }
    }

    /// True when the tokens ahead start the next production definition
    /// (`[data_type] name [(params)] :`, §18.17) rather than another
    /// production item of the rule being parsed. A compound item (`case`,
    /// `if`, `repeat`) is not terminated by `;`, so without this stop
    /// `S: case (d) 1: D; endcase D: {…};` reads the `D:` definition as a
    /// further item of `S` and `D` is never defined — the case arm then
    /// expands to nothing (§18.17.3).
    fn at_rs_production_def(&self) -> bool {
        let mut i = 0;
        if self.is_data_type_keyword() {
            // Return type: keyword, optional signing and packed dimensions.
            i = 1;
            loop {
                match self.peek_kind_n(i) {
                    TokenKind::KwSigned | TokenKind::KwUnsigned => i += 1,
                    TokenKind::LBracket => {
                        let mut depth = 0usize;
                        loop {
                            match self.peek_kind_n(i) {
                                TokenKind::LBracket => depth += 1,
                                TokenKind::RBracket => {
                                    depth -= 1;
                                    if depth == 0 {
                                        i += 1;
                                        break;
                                    }
                                }
                                TokenKind::Eof => return false,
                                _ => {}
                            }
                            i += 1;
                        }
                    }
                    _ => break,
                }
            }
        } else if self.at(TokenKind::Identifier)
            && self.peek_kind() == TokenKind::Identifier
        {
            // Typedef return type: `my_t name : …`.
            i = 1;
        }
        if self.peek_kind_n(i) != TokenKind::Identifier {
            return false;
        }
        i += 1;
        if self.peek_kind_n(i) == TokenKind::LParen {
            // Parameter list of the definition.
            let mut depth = 0usize;
            loop {
                match self.peek_kind_n(i) {
                    TokenKind::LParen => depth += 1,
                    TokenKind::RParen => {
                        depth -= 1;
                        if depth == 0 {
                            i += 1;
                            break;
                        }
                    }
                    TokenKind::Eof => return false,
                    _ => {}
                }
                i += 1;
            }
        }
        self.peek_kind_n(i) == TokenKind::Colon
    }

    fn parse_rs_seq(&mut self) -> RsSeq {
        let mut items = Vec::new();
        loop {
            match self.current_kind() {
                TokenKind::BitOr
                | TokenKind::Semicolon
                | TokenKind::KwEndsequence
                | TokenKind::ColonAssign
                | TokenKind::Eof
                | TokenKind::RParen
                | TokenKind::RBrace
                | TokenKind::KwEndcase
                | TokenKind::KwElse => break,
                _ => {}
            }
            if self.at_rs_production_def() {
                break;
            }
            let item = self.parse_rs_prod();
            if let RsProd::Ref(name, _) = &item {
                self.rs_values.push(name.clone());
            }
            items.push(item);
        }
        RsSeq { items }
    }

    /// One production item as an alternative. `rs_if_else` (§18.17.2) and
    /// `rs_repeat` (§18.17.4) each take a single `production_item`, so
    /// items after it belong to the enclosing rule: in
    /// `if (c) d(5) else d(20) {x = d[1];}` the code block runs after the
    /// whole if/else, and in `repeat (3) C B {…}` only `C` repeats.
    /// Parsing a full sequence for the arm swallowed those items into it.
    fn parse_rs_item_alt(&mut self) -> RsAlt {
        let item = self.parse_rs_prod();
        if let RsProd::Ref(name, _) = &item {
            self.rs_values.push(name.clone());
        }
        RsAlt {
            alts: vec![(RsSeq { items: vec![item] }, None)],
        }
    }

    fn parse_rs_prod(&mut self) -> RsProd {
        match self.current_kind() {
            TokenKind::LBrace => {
                let start = self.current_span().start;
                self.bump();
                let mut stmts = Vec::new();
                while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
                    stmts.push(self.parse_statement());
                }
                self.expect(TokenKind::RBrace);
                let span = self.span_from(start);
                RsProd::Block(Statement::new(
                    StatementKind::SeqBlock { name: None, stmts: stmts.into() },
                    span,
                ))
            }
            TokenKind::KwIf => {
                self.bump();
                self.expect(TokenKind::LParen);
                let cond = self.parse_expression();
                self.expect(TokenKind::RParen);
                let then_a = self.parse_rs_item_alt();
                let else_a = if self.eat(TokenKind::KwElse).is_some() {
                    Some(Box::new(self.parse_rs_item_alt()))
                } else {
                    None
                };
                RsProd::If(cond, Box::new(then_a), else_a)
            }
            TokenKind::KwCase => {
                self.bump();
                self.expect(TokenKind::LParen);
                let head = self.parse_expression();
                self.expect(TokenKind::RParen);
                let mut items: Vec<(Vec<Expression>, Box<RsAlt>)> = Vec::new();
                let mut default: Option<Box<RsAlt>> = None;
                while !self.at(TokenKind::KwEndcase) && !self.at(TokenKind::Eof) {
                    if self.eat(TokenKind::KwDefault).is_some() {
                        self.eat(TokenKind::Colon);
                        let a = self.parse_rs_alt();
                        self.eat(TokenKind::Semicolon);
                        default = Some(Box::new(a));
                    } else {
                        let mut pats = Vec::new();
                        loop {
                            pats.push(self.parse_expression());
                            if self.eat(TokenKind::Comma).is_none() {
                                break;
                            }
                        }
                        self.expect(TokenKind::Colon);
                        let a = self.parse_rs_alt();
                        self.eat(TokenKind::Semicolon);
                        items.push((pats, Box::new(a)));
                    }
                }
                self.expect(TokenKind::KwEndcase);
                RsProd::Case(head, items, default)
            }
            TokenKind::KwRepeat => {
                self.bump();
                self.expect(TokenKind::LParen);
                let n = self.parse_expression();
                self.expect(TokenKind::RParen);
                let body = self.parse_rs_item_alt();
                RsProd::Repeat(n, Box::new(body))
            }
            TokenKind::KwRand => {
                self.bump();
                self.eat(TokenKind::KwJoin);
                let bias = if self.eat(TokenKind::LParen).is_some() {
                    let e = self.parse_expression();
                    self.expect(TokenKind::RParen);
                    Some(e)
                } else {
                    None
                };
                let body = self.parse_rs_seq();
                RsProd::RandJoin(bias, body.items)
            }
            TokenKind::KwBreak => {
                self.bump();
                RsProd::Break
            }
            TokenKind::KwReturn => {
                self.bump();
                if !self.at(TokenKind::Semicolon) && !self.at(TokenKind::BitOr) {
                    let _ = self.parse_expression();
                }
                RsProd::Return
            }
            TokenKind::Identifier => {
                let id = self.parse_identifier();
                let mut args: Vec<Expression> = Vec::new();
                if self.eat(TokenKind::LParen).is_some() {
                    while !self.at(TokenKind::RParen) && !self.at(TokenKind::Eof) {
                        args.push(self.parse_expression());
                        if self.eat(TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    self.expect(TokenKind::RParen);
                }
                RsProd::Ref(id.name, args)
            }
            _ => {
                self.bump();
                RsProd::Break
            }
        }
    }
}

// ============================================================================
// randsequence lowering helpers
// ============================================================================

#[derive(Clone)]
struct RsAlt {
    alts: Vec<(RsSeq, Option<Expression>)>,
}

#[derive(Clone)]
struct RsSeq {
    items: Vec<RsProd>,
}

#[derive(Clone)]
enum RsProd {
    Block(Statement),
    Ref(String, Vec<Expression>),
    If(Expression, Box<RsAlt>, Option<Box<RsAlt>>),
    Case(
        Expression,
        Vec<(Vec<Expression>, Box<RsAlt>)>,
        Option<Box<RsAlt>>,
    ),
    Repeat(Expression, Box<RsAlt>),
    /// §18.17.5: `rand join [(bias)] item item ...`.
    RandJoin(Option<Expression>, Vec<RsProd>),
    Break,
    Return,
}

/// Recursively rewrite `return;` inside a randsequence action block into
/// `break` so it exits just the production rather than the enclosing
/// subroutine. Stops at nested loops (where `break` would already be
/// captured), so only bare returns in the straight-line body are touched.
fn rs_rewrite_return(s: &mut Statement, result: Option<&Expression>) {
    match &mut s.kind {
        StatementKind::Return(value) => {
            let exit = Statement::new(StatementKind::RsReturn, s.span);
            let Some(value) = value.take() else {
                *s = exit;
                return;
            };
            let store = match result {
                Some(lvalue) => StatementKind::BlockingAssign {
                    lvalue: lvalue.clone(), rvalue: value,
                },
                None => StatementKind::Expr(value),
            };
            s.kind = StatementKind::SeqBlock {
                name: None,
                stmts: vec![Statement::new(store, s.span), exit].into(),
            };
        }
        StatementKind::SeqBlock { stmts, .. } => {
            for child in stmts {
                rs_rewrite_return(child, result);
            }
        }
        StatementKind::If { then_stmt, else_stmt, .. } => {
            rs_rewrite_return(then_stmt, result);
            if let Some(other) = else_stmt {
                rs_rewrite_return(other, result);
            }
        }
        StatementKind::Case { items, .. } => {
            for item in items {
                rs_rewrite_return(&mut item.stmt, result);
            }
        }
        StatementKind::TimingControl { stmt, .. } | StatementKind::Wait { stmt, .. } => {
            rs_rewrite_return(stmt, result);
        }
        _ => {}
    }
}

/// Productions are expanded into statements when the randsequence is parsed,
/// so a recursive production is expanded only so far; generation that goes
/// deeper reports an error and stops (§18.17.6 `break`). The level counts
/// nested productions; the count of recursive expansions (of a production
/// already being expanded) bounds a recursive grammar that branches.
const RS_MAX_LEVEL: u32 = 256;
const RS_MAX_EXPANSIONS: u32 = 4096;

#[derive(Default)]
struct RsDepth {
    level: u32,
    recursive: u32,
    open: Vec<String>,
}

fn rs_system_call(name: &str, args: Vec<Expression>, span: crate::ast::Span) -> Expression {
    Expression::new(
        ExprKind::SystemCall(Box::new(SystemCallData { name: name.to_string(), args })),
        span,
    )
}

fn rs_binary(op: BinaryOp, left: Expression, right: Expression, span: crate::ast::Span) -> Expression {
    Expression::new(
        ExprKind::Binary { op, left: Box::new(left), right: Box::new(right) },
        span,
    )
}

fn rs_assign(lvalue: Expression, rvalue: Expression, span: crate::ast::Span) -> Statement {
    Statement::new(StatementKind::BlockingAssign { lvalue, rvalue }, span)
}

fn rs_block(stmts: Vec<Statement>, span: crate::ast::Span) -> Statement {
    Statement::new(StatementKind::SeqBlock { name: None, stmts: stmts.into() }, span)
}

/// Where the expansion stops: an error at run time, then the generation ends.
fn rs_too_deep(name: &str, span: crate::ast::Span) -> Statement {
    let text = format!(
        "randsequence: production '{name}' recurses deeper than {RS_MAX_LEVEL} levels \
         (or {RS_MAX_EXPANSIONS} expansions); generation stops"
    );
    let message = Expression::new(ExprKind::StringLiteral(text), span);
    rs_block(
        vec![
            Statement::new(StatementKind::Expr(rs_system_call("$error", vec![message], span)), span),
            Statement::new(StatementKind::Break, span),
        ],
        span,
    )
}

fn rs_has_return(s: &Statement) -> bool {
    match &s.kind {
        StatementKind::Return(_) => true,
        StatementKind::SeqBlock { stmts, .. } => stmts.iter().any(rs_has_return),
        StatementKind::If { then_stmt, else_stmt, .. } => {
            rs_has_return(then_stmt) || else_stmt.as_deref().is_some_and(rs_has_return)
        }
        StatementKind::Case { items, .. } => items.iter().any(|i| rs_has_return(&i.stmt)),
        StatementKind::TimingControl { stmt, .. } | StatementKind::Wait { stmt, .. } => {
            rs_has_return(stmt)
        }
        _ => false,
    }
}

/// The steps a `rand join` item contributes: the items of a production with
/// one rule (depth 1, §18.17.5), or the item itself.
fn rs_join_steps<'p>(prods: &'p ProdMap, item: &'p RsProd) -> Vec<&'p RsProd> {
    if let RsProd::Ref(name, _) = item
        && let Some(prod) = prods.get(name)
        && prod.params.is_empty()
        && prod.return_type.is_none()
        && prod.alt.alts.len() == 1
        && !prod.alt.alts[0].0.items.is_empty()
        && prod.alt.alts[0].0.items.iter().all(|p| match p {
            RsProd::Block(s) => !rs_has_return(s),
            RsProd::Ref(..) => true,
            _ => false,
        })
    {
        return prod.alt.alts[0].0.items.iter().collect();
    }
    vec![item]
}

/// §18.17.5: interleave the items' sequences at random, each kept in order.
/// At every step a sequence with `n` steps left is chosen with weight
/// `n ** (2 * bias - 1)`: the default bias 0.5 weighs them alike, 0.0 favours
/// the shortest, 1.0 the longest. The steps are unrolled so that a `break`
/// still ends the whole generation.
fn expand_rand_join(
    prods: &ProdMap,
    bias: Option<&Expression>,
    items: &[RsProd],
    depth: &mut RsDepth,
    span: crate::ast::Span,
    result: Option<&Expression>,
) -> Statement {
    let seqs: Vec<Vec<Statement>> = items
        .iter()
        .map(|item| {
            rs_join_steps(prods, item)
                .into_iter()
                .map(|p| expand_prod(prods, p, depth, span, result, None))
                .collect()
        })
        .collect();
    let total: usize = seqs.iter().map(Vec::len).sum();
    let tag = format!("$__rs_join_{}_{}", span.start, depth.level);
    let pos = |k: usize| rs_name(&format!("{tag}_{k}"), span);
    let int_type = || DataType::IntegerAtom {
        kind: crate::ast::types::IntegerAtomType::Int,
        signing: None,
        span,
    };
    let mut stmts = Vec::new();
    for k in 0..seqs.len() {
        stmts.push(rs_local(int_type(), format!("{tag}_{k}"), Vec::new(), span));
        stmts.push(rs_assign(pos(k), rs_integer(0, span), span));
    }
    if let Some(bias) = bias {
        stmts.push(rs_local(
            DataType::Real { kind: crate::ast::types::RealType::Real, span },
            format!("{tag}_bias"),
            Vec::new(),
            span,
        ));
        stmts.push(rs_assign(rs_name(&format!("{tag}_bias"), span), bias.clone(), span));
    }
    for _ in 0..total {
        let arms = seqs
            .iter()
            .enumerate()
            .map(|(k, seq)| {
                let left = rs_binary(BinaryOp::Sub, rs_integer(seq.len(), span), pos(k), span);
                let weight = match bias {
                    None => rs_integer(1, span),
                    Some(_) => {
                        let exponent = rs_binary(
                            BinaryOp::Sub,
                            rs_binary(
                                BinaryOp::Mul,
                                rs_real(2.0, span),
                                rs_name(&format!("{tag}_bias"), span),
                                span,
                            ),
                            rs_real(1.0, span),
                            span,
                        );
                        let scaled = rs_binary(
                            BinaryOp::Mul,
                            rs_real(1000.0, span),
                            rs_binary(
                                BinaryOp::Power,
                                rs_system_call("$itor", vec![left.clone()], span),
                                exponent,
                                span,
                            ),
                            span,
                        );
                        rs_binary(
                            BinaryOp::Add,
                            rs_integer(1, span),
                            rs_system_call("$rtoi", vec![scaled], span),
                            span,
                        )
                    }
                };
                let guarded = Expression::new(
                    ExprKind::Conditional {
                        condition: Box::new(rs_binary(BinaryOp::Gt, left, rs_integer(0, span), span)),
                        then_expr: Box::new(weight),
                        else_expr: Box::new(rs_integer(0, span)),
                    },
                    span,
                );
                let steps = seq
                    .iter()
                    .enumerate()
                    .map(|(i, step)| CaseItem {
                        patterns: vec![rs_integer(i, span)],
                        is_default: false,
                        stmt: step.clone(),
                        span,
                        pattern: None,
                        guard: None,
                    })
                    .collect();
                let body = rs_block(
                    vec![
                        rs_assign(
                            pos(k),
                            rs_binary(BinaryOp::Add, pos(k), rs_integer(1, span), span),
                            span,
                        ),
                        Statement::new(
                            StatementKind::Case {
                                unique_priority: None,
                                kind: CaseKind::Case,
                                expr: rs_binary(BinaryOp::Sub, pos(k), rs_integer(1, span), span),
                                items: steps,
                            },
                            span,
                        ),
                    ],
                    span,
                );
                (guarded, body)
            })
            .collect();
        stmts.push(Statement::new(StatementKind::RandCase { items: arms }, span));
    }
    rs_block(stmts, span)
}

fn rs_real(value: f64, span: crate::ast::Span) -> Expression {
    Expression::new(ExprKind::Number(Box::new(NumberLiteral::Real(value))), span)
}

struct RsProduction {
    return_type: Option<DataType>,
    params: Vec<(DataType, String)>,
    alt: RsAlt,
}

type ProdMap = HashMap<String, RsProduction>;

fn rs_local(data_type: DataType, name: String, dimensions: Vec<crate::ast::types::UnpackedDimension>, span: crate::ast::Span) -> Statement {
    Statement::new(StatementKind::VarDecl {
        data_type,
        lifetime: Some(Lifetime::Automatic),
        declarators: vec![VarDeclarator {
            decl: crate::ast::binding::Bound::UNSET,
            name: crate::ast::Identifier { name, span },
            dimensions,
            init: None,
            span,
        }],
    }, span)
}

fn rs_integer(value: usize, span: crate::ast::Span) -> Expression {
    Expression::new(ExprKind::Number(Box::new(NumberLiteral::Integer {
        size: None,
        signed: true,
        base: NumberBase::Decimal,
        value: value.to_string(),
        cached_val: crate::ast::cache::LiteralCache::new(None),
    })), span)
}

fn rs_name(name: &str, span: crate::ast::Span) -> Expression {
    Expression::new(ExprKind::Ident(Box::new(crate::ast::expr::HierarchicalIdentifier {
        root: None,
        module_scoped: false,
        path: vec![crate::ast::expr::HierPathSegment {
            name: crate::ast::Identifier { name: name.to_string(), span },
            selects: Vec::new(),
            scoped: false,
        }],
        span,
        cached_signal_id: crate::ast::cache::SignalCache::new(None),
        cached_resolved_name: crate::ast::cache::NameCache::new(),
        bound: crate::ast::binding::Bound::UNSET,
    })), span)
}

/// §18.17.7 implicit value variables of one production alternative:
/// "Within each production, a variable of the same name is implicitly
/// declared for each production that returns a value. … If the same
/// production appears multiple times, then a one-dimensional array that
/// starts at 1 is implicitly declared." Occurrences nested in `if`/`case`/
/// `repeat` arms count too — `if (c) d(5) else d(20) {x = d[1]; y = d[2];}`
/// declares `d[1:2]` in the enclosing production — so counting and index
/// assignment walk the whole alternative in syntactic order and the
/// declaration is emitted at its head.
struct RsImplicit {
    /// (production name, occurrence count) in first-occurrence order.
    counts: Vec<(String, usize)>,
    /// Next occurrence index to assign, per production name.
    next: HashMap<String, usize>,
}

impl RsImplicit {
    fn count_seq(prods: &ProdMap, seq: &RsSeq, counts: &mut Vec<(String, usize)>) {
        for item in &seq.items {
            Self::count_prod(prods, item, counts);
        }
    }

    fn count_alt(prods: &ProdMap, alt: &RsAlt, counts: &mut Vec<(String, usize)>) {
        for (seq, _) in &alt.alts {
            Self::count_seq(prods, seq, counts);
        }
    }

    fn count_prod(prods: &ProdMap, item: &RsProd, counts: &mut Vec<(String, usize)>) {
        match item {
            RsProd::Ref(name, _) => {
                if prods.get(name).is_some_and(|p| p.return_type.is_some()) {
                    match counts.iter_mut().find(|(n, _)| n == name) {
                        Some((_, c)) => *c += 1,
                        None => counts.push((name.clone(), 1)),
                    }
                }
            }
            RsProd::If(_, then_a, else_a) => {
                Self::count_alt(prods, then_a, counts);
                if let Some(else_a) = else_a {
                    Self::count_alt(prods, else_a, counts);
                }
            }
            RsProd::Case(_, items, default) => {
                for (_, alt) in items {
                    Self::count_alt(prods, alt, counts);
                }
                if let Some(default) = default {
                    Self::count_alt(prods, default, counts);
                }
            }
            RsProd::Repeat(_, body) => Self::count_alt(prods, body, counts),
            // `rand join` items keep their previous behaviour (no implicit
            // value assignment), so they are not counted here either.
            RsProd::Block(_) | RsProd::RandJoin(..) | RsProd::Break | RsProd::Return => {}
        }
    }

    /// The implicit variable (or array element) the next occurrence of
    /// `name` assigns its return value to; `None` for a production that
    /// returns no value or was not counted in this alternative.
    fn output(&mut self, name: &str, span: crate::ast::Span) -> Option<Expression> {
        let count = self.counts.iter().find(|(n, _)| n == name).map(|(_, c)| *c)?;
        let index = self.next.entry(name.to_string()).or_insert(0);
        *index += 1;
        if *index > count {
            return None;
        }
        let target = rs_name(name, span);
        Some(if count == 1 {
            target
        } else {
            Expression::new(
                ExprKind::Index {
                    expr: Box::new(target),
                    index: Box::new(rs_integer(*index, span)),
                },
                span,
            )
        })
    }
}

fn expand_alt(
    prods: &ProdMap,
    alt: &RsAlt,
    depth: &mut RsDepth,
    span: crate::ast::Span,
    result: Option<&Expression>,
    mut implicit: Option<&mut RsImplicit>,
) -> Statement {
    // §18.17.1: one alternative is chosen at RUNTIME, weighted by its `:= w`
    // (default 1). A single alternative needs no draw. (This used to pick the
    // first non-zero-weight alternative at parse time — never random.)
    if alt.alts.len() == 1 {
        return expand_seq(prods, &alt.alts[0].0, depth, span, result, implicit);
    }
    let one = |sp| {
        Expression::new(
            ExprKind::Number(Box::new(NumberLiteral::Integer {
                size: None,
                signed: true,
                base: NumberBase::Decimal,
                value: "1".into(),
                cached_val: crate::ast::cache::LiteralCache::new(None),
            })),
            sp,
        )
    };
    let mut items: Vec<(Expression, Statement)> = Vec::new();
    for (seq, w) in &alt.alts {
        let body = expand_seq(
            prods,
            seq,
            depth,
            span,
            result,
            implicit.as_mut().map(|s| &mut **s),
        );
        items.push((w.clone().unwrap_or_else(|| one(span)), body));
    }
    if items.is_empty() {
        return Statement::new(StatementKind::Null, span);
    }
    Statement::new(StatementKind::RandCase { items }, span)
}

fn expand_seq(
    prods: &ProdMap,
    seq: &RsSeq,
    depth: &mut RsDepth,
    span: crate::ast::Span,
    result: Option<&Expression>,
    implicit: Option<&mut RsImplicit>,
) -> Statement {
    // The head of a production alternative (`implicit` is `None`) declares
    // its implicit value variables; a nested arm sequence shares the
    // enclosing alternative's state so its occurrences assign into them.
    let mut owned;
    let mut stmts = Vec::new();
    let state = match implicit {
        Some(state) => state,
        None => {
            let mut counts = Vec::new();
            RsImplicit::count_seq(prods, seq, &mut counts);
            for (name, count) in &counts {
                let ranges = if *count == 1 {
                    Vec::new()
                } else {
                    vec![crate::ast::types::UnpackedDimension::Range {
                        left: Box::new(rs_integer(1, span)),
                        right: Box::new(rs_integer(*count, span)),
                        span,
                    }]
                };
                stmts.push(rs_local(
                    prods[name].return_type.clone().unwrap(),
                    name.clone(),
                    ranges,
                    span,
                ));
            }
            owned = RsImplicit {
                counts,
                next: HashMap::new(),
            };
            &mut owned
        }
    };
    for item in &seq.items {
        stmts.push(expand_prod(prods, item, depth, span, result, Some(&mut *state)));
    }
    Statement::new(StatementKind::SeqBlock { name: None, stmts: stmts.into() }, span)
}

fn expand_prod(prods: &ProdMap, p: &RsProd, depth: &mut RsDepth, span: crate::ast::Span, result: Option<&Expression>, mut implicit: Option<&mut RsImplicit>) -> Statement {
    match p {
        RsProd::Block(s) => {
            let mut s = s.clone();
            rs_rewrite_return(&mut s, result);
            s
        },
        RsProd::Ref(name, args) => {
            let Some(prod) = prods.get(name) else {
                return Statement::new(StatementKind::Null, span);
            };
            let output = implicit
                .as_mut()
                .and_then(|state| state.output(name, span));
            let slot_name = format!("$__rs_result_{}_{}", span.start, depth.level);
            let slot = output.as_ref().map(|_| rs_name(&slot_name, span));
            let body = expand_rs_ref(prods, name, depth, span, slot.as_ref());
            if prod.params.is_empty() && output.is_none() {
                return body;
            }
            // Bind call args to fresh local variables inside a begin/end
            // wrapper so the production body sees them.
            let mut stmts: Vec<Statement> = Vec::new();
            for ((dt, pname), arg) in prod.params.iter().zip(args.iter()) {
                let declarator = VarDeclarator {
                    decl: crate::ast::binding::Bound::UNSET,
                    name: crate::ast::Identifier {
                        name: pname.clone(),
                        span,
                    },
                    dimensions: Vec::new(),
                    init: Some(Box::new(arg.clone())),
                    span,
                };
                stmts.push(Statement::new(
                    StatementKind::VarDecl {
                        data_type: dt.clone(),
                        lifetime: Some(Lifetime::Automatic),
                        declarators: vec![declarator],
                    },
                    span,
                ));
            }
            stmts.push(body);
            let call = Statement::new(StatementKind::SeqBlock { name: None, stmts: stmts.into() }, span);
            if let (Some(lvalue), Some(rvalue), Some(data_type)) = (output, slot, &prod.return_type) {
                Statement::new(StatementKind::SeqBlock {
                    name: None,
                    stmts: vec![
                        rs_local(data_type.clone(), slot_name, Vec::new(), span),
                        call,
                        Statement::new(StatementKind::BlockingAssign { lvalue, rvalue }, span),
                    ].into(),
                }, span)
            } else {
                call
            }
        }
        RsProd::If(cond, then_a, else_a) => {
            let then_s = expand_alt(prods, then_a, depth, span, result, implicit.as_mut().map(|s| &mut **s));
            let else_s = else_a
                .as_ref()
                .map(|a| Box::new(expand_alt(prods, a, depth, span, result, implicit.as_mut().map(|s| &mut **s))));
            Statement::new(
                StatementKind::If {
                    unique_priority: None,
                    condition: cond.clone(),
                    then_stmt: Box::new(then_s),
                    else_stmt: else_s,
                },
                span,
            )
        }
        RsProd::Case(head, items, default) => {
            let mut case_items: Vec<CaseItem> = Vec::new();
            for (pats, alt) in items {
                case_items.push(CaseItem {
                    patterns: pats.clone(),
                    is_default: false,
                    stmt: expand_alt(
                        prods,
                        alt,
                        depth,
                        span,
                        result,
                        implicit.as_mut().map(|s| &mut **s),
                    ),
                    span,
                    pattern: None,
                    guard: None,
                });
            }
            if let Some(d) = default {
                case_items.push(CaseItem {
                    patterns: Vec::new(),
                    is_default: true,
                    stmt: expand_alt(
                        prods,
                        d,
                        depth,
                        span,
                        result,
                        implicit.as_mut().map(|s| &mut **s),
                    ),
                    span,
                    pattern: None,
                    guard: None,
                });
            }
            Statement::new(
                StatementKind::Case {
                    unique_priority: None,
                    kind: CaseKind::Case,
                    expr: head.clone(),
                    items: case_items,
                },
                span,
            )
        }
        RsProd::Repeat(n, body) => {
            let b = expand_alt(prods, body, depth, span, result, implicit.as_mut().map(|s| &mut **s));
            Statement::new(
                StatementKind::Repeat {
                    count: n.clone(),
                    body: Box::new(b),
                },
                span,
            )
        }
        RsProd::RandJoin(bias, items) => expand_rand_join(prods, bias.as_ref(), items, depth, span, result),
        RsProd::Break => Statement::new(StatementKind::Break, span),
        RsProd::Return => Statement::new(StatementKind::RsReturn, span),
    }
}

fn expand_rs_ref(
    prods: &ProdMap,
    name: &str,
    depth: &mut RsDepth,
    span: crate::ast::Span,
    result: Option<&Expression>,
) -> Statement {
    let recursive = depth.open.iter().any(|open| open == name);
    if depth.level >= RS_MAX_LEVEL || (recursive && depth.recursive >= RS_MAX_EXPANSIONS) {
        return rs_too_deep(name, span);
    }
    if let Some(prod) = prods.get(name) {
        depth.level += 1;
        depth.recursive += u32::from(recursive);
        depth.open.push(name.to_string());
        let body = expand_alt(prods, &prod.alt, depth, span, result, None);
        depth.open.pop();
        depth.level -= 1;
        Statement::new(StatementKind::RsAction { body: Box::new(body) }, span)
    } else {
        Statement::new(StatementKind::Null, span)
    }
}

/// Compiler directives that *close* a region rather than introduce a
/// statement. They reach the parser unexpanded (the preprocessor knows them
/// but never consumes them), so a statement-list loop that dispatches one to
/// parse_statement desyncs on whatever terminator follows it.
const CLOSING_DIRECTIVES: &[&str] = &[
    "endprotect",
    "endprotected",
    "endcelldefine",
    "end_keywords",
];
