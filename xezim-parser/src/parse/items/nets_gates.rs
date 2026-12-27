use super::*;
use crate::ast::Span;
use crate::diagnostics::Diagnostic;

impl<'a> Parser<'a> {
    /// Annex A.2.2.2: a drive strength has one value for each polarity.
    /// A charge strength is a single size keyword.
    fn parse_strength_group(&mut self) -> Option<(String, Span)> {
        let (first, second, comma, span) = self.read_strength_group()?;
        let charge = matches!(first.as_str(), "small" | "medium" | "large");
        let valid = if charge {
            second.is_none() && !comma
        } else {
            comma
                && second.as_ref().is_some_and(|other| {
                    Self::strength_polarity(&first)
                        .zip(Self::strength_polarity(other))
                        .is_some_and(|(a, b)| a != b)
                        && !(first.starts_with("highz") && other.starts_with("highz"))
                })
        };
        if !valid && crate::strict_checks() {
            self.diagnostics.push(Diagnostic::error(
                "invalid drive or charge strength (IEEE 1800 Annex A.2.2.2)",
                span,
            ));
        }
        let text = match second {
            Some(second) => format!("{first},{second}"),
            None => first,
        };
        Some((text, span))
    }

    fn strength_polarity(text: &str) -> Option<u8> {
        let (level, polarity) = text.split_at(text.len().checked_sub(1)?);
        match (level, polarity) {
            ("supply" | "strong" | "pull" | "weak" | "highz", "0") => Some(0),
            ("supply" | "strong" | "pull" | "weak" | "highz", "1") => Some(1),
            _ => None,
        }
    }

    fn read_strength_group(&mut self) -> Option<(String, Option<String>, bool, Span)> {
        if !self.at(TokenKind::LParen) || !self.peek_kind().is_strength_keyword() {
            return None;
        }
        let start = self.current_span().start;
        self.bump();
        let first = self.bump();
        let first = self.token_text(first).into_owned();
        let comma = self.eat(TokenKind::Comma).is_some();
        let second = if self.current_kind().is_strength_keyword() {
            let token = self.bump();
            Some(self.token_text(token).into_owned())
        } else {
            None
        };
        self.expect(TokenKind::RParen);
        Some((first, second, comma, self.span_from(start)))
    }

    pub(super) fn parse_drive_strength(&mut self) -> Option<String> {
        let (strength, span) = self.parse_strength_group()?;
        if matches!(strength.as_str(), "small" | "medium" | "large") && crate::strict_checks() {
            self.diagnostics.push(Diagnostic::error(
                "expected a drive strength pair (IEEE 1800 Annex A.2.2.2)",
                span,
            ));
        }
        Some(strength)
    }

    fn parse_pull_strength(&mut self, pullup: bool) -> Option<String> {
        let (first, second, comma, span) = self.read_strength_group()?;
        let first_polarity = Self::strength_polarity(&first);
        let valid = !first.starts_with("highz")
            && match &second {
                Some(other) => {
                    comma
                        && !other.starts_with("highz")
                        && first_polarity
                            .zip(Self::strength_polarity(other))
                            .is_some_and(|(a, b)| a != b)
                }
                None => !comma && first_polarity == Some(u8::from(pullup)),
            };
        if !valid && crate::strict_checks() {
            self.diagnostics.push(Diagnostic::error(
                "invalid pull primitive strength (IEEE 1800 §28.8)",
                span,
            ));
        }
        Some(match second {
            Some(other) => format!("{first},{other}"),
            None => first,
        })
    }

    pub(in crate::parse) fn parse_net_declaration(&mut self) -> NetDeclaration {
        let start = self.current_span().start;
        let net_type = self.parse_optional_net_type().unwrap_or(NetType::Wire);
        // §6.7.1: a net type keyword shall not be followed directly by `reg`.
        if self.at(TokenKind::KwReg) {
            self.error("a net type keyword shall not be followed directly by 'reg' (IEEE 1800-2023 §6.7.1)");
        }
        // §10.3.1: declaration assignments retain the same strength pair as
        // explicit continuous assignments, for resolution and `%v` reporting.
        let spec = self.parse_strength_group();
        if let Some((strength, span)) = &spec
            && matches!(strength.as_str(), "small" | "medium" | "large")
            && !matches!(net_type, NetType::TriReg | NetType::Interconnect)
            && crate::strict_checks()
        {
            self.diagnostics.push(Diagnostic::error(
                "charge strength requires a trireg declaration (IEEE 1800 §6.7)",
                *span,
            ));
        }
        // §6.9.2: optional `vectored` / `scalared` charge/drive qualifier
        // between the net type and the (optional) range — `tri1 vectored [15:0] a;`.
        let has_vec_scal = self.at(TokenKind::KwVectored) || self.at(TokenKind::KwScalared);
        if has_vec_scal {
            self.bump();
        }
        // §10.3.3: optional net delay `wire #10 w;` / `wire #(d1,d2) w;`.
        // The LRM places it after the data type (below); this position is
        // accepted too.
        let mut delay = self.parse_net_delay();
        let data_type = if self.is_data_type_keyword() {
            self.parse_data_type()
        }
        // User-defined typedef net type — `wire dword foo;`,
        // `wire word_t a, b;`, `wire pkg::t x;`, `wire t#(8) x;`. A bare
        // identifier followed by another identifier / `::` / `#` is a type
        // name, not the net name (mirrors the port path). `[` is excluded
        // to preserve `wire foo [3:0];` (unpacked net array named foo).
        else if self.at(TokenKind::Identifier)
            && matches!(
                self.peek_kind(),
                TokenKind::Identifier | TokenKind::DoubleColon | TokenKind::Hash
            )
        {
            self.parse_data_type()
        }
        // `wire word_t [1:0][7:0] x;` — identifier followed by packed dims
        // and THEN another identifier is a typedef'd net with packed
        // dimensions (§6.7.1). Distinguish from `wire foo [3:0];` (a net
        // NAMED foo with an unpacked dim) by looking past the balanced
        // bracket groups: an identifier there means the first token was a
        // type. This form used to be a hard parse error ("expected
        // Semicolon"), because the type name was taken as the declarator.
        else if self.at(TokenKind::Identifier) && self.peek_kind() == TokenKind::LBracket && {
            let mut p = self.pos + 1;
            while p < self.tokens.len() && self.tokens[p].kind == TokenKind::LBracket {
                let mut depth = 0usize;
                while p < self.tokens.len() {
                    match self.tokens[p].kind {
                        TokenKind::LBracket => depth += 1,
                        TokenKind::RBracket => {
                            depth -= 1;
                            if depth == 0 {
                                p += 1;
                                break;
                            }
                        }
                        _ => {}
                    }
                    p += 1;
                }
            }
            p < self.tokens.len() && self.tokens[p].kind == TokenKind::Identifier
        } {
            self.parse_data_type()
        } else if self.at(TokenKind::LBracket) {
            let dimensions = self.parse_packed_dimensions();
            DataType::Implicit {
                signing: None,
                dimensions,
                span: self.span_from(start),
            }
        } else {
            DataType::Implicit {
                signing: None,
                dimensions: Vec::new(),
                span: self.span_from(start),
            }
        };
        let wreal_span = self.span_from(start);
        let data_type = self.wreal_data_type(net_type, data_type, wreal_span);
        // §6.7: `net_type data_type_or_implicit [delay3] list_of_net_decl_assignments`
        // — `wire [5:0] #1 w = a + b;`.
        if delay.0.is_none() {
            delay = self.parse_net_delay();
        }
        let declarators = self.parse_net_declarator_list();
        if let Some((strength, span)) = &spec
            && !matches!(net_type, NetType::Interconnect)
            && strength.contains(',')
            && declarators.iter().any(|decl| decl.init.is_none())
            && crate::strict_checks()
        {
            self.diagnostics.push(Diagnostic::error(
                "drive strength requires a net declaration assignment (IEEE 1800 §10.3.1)",
                *span,
            ));
        }
        self.expect(TokenKind::Semicolon);
        if matches!(net_type, NetType::Interconnect) {
            if !matches!(data_type, DataType::Implicit { .. }) {
                self.error("'interconnect' net shall not specify an explicit data type (IEEE 1800-2023 §6.7.1)");
            }
            if spec.is_some() {
                self.error("'interconnect' net shall not specify drive or charge strength (IEEE 1800-2023 §6.7.1)");
            }
            if has_vec_scal {
                self.error("'interconnect' net shall not specify 'vectored' or 'scalared' (IEEE 1800-2023 §6.7)");
            }
            if delay.1.is_some() || delay.2.is_some() {
                self.error("'interconnect' net shall specify at most one delay value (IEEE 1800-2023 §6.7.1)");
            }
            if declarators.iter().any(|d| d.init.is_some()) {
                self.error("'interconnect' net shall not have a net declaration assignment (IEEE 1800-2023 §6.7.1)");
            }
        } else if has_vec_scal {
            let missing_packed_dim = match &data_type {
                DataType::Implicit { dimensions, .. }
                | DataType::IntegerVector { dimensions, .. } => dimensions.is_empty(),
                DataType::IntegerAtom { .. } => true,
                _ => false,
            };
            if missing_packed_dim {
                self.error("'vectored'/'scalared' net declaration requires at least one packed dimension (IEEE 1800-2023 §6.7 fn. 16)");
            }
        }
        let (delay, delay_fall, delay_off) = delay;
        NetDeclaration {
            net_type,
            data_type,
            extras: NetDeclaration::make_extras(
                spec.map(|(strength, _)| strength),
                delay.map(Box::new),
                delay_fall.map(Box::new),
                delay_off.map(Box::new),
            ),
            declarators,
            span: self.span_from(start),
        }
    }

    /// Optional `#d` / `#(rise[, fall[, turn-off]])` net delay (§6.7.1,
    /// §28.16), as (rise, fall, turn-off). A min:typ:max value keeps typ.
    fn parse_net_delay(&mut self) -> (Option<Expression>, Option<Expression>, Option<Expression>) {
        if self.eat(TokenKind::Hash).is_none() {
            return (None, None, None);
        }
        if self.eat(TokenKind::LParen).is_none() {
            return (Some(self.parse_delay_value()), None, None);
        }
        let mut vals: Vec<Expression> = Vec::new();
        loop {
            let first = self.parse_expression();
            vals.push(self.parse_mintypmax_rest(first));
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
            // §6.7.1/§28.16: a net delay has at most three values
            // (rise, fall, turn-off). Anything past the third is a syntax
            // error; `#(1,2,3,4)` must not be silently accepted.
            if vals.len() == 3 {
                self.error("a net delay takes at most three values (rise, fall, turn-off)");
                // Recover: consume the remainder up to the closing paren so
                // subsequent tokens still parse.
                let mut depth = 1i32;
                while depth > 0 && !self.at(TokenKind::Eof) {
                    match self.current_kind() {
                        TokenKind::LParen => depth += 1,
                        TokenKind::RParen => depth -= 1,
                        _ => {}
                    }
                    self.bump();
                }
                break;
            }
        }
        let mut depth = 1i32;
        while depth > 0 && !self.at(TokenKind::Eof) {
            match self.current_kind() {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => depth -= 1,
                _ => {}
            }
            self.bump();
        }
        let mut it = vals.into_iter();
        (it.next(), it.next(), it.next())
    }

    fn parse_net_declarator_list(&mut self) -> Vec<NetDeclarator> {
        let mut decls = Vec::new();
        loop {
            let start = self.current_span().start;
            let name = self.parse_identifier();
            let dimensions = self.parse_unpacked_dimensions();
            let init = if self.eat(TokenKind::Assign).is_some() {
                Some(self.parse_ctor_initializer(!dimensions.is_empty()))
            } else {
                None
            };
            decls.push(NetDeclarator {
                decl: crate::ast::binding::Bound::UNSET,
                name,
                dimensions,
                init: init.map(Box::new),
                span: self.span_from(start),
            });
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        compact_syntax_list(decls)
    }

    pub(super) fn parse_gate_instantiation(&mut self) -> GateInstantiation {
        let start = self.current_span().start;
        let gate_type = match self.current_kind() {
            TokenKind::KwAnd => GateType::And,
            TokenKind::KwNand => GateType::Nand,
            TokenKind::KwOr => GateType::Or,
            TokenKind::KwNor => GateType::Nor,
            TokenKind::KwXor => GateType::Xor,
            TokenKind::KwXnor => GateType::Xnor,
            TokenKind::KwBuf => GateType::Buf,
            TokenKind::KwNot => GateType::Not,
            TokenKind::KwBufif0 => GateType::Bufif0,
            TokenKind::KwBufif1 => GateType::Bufif1,
            TokenKind::KwNotif0 => GateType::Notif0,
            TokenKind::KwNotif1 => GateType::Notif1,
            TokenKind::KwNmos => GateType::Nmos,
            TokenKind::KwPmos => GateType::Pmos,
            TokenKind::KwCmos => GateType::Cmos,
            TokenKind::KwRnmos => GateType::Rnmos,
            TokenKind::KwRpmos => GateType::Rpmos,
            TokenKind::KwRcmos => GateType::Rcmos,
            TokenKind::KwTran => GateType::Tran,
            TokenKind::KwRtran => GateType::Rtran,
            TokenKind::KwTranif0 => GateType::Tranif0,
            TokenKind::KwTranif1 => GateType::Tranif1,
            TokenKind::KwRtranif0 => GateType::Rtranif0,
            TokenKind::KwRtranif1 => GateType::Rtranif1,
            TokenKind::KwPullup => GateType::Pullup,
            TokenKind::KwPulldown => GateType::Pulldown,
            _ => GateType::And,
        };
        self.bump();
        let strength = match gate_type {
            GateType::Pullup | GateType::Pulldown => {
                self.parse_pull_strength(gate_type == GateType::Pullup)
            }
            _ => self.parse_drive_strength(),
        };
        // Optional `#(delay)` or `#delay` spec between the gate keyword and
        // the first instance: `buf #(D) name (...)`. §28.11: the list is
        // `(rise, fall, turn-off)` for a delay3 primitive.
        let mut delay: Option<Expression> = None;
        let mut delay_fall: Option<Expression> = None;
        let mut delay_off = None;
        if self.eat(TokenKind::Hash).is_some() {
            if self.eat(TokenKind::LParen).is_some() {
                let rise = self.parse_expression();
                delay = Some(self.parse_mintypmax_rest(rise));
                if self.eat(TokenKind::Comma).is_some() {
                    let fall = self.parse_expression();
                    delay_fall = Some(self.parse_mintypmax_rest(fall));
                    if self.eat(TokenKind::Comma).is_some() {
                        let off = self.parse_expression();
                        delay_off = Some(self.parse_mintypmax_rest(off));
                    }
                }
                let mut depth = 1;
                while depth > 0 && !self.at(TokenKind::Eof) {
                    match self.current_kind() {
                        TokenKind::LParen => {
                            depth += 1;
                            self.bump();
                        }
                        TokenKind::RParen => {
                            depth -= 1;
                            self.bump();
                        }
                        _ => {
                            self.bump();
                        }
                    }
                }
            } else {
                delay = Some(self.parse_delay_value());
            }
        }
        let mut instances = Vec::new();
        loop {
            let istart = self.current_span().start;
            let name = if self.at(TokenKind::Identifier) {
                Some(self.parse_identifier())
            } else {
                None
            };
            let dimensions = self.parse_unpacked_dimensions();
            // §28.3.4: an array of instances shall be named by an
            // identifier; only a single instance may be unnamed.
            if name.is_none() && !dimensions.is_empty() {
                self.error(
                    "an array of gate instances shall be named by an identifier \
                     (IEEE 1800-2017 §28.3.4)",
                );
            }
            // §28.3.5: one identifier carries only one range; reusing the
            // name for a second instance in the same declaration
            // (`nand t[0:3] (...), t[4:7] (...);`) is illegal.
            if let Some(n) = &name
                && instances
                    .iter()
                    .any(|i: &GateInstance| i.name.as_ref().is_some_and(|m| m.name == n.name))
            {
                self.error(format!(
                    "gate instance name '{}' is already used in this declaration; \
                     one identifier shall carry only one range \
                     (IEEE 1800-2017 §28.3.5)",
                    n.name
                ));
            }
            let mut terminals = Vec::new();
            self.expect(TokenKind::LParen);
            loop {
                terminals.push(self.parse_expression());
                if self.eat(TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect(TokenKind::RParen);
            instances.push(GateInstance {
                name,
                dimensions,
                terminals,
                span: self.span_from(istart),
            });
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::Semicolon);
        GateInstantiation {
            gate_type,
            strength: strength.as_deref().map(PrimitiveStrength::from_text),
            delay: delay.map(Box::new),
            delay_fall: delay_fall.map(Box::new),
            delay_off: delay_off.map(Box::new),
            instances,
            span: self.span_from(start),
        }
    }
}
