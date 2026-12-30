//! Data type parsing (IEEE 1800-2017 §A.2.2)

use super::{Parser, compact_syntax_list};
use crate::ast::expr::NamedArgData;
use crate::ast::types::*;
use crate::diagnostics::Diagnostic;
use crate::lexer::token::TokenKind;

impl<'a> Parser<'a> {
    pub(super) fn is_data_type_keyword(&self) -> bool {
        matches!(
            self.current_kind(),
            TokenKind::KwBit
                | TokenKind::KwLogic
                | TokenKind::KwReg
                | TokenKind::KwByte
                | TokenKind::KwShortint
                | TokenKind::KwInt
                | TokenKind::KwLongint
                | TokenKind::KwInteger
                | TokenKind::KwTime
                | TokenKind::KwReal
                | TokenKind::KwShortreal
                | TokenKind::KwRealtime
                | TokenKind::KwString
                | TokenKind::KwChandle
                | TokenKind::KwEvent
                | TokenKind::KwVoid
                | TokenKind::KwStruct
                | TokenKind::KwUnion
                | TokenKind::KwEnum
                | TokenKind::KwSigned
                | TokenKind::KwUnsigned
                | TokenKind::KwInterface
        )
    }

    /// §25.9: the current tokens start a virtual-interface type —
    /// `virtual [interface] <iface> …`. The lookahead keeps `virtual
    /// function` / `virtual class` (qualifiers, not types) out; that is
    /// also why `KwVirtual` is not in `is_data_type_keyword`, whose other
    /// callers probe declaration starts where those forms appear.
    pub(super) fn starts_virtual_interface_type(&self) -> bool {
        self.at(TokenKind::KwVirtual)
            && matches!(
                self.peek_kind(),
                TokenKind::Identifier | TokenKind::KwInterface
            )
    }

    #[allow(dead_code)]
    pub(super) fn is_type_start(&self) -> bool {
        self.is_data_type_keyword() || self.at(TokenKind::Identifier)
    }

    /// `wire`, `tri`, `supply0`, … — a net-type keyword, which may head a
    /// net declaration at module OR compilation-unit ($unit) scope.
    pub(super) fn is_net_type_keyword(&self) -> bool {
        matches!(
            self.current_kind(),
            TokenKind::KwWire
                | TokenKind::KwTri
                | TokenKind::KwWand
                | TokenKind::KwWor
                | TokenKind::KwTriand
                | TokenKind::KwTrior
                | TokenKind::KwTri0
                | TokenKind::KwTri1
                | TokenKind::KwTrireg
                | TokenKind::KwSupply0
                | TokenKind::KwSupply1
                | TokenKind::KwUwire
                | TokenKind::KwWreal
        )
    }

    /// The identifier spelling of a `virtual <iface>` type argument
    /// (`virtual mem_if#(8,8)`) from the tokens that follow `virtual`.
    pub(super) fn virtual_type_arg_text(toks: &[String]) -> String {
        let compact = toks
            .join(" ")
            .replace(" # ", "#")
            .replace("# (", "#(")
            .replace("( ", "(")
            .replace(" )", ")")
            .replace(" ,", ",");
        format!("virtual {}", compact)
    }

    pub(super) fn parse_data_type(&mut self) -> DataType {
        let start = self.current_span().start;
        match self.current_kind() {
            // §6.20.2.1 / §25.3: `virtual [interface] <iface>[#(params)][.modport]`
            // used as a type — e.g. a parameter-type default
            // `#(type IFType = virtual x_if)`.
            TokenKind::KwVirtual => {
                self.bump();
                self.eat(TokenKind::KwInterface);
                let name = self.parse_identifier();
                let type_args = if self.at(TokenKind::Hash) {
                    self.parse_type_args_hash(start)
                } else {
                    Vec::new()
                };
                let modport = if self.eat(TokenKind::Dot).is_some() {
                    Some(self.parse_identifier())
                } else {
                    None
                };
                DataType::Interface {
                    name: Box::new(name),
                    modport: modport.map(Box::new),
                    type_args,
                    span: self.span_from(start),
                }
            }
            // §6.23 Keep the operand until declaration binding, using the
            // same representation as a type operator on a typed pattern.
            // IEEE 1800-2023 §6.20.2.1: `type(expr)` in type position.
            TokenKind::KwType if self.peek_kind() == TokenKind::LParen => {
                // §8.23 / §6.20.2.1: a literal `type(this)` resolves to the
                // enclosing class name (captured at parse time). Must be
                // checked BEFORE the generic `type(expr)` operand path, and
                // is illegal outside a class declaration.
                let is_this = crate::is_sv2023()
                    && self.peek_kind() == TokenKind::LParen
                    && {
                        // After `type`, the next token is `(`; the operand
                        // sits at offset 2 and must be exactly `this`.
                        let k = self.peek_kind_n(2);
                        // `this` scans as KwThis (bare keyword) or, in echo
                        // contexts, an Identifier whose text is "this".
                        k == TokenKind::KwThis
                            || (k == TokenKind::Identifier
                                && self.tokens.get(self.pos + 2).is_some_and(|t| {
                                    self.token_text(t) == "this"
                                }))
                    }
                    && self.peek_kind_n(3) == TokenKind::RParen;
                if is_this {
                    let span = self.span_from(start);
                    self.bump(); // 'type'
                    self.bump(); // '('
                    self.bump(); // 'this'
                    self.expect(TokenKind::RParen);
                    if let Some(cls) = crate::current_class_name() {
                        return DataType::TypeReference {
                            name: Box::new(TypeName {
                                scopes: Vec::new(),
                                name: crate::ast::Identifier { name: cls, span },
                                span,
                                bound: Default::default(),
                            }),
                            dimensions: Vec::new(),
                            type_args: Vec::new(),
                            span,
                        };
                    }
                    // §8.23: `type(this)` outside a class declaration is
                    // illegal (there is no enclosing class to name).
                    self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                        "'type(this)' is only legal inside a class declaration \
                         (IEEE 1800-2023 §8.23)".to_string(),
                        span,
                    ));
                    return DataType::Implicit {
                        signing: None,
                        dimensions: Vec::new(),
                        span,
                    };
                }
                use crate::ast::expr::ExprKind;
                let expr = self.parse_expression();
                let span = self.span_from(start);
                if let ExprKind::SystemCall(call) = expr.kind
                    && call.name == "$__xz_type_op"
                {
                    return DataType::TypeReference {
                        name: Box::new(TypeName {
                            scopes: Vec::new(),
                            name: crate::ast::Identifier { name: call.name, span },
                            span,
                            bound: Default::default(),
                        }),
                        dimensions: Vec::new(),
                        type_args: call.args,
                        span,
                    };
                }
                DataType::Implicit { signing: None, dimensions: Vec::new(), span }
            }
            TokenKind::KwBit | TokenKind::KwLogic | TokenKind::KwReg => {
                let kind = match self.bump().kind {
                    TokenKind::KwBit => IntegerVectorType::Bit,
                    TokenKind::KwLogic => IntegerVectorType::Logic,
                    _ => IntegerVectorType::Reg,
                };
                let signing = self.parse_optional_signing();
                let dimensions = self.parse_packed_dimensions();
                DataType::IntegerVector {
                    kind,
                    signing,
                    dimensions,
                    span: self.span_from(start),
                }
            }
            TokenKind::KwByte
            | TokenKind::KwShortint
            | TokenKind::KwInt
            | TokenKind::KwLongint
            | TokenKind::KwInteger
            | TokenKind::KwTime => {
                let kind = match self.bump().kind {
                    TokenKind::KwByte => IntegerAtomType::Byte,
                    TokenKind::KwShortint => IntegerAtomType::ShortInt,
                    TokenKind::KwInt => IntegerAtomType::Int,
                    TokenKind::KwLongint => IntegerAtomType::LongInt,
                    TokenKind::KwInteger => IntegerAtomType::Integer,
                    _ => IntegerAtomType::Time,
                };
                let signing = self.parse_optional_signing();
                DataType::IntegerAtom {
                    kind,
                    signing,
                    span: self.span_from(start),
                }
            }
            TokenKind::KwReal => {
                self.bump();
                DataType::Real {
                    kind: RealType::Real,
                    span: self.span_from(start),
                }
            }
            TokenKind::KwShortreal => {
                self.bump();
                DataType::Real {
                    kind: RealType::ShortReal,
                    span: self.span_from(start),
                }
            }
            TokenKind::KwRealtime => {
                self.bump();
                DataType::Real {
                    kind: RealType::RealTime,
                    span: self.span_from(start),
                }
            }
            TokenKind::KwString => {
                self.bump();
                DataType::Simple {
                    kind: SimpleType::String,
                    span: self.span_from(start),
                }
            }
            TokenKind::KwChandle => {
                self.bump();
                DataType::Simple {
                    kind: SimpleType::Chandle,
                    span: self.span_from(start),
                }
            }
            TokenKind::KwEvent => {
                self.bump();
                DataType::Simple {
                    kind: SimpleType::Event,
                    span: self.span_from(start),
                }
            }
            TokenKind::KwInterface => {
                self.bump();
                let name = self.parse_identifier();
                // §25.9 / §8.4: class-item parsing consumes `virtual` as
                // a qualifier, leaving `interface I #(...)` as the type.
                // Preserve its parameter assignments before the modport,
                // just as the `virtual` and named-type paths do.
                let type_args = self.parse_type_args_hash(start);
                let modport = if self.eat(TokenKind::Dot).is_some() {
                    Some(self.parse_identifier())
                } else {
                    None
                };
                DataType::Interface {
                    name: Box::new(name),
                    modport: modport.map(Box::new),
                    type_args,
                    span: self.span_from(start),
                }
            }
            TokenKind::KwVoid => {
                self.bump();
                DataType::Void(self.span_from(start))
            }
            TokenKind::KwEnum => self.parse_enum_type(),
            TokenKind::KwStruct | TokenKind::KwUnion => self.parse_struct_type(),
            TokenKind::KwSigned | TokenKind::KwUnsigned => {
                let signing = self.parse_optional_signing();
                let dimensions = self.parse_packed_dimensions();
                DataType::Implicit {
                    signing,
                    dimensions,
                    span: self.span_from(start),
                }
            }
            TokenKind::Identifier | TokenKind::EscapedIdentifier => {
                let name = self.parse_type_name();
                // Parse optional parameterized type list #(...). Collect
                // the positional arguments as expressions; named (.NAME(expr))
                // args are captured by value only (name discarded for now).
                let type_args = self.parse_type_args_hash(start);
                if name.scopes.is_empty() && self.at(TokenKind::Dot) {
                    self.bump();
                    let modport = Some(self.parse_identifier());
                    let _dimensions = self.parse_packed_dimensions();
                    DataType::Interface {
                        name: Box::new(name.name),
                        modport: modport.map(Box::new),
                        type_args: type_args.clone(),
                        span: self.span_from(start),
                    }
                } else {
                    let dimensions = self.parse_packed_dimensions();
                    DataType::TypeReference {
                        name: Box::new(name),
                        dimensions,
                        type_args,
                        span: self.span_from(start),
                    }
                }
            }
            // Implicit data type that begins with a packed dimension, e.g.
            // `var [7:0] y;` or `wire [3:0] w;` reached via a `data_type`
            // context. Consume the dimensions so the declarator list parses.
            TokenKind::LBracket => {
                let dimensions = self.parse_packed_dimensions();
                DataType::Implicit {
                    signing: None,
                    dimensions,
                    span: self.span_from(start),
                }
            }
            _ => DataType::Implicit {
                signing: None,
                dimensions: Vec::new(),
                span: self.span_from(start),
            },
        }
    }

    /// The optional `#(...)` specialization after a (possibly scoped) type
    /// name — shared between `parse_data_type`'s Identifier arm and the
    /// module-item path for `pkg::class #(...) var = new;` declarations,
    /// which previously never consumed the `#` and died with
    /// "expected identifier, found Hash".
    pub(super) fn parse_type_args_hash(
        &mut self,
        start: u32,
    ) -> Vec<crate::ast::expr::Expression> {
        let mut type_args: Vec<crate::ast::expr::Expression> = Vec::new();
        if self.eat(TokenKind::Hash).is_some() {
            if self.eat(TokenKind::LParen).is_some() {
                self.check_param_list_form();
                if !self.at(TokenKind::RParen) {
                    loop {
                        if self.eat(TokenKind::Dot).is_some() {
                            // §8.25 / A.4.1.1 named parameter assignment
                            // `.NAME(value)`: keep the name, so the value binds
                            // to NAME whatever its position — dropping it bound
                            // `#(.W(5))` to whichever parameter came first.
                            // `.NAME()` leaves NAME at its default.
                            let pname = self.parse_identifier();
                            self.expect(TokenKind::LParen);
                            if !self.at(TokenKind::RParen) {
                                // A keyword TYPE value (`.T(bit [5:0])`) is
                                // no expression: `parse_expression` dropped it.
                                let value = if self.is_data_type_keyword()
                                    && !self.followed_by_cast_quote()
                                {
                                    self.parse_type_keyword_arg(start)
                                } else {
                                    self.parse_expression()
                                };
                                let sp = self.span_from(start);
                                type_args.push(crate::ast::expr::Expression::new(
                                    crate::ast::expr::ExprKind::NamedArg(Box::new(NamedArgData {
                                        name: pname,
                                        expr: Some(Box::new(value)),
                                    })),
                                    sp,
                                ));
                            }
                            self.expect(TokenKind::RParen);
                        } else if self.is_data_type_keyword()
                            && !self.followed_by_cast_quote()
                        {
                            let arg = self.parse_type_keyword_arg(start);
                            type_args.push(arg);
                        } else if self.at(TokenKind::KwVirtual)
                            && (self.peek_kind() == TokenKind::KwInterface
                                || self.peek_kind() == TokenKind::Identifier)
                        {
                            // §25.9: `virtual <iface_type>` (or
                            // `virtual interface <iface>`) as a
                            // type-parameter argument, e.g.
                            // `uvc_env#(virtual uvc_intf)`. Capture
                            // the leaf as an Ident expression so
                            // per-spec keying recovers the signature,
                            // matching the builtin-keyword path above.
                            let tok_text = self.current_text().into_owned(); // 'virtual'
                            let tsp = self.current_span();
                            // Reconstruct the FULL interface type
                            // (`mem_if#(8,8)`) from the tokens that
                            // `parse_data_type()` consumes. The old code
                            // grabbed `self.pos - 1` afterwards, which is
                            // the LAST token of that type — the closing
                            // `)` of a parameterized interface — so
                            // `uvc_env#(virtual mem_if#(8,8))` recorded
                            // `virtual )` and every resource/pool type
                            // key using it diverged.
                            let name_start = self.pos + 1;
                            let _dt = self.parse_data_type();
                            let mut toks: Vec<String> = (name_start..self.pos)
                                .filter_map(|i| {
                                    self.tokens.get(i).map(|t| self.tokens.text(t).into_owned())
                                })
                                .collect();
                            if toks.is_empty() {
                                toks.push(tok_text.clone());
                            }
                            let full_name = Self::virtual_type_arg_text(&toks);
                            let sp = self.span_from(start);
                            let id = crate::ast::Identifier {
                                name: full_name,
                                span: crate::ast::Span {
                                    start: tsp.start,
                                    end: tsp.end,
                                },
                            };
                            let hier = crate::ast::expr::HierarchicalIdentifier {
                                root: None,
                                module_scoped: false,
                                path: vec![crate::ast::expr::HierPathSegment {
                                    name: id,
                                    selects: Vec::new(),
                                    scoped: false,
                                }],
                                span: sp,
                                cached_signal_id: crate::ast::cache::SignalCache::new(None),
                                cached_resolved_name: crate::ast::cache::NameCache::new(),
                                bound: crate::ast::binding::Bound::UNSET,
                            };
                            type_args.push(crate::ast::expr::Expression::new(
                                crate::ast::expr::ExprKind::Ident(Box::new(hier)),
                                sp,
                            ));
                        } else {
                            let expr = self.parse_expression();
                            let expr = if self.at(TokenKind::Colon) {
                                self.parse_mintypmax_rest(expr)
                            } else {
                                expr
                            };
                            type_args.push(expr);
                        }
                        if self.eat(TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                }
                self.expect(TokenKind::RParen);
            } else if matches!(
                self.current_kind(),
                TokenKind::IntegerLiteral | TokenKind::RealLiteral | TokenKind::TimeLiteral
            ) || (self.at(TokenKind::Identifier)
                && matches!(
                    self.peek_kind(),
                    TokenKind::Identifier | TokenKind::EscapedIdentifier
                ))
            {
                type_args.push(self.parse_delay_value());
            }
        }
        type_args
    }

    /// A builtin/keyword TYPE as a `#(...)` type parameter argument (e.g.
    /// `uvm_resource#(int)`). `parse_expression` can't represent a type
    /// keyword — it yields an Empty expr, losing the specialization — so
    /// capture the type's leaf name as an Ident expression. Downstream
    /// per-spec keying (type_bindings / current_spec) then recovers the
    /// signature, matching the expression-context `Specialization`'s
    /// `type_args_text`. Class-name args already parse as an Ident via
    /// `parse_expression`.
    ///
    /// A vector type with a packed range (`bit [5:0]`, §6.20.2) keeps its
    /// whole type as a `TypeLiteral` — the form a data declaration's
    /// `P#(bit [5:0]) x;` already produces — since the leaf keyword alone
    /// names a 1-bit type and every property typed by the parameter came
    /// out the default type's width.
    fn parse_type_keyword_arg(&mut self, start: u32) -> crate::ast::expr::Expression {
        let tok_text = self.current_text().into_owned();
        let tsp = self.current_span();
        let dt = self.parse_data_type();
        let sp = self.span_from(start);
        if matches!(&dt, crate::ast::types::DataType::IntegerVector { dimensions, .. }
            if !dimensions.is_empty())
            || matches!(
                &dt,
                crate::ast::types::DataType::IntegerAtom {
                    signing: Some(_),
                    ..
                } | crate::ast::types::DataType::IntegerVector {
                    signing: Some(_),
                    ..
                }
            )
        {
            return crate::ast::expr::Expression::new(
                crate::ast::expr::ExprKind::TypeLiteral(Box::new(dt)),
                sp,
            );
        }
        let id = crate::ast::Identifier {
            name: tok_text,
            span: crate::ast::Span {
                start: tsp.start,
                end: tsp.end,
            },
        };
        let hier = crate::ast::expr::HierarchicalIdentifier {
            root: None,
            module_scoped: false,
            path: vec![crate::ast::expr::HierPathSegment {
                name: id,
                selects: Vec::new(),
                scoped: false,
            }],
            span: sp,
            cached_signal_id: crate::ast::cache::SignalCache::new(None),
            cached_resolved_name: crate::ast::cache::NameCache::new(),
            bound: crate::ast::binding::Bound::UNSET,
        };
        crate::ast::expr::Expression::new(crate::ast::expr::ExprKind::Ident(Box::new(hier)), sp)
    }

    /// Parse a (possibly `::`-chained) type name: `T`, `pkg::T`,
    /// `pkg::cls::T`, `pkg::cls::sub::T` (IEEE 1800-2017 §8.23) and
    /// `cls#(N)::T` (§8.25.1 — a parameterized class as scope prefix).
    ///
    /// Each consumed `ident` becomes a scope link; a `#(...)` between a
    /// link and its `::` (`cls#(N)::t`) is captured as that link's
    /// specialization args. A TRAILING `#(...)` — the leaf's own
    /// specialization, `cls#(N) var;` — is deliberately left unconsumed
    /// for the caller: `parse_data_type` parses it via
    /// `parse_type_args_hash`, exactly as it did before chains existed.
    pub(super) fn parse_type_name(&mut self) -> TypeName {
        let start = self.current_span().start;
        let mut scopes: Vec<crate::ast::types::TypeScope> = Vec::new();
        let mut name = self.parse_identifier();
        let mut bound = crate::ast::binding::Bound::UNSET;
        loop {
            if self.at(TokenKind::DoubleColon) {
                self.bump(); // ::
                scopes.push(crate::ast::types::TypeScope {
                    name,
                    type_args: Vec::new(),
                });
                name = self.parse_identifier();
                continue;
            }
            // `x #(...) ::` — a parameterized class used as a scope link
            // (§8.25.1). Peek past the balanced `#(...)` and only consume
            // it when a `::` follows; otherwise it is the leaf's own
            // specialization and belongs to the caller.
            if self.at(TokenKind::Hash)
                && self.peek_kind() == TokenKind::LParen
                && self.peek_hash_paren_is_scope_link()
            {
                let args = self.parse_type_args_hash(start);
                self.expect(TokenKind::DoubleColon);
                if args.is_empty() {
                    bound = bound.with_explicit_empty_spec(scopes.len());
                }
                scopes.push(crate::ast::types::TypeScope {
                    name,
                    type_args: args,
                });
                name = self.parse_identifier();
                continue;
            }
            break;
        }
        TypeName {
            scopes,
            name,
            span: self.span_from(start),
            bound,
        }
    }

    /// Whether the `#(` at the current position opens a SCOPE-link
    /// specialization — i.e. the balanced `#(...)` is followed by `::`
    /// (`cls#(N)::t`) rather than terminating the type name
    /// (`cls#(N) var;`). Pure lookahead: consumes nothing.
    pub(super) fn peek_hash_paren_is_scope_link(&self) -> bool {
        let mut p = self.pos;
        if self.tokens.get(p).map(|t| t.kind) != Some(TokenKind::Hash) {
            return false;
        }
        p += 1;
        if self.tokens.get(p).map(|t| t.kind) != Some(TokenKind::LParen) {
            return false;
        }
        p += 1;
        let mut depth = 1;
        while depth > 0 && p < self.tokens.len() {
            match self.tokens[p].kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => depth -= 1,
                _ => {}
            }
            p += 1;
        }
        self.tokens.get(p).map(|t| t.kind) == Some(TokenKind::DoubleColon)
    }

    /// Skip an optional inline `(* attr_spec *)` attribute. Used at points
    /// where the LRM grammar permits attribute_instance prefixes that the
    /// preprocessor's standalone-line stripper missed. Tolerates nested
    /// parens inside the attribute body.
    pub(super) fn skip_optional_attribute(&mut self) {
        if self.at(TokenKind::LParen) && self.peek_kind() == TokenKind::Star {
            self.bump(); // (
            self.bump(); // *
            // consume up to and including the closing *)
            while !self.at(TokenKind::Eof) {
                if self.at(TokenKind::Star) && self.peek_kind() == TokenKind::RParen {
                    self.bump();
                    self.bump();
                    break;
                }
                self.bump();
            }
        }
    }

    pub(super) fn parse_optional_signing(&mut self) -> Option<Signing> {
        match self.current_kind() {
            TokenKind::KwSigned => {
                self.bump();
                Some(Signing::Signed)
            }
            TokenKind::KwUnsigned => {
                self.bump();
                Some(Signing::Unsigned)
            }
            _ => None,
        }
    }

    pub(super) fn parse_optional_lifetime(&mut self) -> Option<Lifetime> {
        match self.current_kind() {
            TokenKind::KwStatic => {
                self.bump();
                Some(Lifetime::Static)
            }
            TokenKind::KwAutomatic => {
                self.bump();
                Some(Lifetime::Automatic)
            }
            _ => None,
        }
    }

    pub(super) fn parse_packed_dimensions(&mut self) -> Vec<PackedDimension> {
        let mut dims = Vec::new();
        while self.at(TokenKind::LBracket) {
            let start = self.current_span().start;
            self.bump();
            if self.at(TokenKind::RBracket) {
                self.bump();
                dims.push(PackedDimension::Unsized(self.span_from(start)));
            } else {
                // `packed_dimension ::= [ constant_range ] | unsized_dimension`
                // (§A.2.5): the `[constant_expression]` form exists only for
                // unpacked dimensions. Real code writes `bit [WIDTH] x;`
                // meaning WIDTH bits, so name the defect once and recover as
                // `[WIDTH-1:0]` instead of letting `expect(Colon)` cascade
                // into "expected expression" on the same token.
                //
                // Only directly after a builtin integral type: at `$unit`
                // scope a fragment such as `if_obj[0].data = v;` reaches this
                // parser with `[` after an identifier, where `[N]` is a
                // select, not a dimension.
                let size_only_ok = self.pos >= 2
                    && matches!(
                        self.tokens[self.pos - 2].kind,
                        TokenKind::KwBit
                            | TokenKind::KwLogic
                            | TokenKind::KwReg
                            | TokenKind::KwByte
                            | TokenKind::KwShortint
                            | TokenKind::KwInt
                            | TokenKind::KwLongint
                            | TokenKind::KwInteger
                            | TokenKind::KwTime
                            | TokenKind::KwSigned
                            | TokenKind::KwUnsigned
                    );
                let left = self.parse_expression();
                if self.eat(TokenKind::Colon).is_some() {
                    let right = self.parse_expression();
                    self.expect(TokenKind::RBracket);
                    dims.push(PackedDimension::Range {
                        left: Box::new(left),
                        right: Box::new(right),
                        span: self.span_from(start),
                    });
                } else if self.at(TokenKind::RBracket) && size_only_ok {
                    self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                        "nonstandard packed dimension `[N]`: a packed dimension \
                             must be a range `[N-1:0]`, not a size (IEEE 1800-2023 \
                             A.2.5: the `[constant_expression]` form is \
                             unpacked-only)",
                        self.current_span(),
                    ));
                    self.bump();
                    let span = self.span_from(start);
                    let num = |v: &str| {
                        crate::ast::expr::Expression::new(
                            crate::ast::expr::ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::Integer {
                                    size: None,
                                    signed: false,
                                    base: crate::ast::expr::NumberBase::Decimal,
                                    value: v.to_string(),
                                    cached_val: crate::ast::cache::LiteralCache::new(None),
                                })),
                            span,
                        )
                    };
                    let msb = crate::ast::expr::Expression::new(
                        crate::ast::expr::ExprKind::Binary {
                            op: crate::ast::expr::BinaryOp::Sub,
                            left: Box::new(left),
                            right: Box::new(num("1")),
                        },
                        span,
                    );
                    dims.push(PackedDimension::Range {
                        left: Box::new(msb),
                        right: Box::new(num("0")),
                        span,
                    });
                } else {
                    self.expect(TokenKind::Colon);
                    let right = self.parse_expression();
                    self.expect(TokenKind::RBracket);
                    dims.push(PackedDimension::Range {
                        left: Box::new(left),
                        right: Box::new(right),
                        span: self.span_from(start),
                    });
                }
            }
        }
        compact_syntax_list(dims)
    }

    pub(super) fn parse_unpacked_dimensions(&mut self) -> Vec<UnpackedDimension> {
        let mut dims = Vec::new();
        while self.at(TokenKind::LBracket) {
            let start = self.current_span().start;
            self.bump();
            if self.at(TokenKind::RBracket) {
                self.bump();
                dims.push(UnpackedDimension::Unsized(self.span_from(start)));
            } else if self.at(TokenKind::Dollar) {
                self.bump();
                let max_size = if self.eat(TokenKind::Colon).is_some() {
                    Some(Box::new(self.parse_expression()))
                } else {
                    None
                };
                self.expect(TokenKind::RBracket);
                dims.push(UnpackedDimension::Queue {
                    max_size,
                    span: self.span_from(start),
                });
            } else if self.at(TokenKind::Star) {
                self.bump();
                self.expect(TokenKind::RBracket);
                dims.push(UnpackedDimension::Associative {
                    data_type: None,
                    span: self.span_from(start),
                });
            } else if self.is_associative_index_type_start() {
                // Associative arrays use a data type between brackets, but
                // scoped constants like [pkg::WIDTH-1:0] look similar at the
                // beginning. Only keep the associative parse if it closes the
                // bracket immediately; otherwise rewind and treat it as a
                // regular expression/range dimension.
                let save_pos = self.pos;
                let save_diags = self.diagnostics.len();
                let dt = self.parse_data_type();
                if self.at(TokenKind::RBracket) && self.diagnostics.len() == save_diags {
                    self.expect(TokenKind::RBracket);
                    dims.push(UnpackedDimension::Associative {
                        data_type: Some(Box::new(dt)),
                        span: self.span_from(start),
                    });
                } else {
                    // Rewind the position AND the diagnostics the speculative
                    // parse emitted. On `[pkg::LIM[3]]` the data-type parse
                    // consumes `pkg::LIM`, then treats `[3]` as packed
                    // dimensions and reports "expected Colon" / "expected
                    // expression" — errors that survived the position rewind
                    // and failed the whole file even though the expression
                    // re-parse below succeeds. Same snapshot/truncate
                    // convention as the speculative parses in items.rs.
                    self.pos = save_pos;
                    self.diagnostics.truncate(save_diags);
                    let expr = self.parse_expression();
                    if self.eat(TokenKind::Colon).is_some() {
                        let right = self.parse_expression();
                        self.expect(TokenKind::RBracket);
                        dims.push(UnpackedDimension::Range {
                            left: Box::new(expr),
                            right: Box::new(right),
                            span: self.span_from(start),
                        });
                    } else {
                        self.expect(TokenKind::RBracket);
                        dims.push(UnpackedDimension::Expression {
                            expr: Box::new(expr),
                            span: self.span_from(start),
                        });
                    }
                }
            } else {
                let expr = self.parse_expression();
                if self.eat(TokenKind::Colon).is_some() {
                    let right = self.parse_expression();
                    self.expect(TokenKind::RBracket);
                    dims.push(UnpackedDimension::Range {
                        left: Box::new(expr),
                        right: Box::new(right),
                        span: self.span_from(start),
                    });
                } else {
                    self.expect(TokenKind::RBracket);
                    dims.push(UnpackedDimension::Expression {
                        expr: Box::new(expr),
                        span: self.span_from(start),
                    });
                }
            }
        }
        compact_syntax_list(dims)
    }

    fn is_associative_index_type_start(&self) -> bool {
        if self.is_data_type_keyword() {
            return true;
        }
        if !self.at(TokenKind::Identifier) {
            return false;
        }
        match self.peek_kind() {
            TokenKind::RBracket | TokenKind::DoubleColon | TokenKind::Hash => true,
            TokenKind::LBracket => self.has_packed_dims_then_rbracket(),
            _ => false,
        }
    }

    /// Distinguish `aa[typedef_id [MSB:LSB]]` (associative key with packed dims)
    /// from an array/constant index expression like `aa[arr[0]]`.
    fn has_packed_dims_then_rbracket(&self) -> bool {
        let mut i = self.pos + 1;
        let mut saw_dim = false;
        while self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::LBracket) {
            i += 1;
            let mut depth = 1usize;
            let mut has_colon = false;
            while let Some(tok) = self.tokens.get(i) {
                match tok.kind {
                    TokenKind::LBracket => depth += 1,
                    TokenKind::RBracket => {
                        depth -= 1;
                        i += 1;
                        if depth == 0 {
                            break;
                        }
                        continue;
                    }
                    TokenKind::Colon if depth == 1 => has_colon = true,
                    TokenKind::Eof => return false,
                    _ => {}
                }
                i += 1;
            }
            if depth != 0 || !has_colon {
                return false;
            }
            saw_dim = true;
        }
        saw_dim
            && self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::RBracket)
    }
    fn parse_enum_type(&mut self) -> DataType {
        let start = self.current_span().start;
        self.expect(TokenKind::KwEnum);
        // Forward enum typedef `typedef enum name;` (§6.18): the identifier after
        // `enum` is the typedef NAME (left for the caller to consume), not a base
        // type or enum name. Return an empty enum without touching it.
        if self.at(TokenKind::Identifier)
            && matches!(self.peek_kind(), TokenKind::Semicolon | TokenKind::Comma)
        {
            return DataType::Enum(crate::ast::types::EnumType {
                base_type: None,
                members: Vec::new(),
                dimensions: Vec::new(),
                span: self.span_from(start),
            });
        }
        // XEZIM_RELAX_ENUM_NO_BASE (#623): `enum [1:0] {...}` has a packed
        // dimension and no base type, which §6.19's enum_base_type does not
        // allow; read it as `enum bit [1:0]`, as other tools do.
        let base_type = if self.at(TokenKind::LBracket) && crate::RELAX_ENUM_NO_BASE.get() {
            let bstart = self.current_span().start;
            let dimensions = self.parse_packed_dimensions();
            let span = self.span_from(bstart);
            self.diagnostics
                .push(crate::diagnostics::Diagnostic::warning(
                    "an enum with a packed dimension needs a base type; read as `bit` \
                     (IEEE 1800-2023 §6.19, XEZIM_RELAX_ENUM_NO_BASE)",
                    span,
                ));
            Some(Box::new(DataType::IntegerVector {
                kind: crate::ast::types::IntegerVectorType::Bit,
                signing: None,
                dimensions,
                span,
            }))
        } else if self.is_data_type_keyword() || self.at(TokenKind::Identifier) {
            // §6.19.1 (grammar A.2.2.1): `enum_base_type` may be a
            // `type_identifier`, and there is NO enum name between `enum` and `{`.
            // An identifier here was being discarded as a supposed "enum name", so
            // `typedef enum nib_t {A0,A1} e_t;` silently fell back to the 32-bit
            // int default — `$bits` read 32 instead of 4, and a signed base
            // (`enum sb_t {B0=-2,…}`) lost its sign so `e < 0` was false.
            Some(Box::new(self.parse_data_type()))
        } else {
            None
        };

        let _name = if self.at(TokenKind::Identifier) {
            Some(self.parse_identifier())
        } else {
            None
        };

        // Forward / bodyless enum typedef `typedef enum name;` (§6.18) — no member
        // list. (The forward name may have been consumed above as `base_type`;
        // harmless for a forward declaration.) Without this the member loop below
        // started on a non-`{` token and could spin without progress.
        if !self.at(TokenKind::LBrace) {
            return DataType::Enum(crate::ast::types::EnumType {
                base_type,
                members: Vec::new(),
                dimensions: Vec::new(),
                span: self.span_from(start),
            });
        }
        self.expect(TokenKind::LBrace);

        let mut members = Vec::new();
        loop {
            if self.at(TokenKind::RBrace) || self.at(TokenKind::Eof) {
                break;
            }
            let loop_start = self.pos;
            let mstart = self.current_span().start;
            let name = self.parse_identifier();
            // IEEE 1800-2017 §6.19 enum_name_declaration:
            //   identifier [ '[' integral_number [ ':' integral_number ] ']' ] [ '=' constant_expression ]
            // E.g. `ReqPeriResetIdx[0:1]` declares `ReqPeriResetIdx0` and
            // `ReqPeriResetIdx1`. We capture the range; downstream
            // elaboration can split it.
            // §6.19.1 enum name range. Two forms:
            //   name[N]      => N names, indices 0 .. N-1
            //   name[lo:hi]  => names indexed lo .. hi (inclusive, either dir)
            // Normalize the count form `[N]` to the inclusive range `[0 : N-1]`
            // so downstream expansion is uniform.
            let range = if self.eat(TokenKind::LBracket).is_some() {
                let parse_bound = |parser: &mut Self| {
                    use crate::ast::expr::{ExprKind, NumberLiteral};
                    let bound = parser.parse_expression();
                    if !matches!(&bound.kind, ExprKind::Number(n)
                        if matches!(&**n, NumberLiteral::Integer { .. }))
                    {
                        parser.diagnostics.push(crate::diagnostics::Diagnostic::error(
                            "enum name range requires an integral number (IEEE 1800-2023 A.2.4)",
                            bound.span,
                        ));
                    }
                    bound
                };
                let first = parse_bound(self);
                let (lo, hi) = if self.eat(TokenKind::Colon).is_some() {
                    (first, parse_bound(self))
                } else {
                    let sp = first.span;
                    let zero = crate::ast::expr::Expression::new(
                        crate::ast::expr::ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::Integer {
                                size: None,
                                signed: false,
                                base: crate::ast::expr::NumberBase::Decimal,
                                value: "0".to_string(),
                                cached_val: crate::ast::cache::LiteralCache::new(None),
                            })),
                        sp,
                    );
                    let one = crate::ast::expr::Expression::new(
                        crate::ast::expr::ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::Integer {
                                size: None,
                                signed: false,
                                base: crate::ast::expr::NumberBase::Decimal,
                                value: "1".to_string(),
                                cached_val: crate::ast::cache::LiteralCache::new(None),
                            })),
                        sp,
                    );
                    let nminus1 = crate::ast::expr::Expression::new(
                        crate::ast::expr::ExprKind::Binary {
                            op: crate::ast::expr::BinaryOp::Sub,
                            left: Box::new(first),
                            right: Box::new(one),
                        },
                        sp,
                    );
                    (zero, nminus1)
                };
                self.expect(TokenKind::RBracket);
                Some((lo, hi))
            } else {
                None
            };
            let init = if self.eat(TokenKind::Assign).is_some() {
                Some(self.parse_expression())
            } else {
                None
            };
            members.push(crate::ast::types::EnumMember {
                name,
                range,
                init,
                span: self.span_from(mstart),
            });
            if self.pos == loop_start {
                self.bump();
            } // defensive progress guard
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::RBrace);

        // IEEE 1800-2017 §6.19:
        // - An enum name with x/z init requires a 4-state base type.
        // - An unassigned name following an x/z-init name is a syntax error
        //   (the auto-increment from an unknown is undefined).
        let base_is_two_state = match &base_type {
            Some(bt) => is_two_state_base(bt),
            None => true, // default base `int` is 2-state
        };
        for (idx, m) in members.iter().enumerate() {
            let has_xz = m.init.as_ref().map_or(false, expr_has_xz_literal);
            if has_xz && base_is_two_state {
                self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                    format!(
                        "enum member '{}' has x/z in initializer but base type is 2-state",
                        m.name.name
                    ),
                    m.span,
                ));
            }
            if has_xz {
                if let Some(next) = members.get(idx + 1) {
                    if next.init.is_none() {
                        self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                            format!("enum member '{}' follows x/z-valued '{}' without an explicit initializer", next.name.name, m.name.name),
                            next.span,
                        ));
                    }
                }
            }
        }

        // §7.4.2: packed dims AFTER the body — `enum {...} [1:0] x;` is a
        // packed array of the enum (same as the struct body-suffix form).
        let dimensions = self.parse_packed_dimensions();
        DataType::Enum(crate::ast::types::EnumType {
            base_type,
            members,
            dimensions,
            span: self.span_from(start),
        })
    }

    fn parse_struct_type(&mut self) -> DataType {
        let start = self.current_span().start;
        let kind = if self.eat(TokenKind::KwUnion).is_some() {
            StructUnionKind::Union
        } else {
            self.expect(TokenKind::KwStruct);
            StructUnionKind::Struct
        };
        let tagged1 = self.eat(TokenKind::KwTagged).is_some();
        // §7.3.2 `union soft [packed]`. Gated on --sv2023 and on the aggregate
        // actually being a union: `struct soft` has no meaning, so leaving
        // `soft` unconsumed there lets the usual "unexpected token" diagnostic
        // fire rather than silently accepting it.
        let soft = crate::is_sv2023()
            && matches!(kind, StructUnionKind::Union)
            && self.eat(TokenKind::KwSoft).is_some();
        // §7.3.1: `union soft` without `packed` is still a packed union.
        let packed = self.eat(TokenKind::KwPacked).is_some() || soft;
        let tagged2 = self.eat(TokenKind::KwTagged).is_some();
        let tagged = tagged1 || tagged2;
        if tagged2 {
            self.diagnostics.push(Diagnostic::error(
                "'tagged' must appear before 'packed' in a union declaration (IEEE 1800-2023 §7.3.2, Syntax 7-2)"
                    .to_string(),
                self.span_from(start),
            ));
        }
        if soft && tagged {
            self.diagnostics.push(Diagnostic::error(
                "'soft' and 'tagged' cannot both appear on a union declaration (IEEE 1800-2023 §7.3.1, Syntax 7-2)"
                    .to_string(),
                self.span_from(start),
            ));
        }
        if matches!(kind, StructUnionKind::Struct) && tagged {
            self.diagnostics.push(Diagnostic::error(
                "'tagged' is only allowed on a union, not a struct (IEEE 1800-2023 §7.2, §7.3.2)"
                    .to_string(),
                self.span_from(start),
            ));
        }
        let signing = self.parse_optional_signing();
        if signing.is_some() && !packed && !soft {
            self.diagnostics.push(Diagnostic::error(
                "'signed'/'unsigned' is only allowed on a packed struct or union (IEEE 1800-2023 §7.2.1, Syntax 7-1)"
                    .to_string(),
                self.span_from(start),
            ));
        }
        // Forward / bodyless `struct`/`union` — e.g. the forward typedef
        // `typedef union myu;` (IEEE 1800-2017 §6.18). With no `{`, there is no
        // member list: return an empty aggregate. Without this guard the member
        // loop below started at a non-`{` token (`expect(LBrace)` reports the
        // error but doesn't consume) and could spin without making progress,
        // pushing members until the process OOMs.
        if !self.at(TokenKind::LBrace) {
            return DataType::Struct(StructUnionType {
                kind,
                packed,
                tagged,
                soft,
                signing,
                members: Vec::new(),
                dimensions: Vec::new(),
                span: self.span_from(start),
            });
        }
        self.expect(TokenKind::LBrace);
        let mut members = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let mstart = self.current_span().start;
            let loop_start_pos = self.pos;
            let rand_qualifier = match self.current_kind() {
                TokenKind::KwRand => {
                    self.bump();
                    Some(RandQualifier::Rand)
                }
                TokenKind::KwRandc => {
                    self.bump();
                    Some(RandQualifier::Randc)
                }
                _ => None,
            };
            if rand_qualifier.is_some() && (packed || matches!(kind, StructUnionKind::Union)) {
                self.diagnostics.push(Diagnostic::error(
                    "'rand'/'randc' qualifier is only allowed on members of an unpacked struct (IEEE 1800-2023 §7.2.1, §7.3, §18.4)"
                        .to_string(),
                    self.span_from(mstart),
                ));
            }
            let data_type = self.parse_data_type();
            if matches!(data_type, DataType::Void(_))
                && !(matches!(kind, StructUnionKind::Union) && tagged)
            {
                self.diagnostics.push(Diagnostic::error(
                    "'void' member is only allowed in a tagged union (IEEE 1800-2023 §7.2, §7.3.2)"
                        .to_string(),
                    self.span_from(mstart),
                ));
            }
            let mut declarators = Vec::new();
            loop {
                let dstart = self.current_span().start;
                let name = self.parse_identifier();
                let dimensions = self.parse_unpacked_dimensions();
                let init = if self.eat(TokenKind::Assign).is_some() {
                    Some(self.parse_expression())
                } else {
                    None
                };
                declarators.push(StructDeclarator {
                    name,
                    dimensions,
                    init,
                    span: self.span_from(dstart),
                });
                if self.eat(TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect(TokenKind::Semicolon);
            members.push(StructMember {
                rand_qualifier,
                data_type,
                declarators,
                span: self.span_from(mstart),
            });
            // Defensive: guarantee forward progress so a malformed body can
            // never spin this loop into an OOM.
            if self.pos == loop_start_pos {
                self.bump();
            }
        }
        self.expect(TokenKind::RBrace);
        // Packed array dimensions after the body: `struct packed {...} [N-1:0] x;`
        let dimensions = self.parse_packed_dimensions();
        if !packed && !soft && !dimensions.is_empty() {
            self.diagnostics.push(Diagnostic::error(
                "packed dimensions are not allowed on an unpacked struct or union (IEEE 1800-2023 §7.2.1, §7.4.1)"
                    .to_string(),
                self.span_from(start),
            ));
        }
        DataType::Struct(StructUnionType {
            kind,
            packed,
            tagged,
            soft,
            signing,
            members,
            dimensions,
            span: self.span_from(start),
        })
    }

    pub(super) fn parse_optional_direction(&mut self) -> Option<PortDirection> {
        match self.current_kind() {
            TokenKind::KwInput => {
                self.bump();
                Some(PortDirection::Input)
            }
            TokenKind::KwOutput => {
                self.bump();
                Some(PortDirection::Output)
            }
            TokenKind::KwInout => {
                self.bump();
                Some(PortDirection::Inout)
            }
            TokenKind::KwRef => {
                self.bump();
                // IEEE 1800-2023 §13.5.2: `ref static` is a lifetime-pinned ref.
                // We accept the syntax and treat it as a normal ref; the static
                // guarantee is trivially satisfied for module-scope referents.
                if crate::is_sv2023() && self.current_kind() == TokenKind::KwStatic {
                    self.bump();
                }
                Some(PortDirection::Ref)
            }
            _ => None,
        }
    }

    pub(super) fn parse_optional_net_type(&mut self) -> Option<NetType> {
        match self.current_kind() {
            TokenKind::KwWire => {
                self.bump();
                Some(NetType::Wire)
            }
            TokenKind::KwTri => {
                self.bump();
                Some(NetType::Tri)
            }
            TokenKind::KwWand => {
                self.bump();
                Some(NetType::Wand)
            }
            TokenKind::KwWor => {
                self.bump();
                Some(NetType::Wor)
            }
            TokenKind::KwTriand => {
                self.bump();
                Some(NetType::TriAnd)
            }
            TokenKind::KwTrior => {
                self.bump();
                Some(NetType::TriOr)
            }
            TokenKind::KwTri0 => {
                self.bump();
                Some(NetType::Tri0)
            }
            TokenKind::KwTri1 => {
                self.bump();
                Some(NetType::Tri1)
            }
            TokenKind::KwSupply0 => {
                self.bump();
                Some(NetType::Supply0)
            }
            TokenKind::KwSupply1 => {
                self.bump();
                Some(NetType::Supply1)
            }
            TokenKind::KwTrireg => {
                self.bump();
                Some(NetType::TriReg)
            }
            TokenKind::KwUwire => {
                self.bump();
                Some(NetType::Uwire)
            }
            // §6.6.8 interconnect: a typeless net — declaration and port
            // forms both route through the normal net machinery; the
            // elaborator shapes whichever side of a port connection is the
            // typeless one. Recognising it as a NET TYPE rather than a data
            // type is what lets an ANSI port list carry one.
            TokenKind::KwInterconnect => {
                self.bump();
                Some(NetType::Interconnect)
            }
            TokenKind::KwWreal => {
                self.bump();
                Some(NetType::Wreal)
            }
            _ => None,
        }
    }

    pub(super) fn is_port_direction(&self) -> bool {
        matches!(
            self.current_kind(),
            TokenKind::KwInput | TokenKind::KwOutput | TokenKind::KwInout | TokenKind::KwRef
        )
    }
}

fn is_two_state_base(dt: &DataType) -> bool {
    match dt {
        DataType::IntegerVector { kind, .. } => matches!(kind, IntegerVectorType::Bit),
        DataType::IntegerAtom { kind, .. } => matches!(
            kind,
            IntegerAtomType::Byte
                | IntegerAtomType::ShortInt
                | IntegerAtomType::Int
                | IntegerAtomType::LongInt
        ),
        DataType::Enum(e) => e.base_type.as_deref().map_or(true, is_two_state_base),
        _ => false,
    }
}

fn expr_has_xz_literal(e: &crate::ast::expr::Expression) -> bool {
    use crate::ast::expr::{ExprKind, NumberLiteral};
    match &e.kind {
        ExprKind::Number(b) => {
            match &**b {
                NumberLiteral::Integer { value, .. } => value
                    .chars()
                    .any(|c| matches!(c, 'x' | 'X' | 'z' | 'Z' | '?')),
                NumberLiteral::UnbasedUnsized(c) => matches!(*c, 'x' | 'X' | 'z' | 'Z'),
                _ => false,
            }
        }
        ExprKind::Unary { operand, .. } => expr_has_xz_literal(operand),
        ExprKind::Binary { left, right, .. } => {
            expr_has_xz_literal(left) || expr_has_xz_literal(right)
        }
        ExprKind::Paren(inner) => expr_has_xz_literal(inner),
        ExprKind::Concatenation(items) => items.iter().any(expr_has_xz_literal),
        ExprKind::Replication(bx_replication) => {let (count, exprs) = (&bx_replication.count, &bx_replication.exprs);
            expr_has_xz_literal(count) || exprs.iter().any(expr_has_xz_literal)
        }
        _ => false,
    }
}
