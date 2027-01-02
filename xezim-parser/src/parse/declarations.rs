//! Declaration parsing (IEEE 1800-2017 §A.2)

use super::{Parser, compact_syntax_list};
use crate::ast::Identifier;
use crate::ast::decl::*;
use crate::ast::expr::NamedArgData;
use crate::ast::stmt::VarDeclarator;
use crate::ast::types::*;
use crate::lexer::token::TokenKind;

impl<'a> Parser<'a> {
    pub(super) fn parse_parameter_port_list(&mut self) -> Vec<ParameterDeclaration> {
        let mut params = Vec::new();
        if self.eat(TokenKind::Hash).is_none() {
            return params;
        }
        if self.eat(TokenKind::LParen).is_none() {
            return params;
        }
        loop {
            if self.at(TokenKind::RParen) || self.at(TokenKind::Eof) {
                break;
            }
            // §A.1.3: without `parameter`/`localparam` an entry is a bare
            // `name = value` or starts with a data type; a range or signing
            // alone is an implicit type, which needs the keyword.
            if crate::strict_checks()
                && matches!(
                    self.current_kind(),
                    TokenKind::LBracket | TokenKind::KwSigned | TokenKind::KwUnsigned
                )
            {
                self.error(
                    "a parameter port declaration with only a range or signing needs the \
                     `parameter` or `localparam` keyword (IEEE 1800-2017 §6.20.1, A.1.3)",
                );
            }
            params.push(self.parse_parameter_declaration());
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::RParen);
        params
    }

    pub(super) fn parse_parameter_declaration(&mut self) -> ParameterDeclaration {
        let start = self.current_span().start;
        let local = match self.current_kind() {
            TokenKind::KwParameter => {
                self.bump();
                false
            }
            TokenKind::KwLocalparam => {
                self.bump();
                true
            }
            _ => false,
        };
        if self.at(TokenKind::KwType) {
            self.bump();
            let mut assignments = Vec::new();
            // §6.20.3: a single `parameter type` may declare several comma-
            // separated type assignments — `parameter type A = int, B = X;`.
            loop {
                let astart = self.current_span().start;
                let name = self.parse_identifier();
                // IEEE 1800-2023 §6.20.2.1: `type T extends Base` constrains the
                // type argument to a class derived from `Base`. Gated on
                // --sv2023; in 2017 mode an `extends` here is a parse error.
                let extends = if crate::is_sv2023() && self.eat(TokenKind::KwExtends).is_some() {
                    Some(self.parse_identifier())
                } else {
                    None
                };
                let init = if self.eat(TokenKind::Assign).is_some() {
                    Some(self.parse_data_type())
                } else {
                    None
                };
                assignments.push(TypeParamAssignment {
                    name,
                    extends,
                    init,
                    span: self.span_from(astart),
                });
                // A comma followed by a new parameter/localparam/type keyword
                // OR a data-type keyword ends this `type` declaration — e.g.
                // `#(type TYPE = int, string FIELD = "x")` (UVM uvm_utils): the
                // `string` begins a new typed value parameter, not another type
                // assignment. A comma followed by a bare identifier stays a
                // type-assignment continuation (`type A = int, B = bit`).
                // A user type followed by a name starts a value parameter too:
                // `#(type T = int, T V = 0)`.
                if self.at(TokenKind::Comma)
                    && !self.comma_starts_user_typed_parameter()
                    && !matches!(
                        self.peek_kind(),
                        TokenKind::KwParameter
                            | TokenKind::KwLocalparam
                            | TokenKind::KwType
                            | TokenKind::KwBit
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
                    )
                {
                    self.bump();
                } else {
                    break;
                }
            }
            return ParameterDeclaration {
                local,
                specparam: false,
                kind: ParameterKind::Type { assignments },
                span: self.span_from(start),
            };
        }
        // Check if there's an explicit data type keyword or just an implicit type
        // "parameter integer X = ..." has explicit type
        // "parameter WIDTH = ..." has implicit type (identifier followed by =)
        // "parameter [7:0] X = ..." has implicit type with range
        let data_type = if self.is_data_type_keyword() {
            self.parse_data_type()
        } else if self.looks_like_parameter_type_reference() {
            self.parse_data_type()
        } else if self.at(TokenKind::LBracket) {
            // Implicit type with packed dimensions
            let dimensions = self.parse_packed_dimensions();
            DataType::Implicit {
                signing: None,
                dimensions,
                span: self.span_from(start),
            }
        } else {
            // No explicit type - implicit
            DataType::Implicit {
                signing: None,
                dimensions: Vec::new(),
                span: self.span_from(start),
            }
        };
        let mut assignments = Vec::new();
        loop {
            let astart = self.current_span().start;
            let name = self.parse_identifier();
            let dimensions = self.parse_unpacked_dimensions();
            let init = if self.eat(TokenKind::Assign).is_some() {
                // §A.2.4: a constant parameter initializer may be a
                // `constant_mintypmax_expression` (`localparam int P = 1:2:3;`),
                // with `+mindelays/+typdelays/+maxdelays` selecting the element.
                let first = self.parse_ctor_initializer(!dimensions.is_empty());
                Some(self.parse_mintypmax_rest(first))
            } else {
                None
            };
            assignments.push(ParamAssignment {
                decl: crate::ast::binding::Bound::UNSET,
                name,
                dimensions,
                init,
                span: self.span_from(astart),
            });
            // Don't consume comma if next token after comma starts a NEW
            // parameter declaration rather than another same-type assignment:
            //  - `parameter`/`localparam` keyword, or
            //  - an explicit data-type keyword (`#(int N, int P)` — each is its
            //    own typed param; `#(int A, B)` keeps B as a same-type assign
            //    because B is a bare identifier, handled by the default path).
            if self.at(TokenKind::Comma) {
                let next = self.peek_kind();
                if next == TokenKind::KwParameter
                    || next == TokenKind::KwLocalparam
                    || next == TokenKind::KwType
                    || matches!(
                        next,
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
                    )
                {
                    break;
                }
                if self.comma_starts_user_typed_parameter() {
                    break;
                }
                self.bump(); // consume comma
            } else {
                break;
            }
        }
        ParameterDeclaration {
            local,
            specparam: false,
            kind: ParameterKind::Data {
                data_type,
                assignments,
            },
            span: self.span_from(start),
        }
    }

    /// §A.1.3: whether the comma at the cursor is followed by a parameter of a
    /// user-defined type (`T V`, `pkg::t V`, `c#(8) V`, `T [3:0] V`) and not by
    /// another assignment of the declaration being read (`B`, `B = 1`,
    /// `B [2] = ...`).
    fn comma_starts_user_typed_parameter(&self) -> bool {
        let is_name = |k| matches!(k, TokenKind::Identifier | TokenKind::EscapedIdentifier);
        if !is_name(self.peek_kind()) {
            return false;
        }
        let mut n = 2;
        while self.peek_kind_n(n) == TokenKind::LBracket {
            let mut depth = 0usize;
            loop {
                match self.peek_kind_n(n) {
                    TokenKind::LBracket => depth += 1,
                    TokenKind::RBracket => depth -= 1,
                    TokenKind::Eof => return false,
                    _ => {}
                }
                n += 1;
                if depth == 0 {
                    break;
                }
            }
        }
        is_name(self.peek_kind_n(n))
            || (n == 2 && matches!(self.peek_kind_n(n), TokenKind::DoubleColon | TokenKind::Hash))
    }

    fn looks_like_parameter_type_reference(&self) -> bool {
        matches!(
            self.current_kind(),
            TokenKind::Identifier | TokenKind::EscapedIdentifier
        ) && matches!(
            self.peek_kind(),
            TokenKind::Identifier
                | TokenKind::EscapedIdentifier
                | TokenKind::DoubleColon
                | TokenKind::Hash
                | TokenKind::LBracket
        )
    }

    pub(super) fn parse_parameter_decl_stmt(&mut self) -> ParameterDeclaration {
        let decl = self.parse_parameter_declaration();
        self.expect(TokenKind::Semicolon);
        decl
    }

    fn peek_indexed_iface_typedef(&self) -> bool {
        let mut p = self.pos;
        if !matches!(
            self.tokens.get(p).map(|t| t.kind),
            Some(TokenKind::Identifier | TokenKind::EscapedIdentifier)
        ) {
            return false;
        }
        p += 1;
        if self.tokens.get(p).map(|t| t.kind) != Some(TokenKind::LBracket) {
            return false;
        }
        while self.tokens.get(p).map(|t| t.kind) == Some(TokenKind::LBracket) {
            p += 1;
            let mut depth = 1usize;
            while depth > 0 {
                match self.tokens.get(p).map(|t| t.kind) {
                    None | Some(TokenKind::Eof) => return false,
                    Some(TokenKind::LBracket) => depth += 1,
                    Some(TokenKind::RBracket) => depth -= 1,
                    Some(TokenKind::Colon) if depth == 1 => return false,
                    _ => {}
                }
                p += 1;
            }
        }
        self.tokens.get(p).map(|t| t.kind) == Some(TokenKind::Dot)
            && matches!(
                self.tokens.get(p + 1).map(|t| t.kind),
                Some(TokenKind::Identifier | TokenKind::EscapedIdentifier)
            )
    }

    pub(super) fn parse_typedef_declaration(&mut self) -> TypedefDeclaration {
        let start = self.current_span().start;
        self.expect(TokenKind::KwTypedef);
        // §8.26.4 (p.212): a forward typedef for an interface class uses the
        // `typedef interface class Name;` form (not bare `typedef class`).
        if self.at(TokenKind::KwInterface) && self.peek_kind() == TokenKind::KwClass {
            self.bump(); // interface
            self.bump(); // class
            let name = self.parse_identifier();
            self.expect(TokenKind::Semicolon);
            return TypedefDeclaration {
                data_type: DataType::Void(self.span_from(start)),
                name,
                dimensions: Vec::new(),
                span: self.span_from(start),
                forward: false,
                forward_kind: ForwardTypedefKind::InterfaceClass,
                iface_selects: Vec::new(),
                visibility: None,
                decl: Default::default(),
            };
        }
        if self.eat(TokenKind::KwClass).is_some() {
            let name = self.parse_identifier();
            self.expect(TokenKind::Semicolon);
            return TypedefDeclaration {
                data_type: DataType::Void(self.span_from(start)), // Placeholder for forward class
                name,
                dimensions: Vec::new(),
                span: self.span_from(start),
                forward: false, // forward CLASS — resolved via a class decl, not checked here
                forward_kind: ForwardTypedefKind::Class,
                iface_selects: Vec::new(),
                visibility: None,
                decl: Default::default(),
            };
        }
        // §6.18: KEYWORD-qualified forward form — `typedef struct T;`,
        // `typedef union T;`, `typedef enum T;`. Falling through to
        // parse_data_type read `struct` and found no body, registering a
        // bodyless width-0 type under T that CLOBBERED the real definition
        // when the item was re-processed. Only the exact keyword-ident-semi
        // shape is taken; `typedef struct {...} T;` still parses normally.
        if matches!(
            self.current_kind(),
            TokenKind::KwStruct | TokenKind::KwUnion | TokenKind::KwEnum
        ) && matches!(
            self.peek_kind(),
            TokenKind::Identifier | TokenKind::EscapedIdentifier
        ) && self
            .tokens
            .get(self.pos + 2)
            .is_some_and(|t| t.kind == TokenKind::Semicolon)
        {
            let kw = self.current_kind();
            self.bump(); // the struct/union/enum keyword
            let name = self.parse_identifier();
            self.expect(TokenKind::Semicolon);
            let forward_kind = match kw {
                TokenKind::KwEnum => ForwardTypedefKind::Enum,
                TokenKind::KwStruct => ForwardTypedefKind::Struct,
                TokenKind::KwUnion => ForwardTypedefKind::Union,
                _ => unreachable!(),
            };
            return TypedefDeclaration {
                data_type: DataType::Void(self.span_from(start)),
                name,
                dimensions: Vec::new(),
                span: self.span_from(start),
                forward: true,
                forward_kind,
                iface_selects: Vec::new(),
                visibility: None,
                decl: Default::default(),
            };
        }
        // IEEE 1800-2017 §6.18: bare forward type declaration `typedef name;`
        // (no type body) — promises a later full typedef. Multiple are legal.
        if (self.at(TokenKind::Identifier) || self.at(TokenKind::EscapedIdentifier))
            && self.peek_kind() == TokenKind::Semicolon
        {
            let name = self.parse_identifier();
            self.expect(TokenKind::Semicolon);
            return TypedefDeclaration {
                data_type: DataType::Void(self.span_from(start)),
                name,
                dimensions: Vec::new(),
                span: self.span_from(start),
                forward: true,
                forward_kind: ForwardTypedefKind::Bare,
                iface_selects: Vec::new(),
                visibility: None,
                decl: Default::default(),
            };
        }
        // §6.18: indexed interface-based typedef `typedef p[0].data_t my_t;`
        if self.peek_indexed_iface_typedef() {
            let port_id = self.parse_identifier();
            let mut iface_selects = Vec::new();
            while self.eat(TokenKind::LBracket).is_some() {
                iface_selects.push(self.parse_expression());
                self.expect(TokenKind::RBracket);
            }
            self.expect(TokenKind::Dot);
            let member_ty = self.parse_identifier();
            let data_type = DataType::Interface {
                name: Box::new(port_id),
                modport: Some(Box::new(member_ty)),
                type_args: Vec::new(),
                span: self.span_from(start),
            };
            let name = self.parse_identifier();
            let dimensions = self.parse_unpacked_dimensions();
            self.expect(TokenKind::Semicolon);
            return TypedefDeclaration {
                data_type,
                name,
                dimensions,
                span: self.span_from(start),
                forward: false,
                forward_kind: ForwardTypedefKind::None,
                iface_selects,
                visibility: None,
                decl: Default::default(),
            };
        }
        let data_type = self.parse_data_type();
        let name = self.parse_identifier();
        let dimensions = self.parse_unpacked_dimensions();
        self.expect(TokenKind::Semicolon);
        TypedefDeclaration {
            data_type,
            name,
            dimensions,
            span: self.span_from(start),
            forward: false,
            forward_kind: ForwardTypedefKind::None,
            iface_selects: Vec::new(),
            visibility: None,
            decl: Default::default(),
        }
    }

    pub(super) fn parse_import_declaration(&mut self) -> ImportDeclaration {
        let start = self.current_span().start;
        self.expect(TokenKind::KwImport);
        let mut items = Vec::new();
        loop {
            let item_start = self.current_span().start;
            let package = self.parse_identifier();
            self.expect(TokenKind::DoubleColon);
            let item = if self.eat(TokenKind::Star).is_some() {
                None
            } else {
                Some(self.parse_identifier())
            };
            items.push(ImportItem {
                package,
                item,
                span: self.span_from(item_start),
            });
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::Semicolon);
        ImportDeclaration {
            items,
            span: self.span_from(start),
        }
    }

    pub(super) fn parse_dpi_import(&mut self) -> DPIImport {
        let start = self.current_span().start;
        self.expect(TokenKind::KwImport);
        self.expect(TokenKind::StringLiteral); // "DPI-C" etc
        let property = match self.current_kind() {
            TokenKind::KwContext => {
                self.bump();
                Some(DPIProperty::Context)
            }
            TokenKind::KwPure => {
                self.bump();
                Some(DPIProperty::Pure)
            }
            _ => None,
        };
        // optional [c_identifier =]
        let mut c_name = None;
        if self.at(TokenKind::Identifier) && self.peek_kind() == TokenKind::Assign {
            c_name = Some(self.parse_identifier().name);
            self.expect(TokenKind::Assign);
        }
        let proto = if self.at(TokenKind::KwFunction) {
            DPIProto::Function(self.parse_function_prototype())
        } else {
            DPIProto::Task(self.parse_task_prototype())
        };
        DPIImport {
            property,
            c_name,
            proto,
            span: self.span_from(start),
        }
    }

    pub(super) fn parse_dpi_export(&mut self) -> DPIExport {
        let start = self.current_span().start;
        self.expect(TokenKind::KwExport);
        self.expect(TokenKind::StringLiteral);
        let mut c_name = None;
        if self.at(TokenKind::Identifier) && self.peek_kind() == TokenKind::Assign {
            c_name = Some(self.parse_identifier().name);
            self.expect(TokenKind::Assign);
        }
        let proto = if self.at(TokenKind::KwFunction) {
            DPIProto::Function(self.parse_function_prototype())
        } else {
            DPIProto::Task(self.parse_task_prototype())
        };
        DPIExport {
            c_name,
            proto,
            span: self.span_from(start),
        }
    }

    pub(super) fn parse_timeunits_declaration(&mut self) -> TimeunitsDeclaration {
        let start = self.current_span().start;
        let mut unit = None;
        let mut precision = None;
        if self.eat(TokenKind::KwTimeunit).is_some() {
            let tok = self.bump();
            unit = Some(self.token_text(tok).into_owned());
            if self.eat(TokenKind::Slash).is_some() {
                let tok = self.bump();
                precision = Some(self.token_text(tok).into_owned());
            }
        } else if self.eat(TokenKind::KwTimeprecision).is_some() {
            let tok = self.bump();
            precision = Some(self.token_text(tok).into_owned());
        }
        self.expect(TokenKind::Semicolon);
        TimeunitsDeclaration {
            unit,
            precision,
            span: self.span_from(start),
        }
    }

    pub(super) fn parse_data_declaration(&mut self) -> DataDeclaration {
        let start = self.current_span().start;
        let const_kw = self.eat(TokenKind::KwConst).is_some();
        let var_kw = self.eat(TokenKind::KwVar).is_some();
        let lifetime = self.parse_optional_lifetime();
        let data_type = self.parse_var_data_type(var_kw, start);
        let declarators = self.parse_var_declarator_list();
        self.expect(TokenKind::Semicolon);
        DataDeclaration {
            net_type: None,
            const_kw,
            var_kw,
            lifetime,
            data_type,
            declarators,
            span: self.span_from(start),
        }
    }

    /// §6.8: after `var`, a name followed only by unpacked dimensions
    /// and a declaration delimiter is a declarator of implicit logic.
    pub(super) fn parse_var_data_type(&mut self, var_kw: bool, start: u32) -> DataType {
        if var_kw
            && matches!(
                self.current_kind(),
                TokenKind::Identifier | TokenKind::EscapedIdentifier
            )
            && (matches!(
                self.peek_kind(),
                TokenKind::Semicolon | TokenKind::Comma | TokenKind::Assign
            ) || (self.peek_kind() == TokenKind::LBracket && !self.dims_then_identifier(1)))
        {
            DataType::Implicit {
                signing: None,
                dimensions: Vec::new(),
                span: self.span_from(start),
            }
        } else {
            self.parse_data_type()
        }
    }

    pub(super) fn parse_var_declarator_list(&mut self) -> Vec<VarDeclarator> {
        let mut decls = Vec::new();
        loop {
            let start = self.current_span().start;
            let name = self.parse_identifier();
            let dimensions = self.parse_unpacked_dimensions();
            let init = if self.eat(TokenKind::Assign).is_some() {
                // An unpacked declarator (queue/array) is an element list —
                // never a value concatenation — so unsized members inside it
                // must not warn.
                Some(self.parse_ctor_initializer(!dimensions.is_empty()))
            } else {
                None
            };
            decls.push(VarDeclarator {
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

    pub(super) fn parse_function_declaration(&mut self) -> FunctionDeclaration {
        let start = self.current_span().start;
        let _virt = self.eat(TokenKind::KwVirtual).is_some();
        self.expect(TokenKind::KwFunction);
        let specifier = self.parse_optional_method_specifier();
        let lifetime = self.parse_optional_lifetime();
        let return_type = self.parse_function_return_type(start);
        // Name can be 'new', a regular identifier, or class::method
        let name = self.parse_method_name();
        let (mut ports, default_args_pos) = if name.name.name == "new" {
            self.parse_constructor_ports()
        } else {
            (self.parse_function_ports(), None)
        };
        let default_args_pos = default_args_pos
            .and_then(|p| u16::try_from(p + 1).ok())
            .and_then(std::num::NonZeroU16::new);
        let ansi_ports = ports.len();
        self.expect(TokenKind::Semicolon);
        let mut items = Vec::new();
        let mut strict_body_ports = Vec::new();
        // §11.13: a subroutine is a let scope; its ports hide outer lets.
        self.push_let_scope();
        for p in &ports {
            self.hide_let_name(&p.name.name);
        }
        // §13.3/§13.4: declaration clones share this body, including package
        // and generic-class uses that need no instance rewrite.
        crate::ast::cache::without_scope_caches(|| {
            while !self.at(TokenKind::KwEndfunction) && !self.at(TokenKind::Eof) {
                if matches!(
                    self.current_kind(),
                    TokenKind::KwInput | TokenKind::KwOutput | TokenKind::KwInout | TokenKind::KwRef
                ) {
                    // §13.4.2 non-ANSI body ports fill `ports` for arg binding
                    // (ANSI functions already have a non-empty `ports` here).
                    let n0 = ports.len();
                    self.parse_tf_body_ports(&mut ports, &mut strict_body_ports);
                    for i in n0..ports.len() {
                        let n = ports[i].name.name.clone();
                        self.hide_let_name(&n);
                    }
                } else {
                    self.parse_block_item(&mut items);
                }
            }
        });
        self.pop_let_scope();
        self.expect(TokenKind::KwEndfunction);
        let endlabel = self.parse_end_label_checked(&name.name.name);
        self.check_tf_body_redeclarations(&ports, ansi_ports, &mut items);
        Self::merge_nonansi_port_types(&mut ports, &mut items);
        // §8.7: a class constructor takes its arguments in a port list only;
        // its body has no tf_item_declaration.
        if crate::strict_checks() && name.name.name == "new" && ports.len() > ansi_ports {
            self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                "a class constructor cannot declare ports in its body (IEEE 1800-2017 §8.7)",
                ports[ansi_ports].span,
            ));
        }
        let items = compact_syntax_list(items);
        FunctionDeclaration {
            lifetime,
            specifier,
            return_type,
            name,
            ports,
            items: items.into(),
            endlabel,
            strict_body_ports,
            default_args_pos,
            decl: Default::default(),
            span: self.span_from(start),
        }
    }

    /// IEEE 1800-2023 §8.17: parse a `new(...)` formal list, allowing `default`
    /// standalone or mixed with explicit formals (e.g. `(int size, default)`).
    pub(super) fn parse_constructor_ports(&mut self) -> (Vec<FunctionPort>, Option<usize>) {
        self.parse_function_ports_inner(true)
    }

    /// Parse a NON-ANSI task/function body port declaration
    /// (`input integer x, y;` / `input [6:0] a;`) into full `FunctionPort`s so
    /// call-argument binding works. Previously only the names were captured
    /// (into strict_body_ports) and `ports` stayed empty, so a non-ANSI
    /// function's arguments never bound (returned X). Also records names for
    /// the strict-check pass. Handles one or more comma-separated declarators
    /// sharing the leading direction+type.
    pub(super) fn parse_tf_body_ports(
        &mut self,
        ports: &mut Vec<FunctionPort>,
        _strict: &mut Vec<Identifier>,
    ) {
        let start = self.current_span().start;
        let direction = self
            .parse_optional_direction()
            .unwrap_or(PortDirection::Input);
        let var_kw = self.eat(TokenKind::KwVar).is_some();
        // Optional shared data type (implicit 1-bit when omitted, e.g. `input x;`).
        // §13.4, A.2.7: a tf_port_declaration takes a data_type_or_implicit,
        // and a user-defined type may carry packed dimensions (A.2.2.1:
        // `type_identifier { packed_dimension }`), so `input s_t [1:0] in;`
        // names the type `s_t`. Look past the bracket groups as a module's
        // non-ANSI port declaration does: an identifier there is the port
        // name; `input x [3:0];` is a port `x` with an unpacked dimension.
        // Taking `s_t` as the port left `in;` behind as an expression
        // statement, so the body's next declaration was reported as
        // following a statement (§9.3.1).
        let data_type = if self.is_data_type_keyword() || self.at(TokenKind::KwVoid) {
            self.parse_data_type()
        } else if matches!(self.current().kind, TokenKind::Identifier | TokenKind::EscapedIdentifier)
            && (matches!(
                self.peek_kind(),
                TokenKind::Identifier
                    | TokenKind::EscapedIdentifier
                    | TokenKind::Hash
                    | TokenKind::DoubleColon
            ) || (self.peek_kind() == TokenKind::LBracket && self.dims_then_identifier(1)))
        {
            self.parse_data_type()
        } else if self.at(TokenKind::LBracket) {
            let dims = self.parse_packed_dimensions();
            DataType::Implicit {
                signing: None,
                dimensions: dims,
                span: self.span_from(start),
            }
        } else {
            DataType::Implicit {
                signing: None,
                dimensions: Vec::new(),
                span: self.span_from(start),
            }
        };
        // One or more declarators sharing that direction+type.
        loop {
            if !self.at(TokenKind::Identifier) && !self.at(TokenKind::EscapedIdentifier) {
                break;
            }
            let name = self.parse_identifier();
            let dimensions = self.parse_unpacked_dimensions();
            let default = if self.eat(TokenKind::Assign).is_some() {
                Some(Box::new(self.parse_expression()))
            } else {
                None
            };
            ports.push(FunctionPort {
                direction,
                var_kw,
                data_type: data_type.clone(),
                name,
                dimensions,
                default,
                span: self.span_from(start),
            });
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        self.eat(TokenKind::Semicolon);
    }

    pub(super) fn parse_task_declaration(&mut self) -> TaskDeclaration {
        let start = self.current_span().start;
        let _virt = self.eat(TokenKind::KwVirtual).is_some();
        self.expect(TokenKind::KwTask);
        let specifier = self.parse_optional_method_specifier();
        let lifetime = self.parse_optional_lifetime();
        // Name can be 'new', a regular identifier, or class::method
        let mut name = self.parse_method_name();
        // §25.7: `task port.name` defines a task for the interface connected
        // to the module's interface port `port`.
        let interface_port = if name.scopes.is_empty() && self.at(TokenKind::Dot) {
            self.bump();
            let method = self.parse_identifier();
            Some(std::mem::replace(&mut name.name, method))
        } else {
            None
        };
        let mut ports = self.parse_function_ports();
        let ansi_ports = ports.len();
        self.expect(TokenKind::Semicolon);
        let mut items = Vec::new();
        let mut strict_body_ports = Vec::new();
        // §11.13: a subroutine is a let scope; its ports hide outer lets.
        self.push_let_scope();
        for p in &ports {
            self.hide_let_name(&p.name.name);
        }
        // §13.3/§13.4: declaration clones share this body, including package
        // and generic-class uses that need no instance rewrite.
        crate::ast::cache::without_scope_caches(|| {
            while !self.at(TokenKind::KwEndtask) && !self.at(TokenKind::Eof) {
                if matches!(
                    self.current_kind(),
                    TokenKind::KwInput | TokenKind::KwOutput | TokenKind::KwInout | TokenKind::KwRef
                ) {
                    let n0 = ports.len();
                    self.parse_tf_body_ports(&mut ports, &mut strict_body_ports);
                    for i in n0..ports.len() {
                        let n = ports[i].name.name.clone();
                        self.hide_let_name(&n);
                    }
                } else {
                    self.parse_block_item(&mut items);
                }
            }
        });
        self.pop_let_scope();
        self.expect(TokenKind::KwEndtask);
        let endlabel = self.parse_end_label();
        self.check_tf_body_redeclarations(&ports, ansi_ports, &mut items);
        Self::merge_nonansi_port_types(&mut ports, &mut items);
        let items = compact_syntax_list(items);
        TaskDeclaration {
            lifetime,
            specifier,
            name,
            ports,
            items: items.into(),
            endlabel,
            strict_body_ports,
            interface_port,
            prototype: false,
            forkjoin: false,
            decl: Default::default(),
            span: self.span_from(start),
        }
    }

    /// §23.2.2.1 / §13.3: in a subroutine body, a non-ANSI port declaration may
    /// be completed by ONE later variable declaration of the same name. A
    /// second variable declaration, or a port declaration that follows a
    /// variable declaration of the name, declares it again. (Two port
    /// declarations of one name are reported by the strict-check pass.) The
    /// first `ansi_ports` ports are declared in the header with their types.
    fn check_tf_body_redeclarations(
        &mut self,
        ports: &[FunctionPort],
        ansi_ports: usize,
        items: &mut Vec<super::super::ast::stmt::Statement>,
    ) {
        if crate::strict_checks() || crate::RELAX_DUPLICATE_DECLS.get() {
            self.redeclarations(ports, ansi_ports, items, "subroutine");
        }
    }

    /// `XEZIM_RELAX_DUPLICATE_DECLS`: a repeated name in a `begin ... end` or
    /// `fork ... join` block's declarations is ignored with a warning. Without
    /// it a block is not checked.
    pub(super) fn check_block_redeclarations(
        &mut self,
        items: &mut Vec<super::super::ast::stmt::Statement>,
    ) {
        if crate::strict_checks() || crate::RELAX_DUPLICATE_DECLS.get() {
            self.redeclarations(&[], 0, items, "block");
        }
    }

    /// §3.13: a name already declared in a subroutine's or block's
    /// declarations may not be declared again. An error; with
    /// `XEZIM_RELAX_DUPLICATE_DECLS` a warning, and the second variable
    /// declaration is dropped so the first's type and initializer stay (a
    /// port declared after the variable is kept).
    fn redeclarations(
        &mut self,
        ports: &[FunctionPort],
        ansi_ports: usize,
        items: &mut Vec<super::super::ast::stmt::Statement>,
        scope: &str,
    ) {
        use super::super::ast::stmt::StatementKind;
        let relax = crate::RELAX_DUPLICATE_DECLS.get();
        let (ansi_ports, body_ports) = ports.split_at(ansi_ports);
        // (name, span start, statement and declarator index of a variable)
        let mut decls: Vec<(&Identifier, Option<(usize, usize)>)> =
            body_ports.iter().map(|p| (&p.name, None)).collect();
        for (si, it) in items.iter().enumerate() {
            if let StatementKind::VarDecl { declarators, .. }
            | StatementKind::ParamDecl { declarators, .. } = &it.kind
            {
                decls.extend(
                    declarators
                        .iter()
                        .enumerate()
                        .map(|(di, d)| (&d.name, Some((si, di)))),
                );
            }
        }
        decls.sort_by_key(|(id, _)| id.span.start);
        // name -> variable declarations seen so far
        let mut vars: std::collections::HashMap<&str, u32> =
            ansi_ports.iter().map(|p| (p.name.name.as_str(), 1)).collect();
        let mut diags = Vec::new();
        let mut dropped: Vec<(usize, usize)> = Vec::new();
        for (id, var) in decls {
            let n = vars.entry(id.name.as_str()).or_default();
            let redeclared = match var {
                None => *n > 0,
                Some(_) => {
                    *n += 1;
                    *n > 1
                }
            };
            if !redeclared {
                continue;
            }
            diags.push(if relax {
                if let Some(at) = var {
                    dropped.push(at);
                }
                crate::diagnostics::Diagnostic::warning(
                    format!(
                        "'{}' is already declared in this {scope}; the second declaration is \
                         ignored (IEEE 1800-2023 §3.13, XEZIM_RELAX_DUPLICATE_DECLS)",
                        id.name
                    ),
                    id.span,
                )
            } else {
                crate::diagnostics::Diagnostic::error(
                    format!(
                        "'{}' is already declared in this {scope} (IEEE 1800-2023 §3.13)",
                        id.name
                    ),
                    id.span,
                )
            });
        }
        self.diagnostics.extend(diags);
        if dropped.is_empty() {
            return;
        }
        let mut si = 0;
        items.retain_mut(|it| {
            let here = si;
            si += 1;
            let (StatementKind::VarDecl { declarators, .. }
            | StatementKind::ParamDecl { declarators, .. }) = &mut it.kind
            else {
                return true;
            };
            let mut di = 0;
            declarators.retain(|_| {
                di += 1;
                !dropped.contains(&(here, di - 1))
            });
            !declarators.is_empty()
        });
    }

    /// §13.3: the non-ANSI style may declare a port's DIRECTION and its DATA
    /// TYPE as two separate body items (`input x;  int x;`). The second line
    /// parses as an ordinary variable declaration; left there it became a
    /// LOCAL that shadowed the 1-bit implicit port. Merge such a declaration's
    /// type into the matching implicit-typed port and drop the statement.
    /// Only single-declarator, no-initializer declarations whose name matches
    /// an IMPLICIT-typed port are merged (a ranged port only by a ranged
    /// vector declaration) — anything else really is a local.
    pub(super) fn merge_nonansi_port_types(
        ports: &mut [FunctionPort],
        items: &mut Vec<super::super::ast::stmt::Statement>,
    ) {
        use super::super::ast::stmt::StatementKind;
        items.retain(|it| {
            let StatementKind::VarDecl {
                data_type,
                lifetime: None,
                declarators,
            } = &it.kind
            else {
                return true;
            };
            if declarators.len() != 1 {
                return true;
            }
            let d = &declarators[0];
            if d.init.is_some() || !d.dimensions.is_empty() {
                return true;
            }
            let Some(port) = ports.iter_mut().find(|p| {
                p.name.name == d.name.name && matches!(&p.data_type, DataType::Implicit { .. })
            }) else {
                return true;
            };
            match (&port.data_type, data_type) {
                (DataType::Implicit { dimensions, .. }, _) if dimensions.is_empty() => {}
                // `input [3:0] x; reg [3:0] x;` — the vector declaration
                // restates the port's range (§23.2.2.1).
                (_, DataType::IntegerVector { dimensions, .. }) if !dimensions.is_empty() => {}
                _ => return true,
            }
            port.data_type = data_type.clone();
            false
        });
    }

    /// Parse a method name: handles 'new', regular identifiers, and class_scope::name.
    /// At `function`'s type-or-name position, sitting on `ident :: ident`: is
    /// that scoped name the METHOD NAME rather than a scoped return type?
    ///
    /// §13.4 lets an out-of-class definition omit the return type
    /// (`function my_class::set_default();` returns a 1-bit logic). The caller
    /// otherwise sees the `::`, assumes `pkg::type_t name(...)`, and consumes
    /// the whole thing as a return type — then finds `(` where the name should
    /// be and reports "expected identifier, found LParen".
    ///
    /// A port list or `;` right after the second identifier means nothing is
    /// left to be the name, so the scoped name IS the name. When a real return
    /// type is present the next token is that name instead
    /// (`function pkg::t_e cls::m();`), and this stays false.
    fn scoped_name_is_the_method_name(&self) -> bool {
        // `a::b(`, and a longer chain `a::b::c(` (a nested class, §8.23).
        let mut n = 1;
        while self.peek_kind_n(n) == TokenKind::DoubleColon
            && matches!(
                self.peek_kind_n(n + 1),
                TokenKind::Identifier | TokenKind::KwNew
            )
        {
            n += 2;
        }
        n >= 3
            && matches!(
                self.peek_kind_n(n),
                TokenKind::LParen | TokenKind::Semicolon
            )
    }

    pub(super) fn parse_method_name(&mut self) -> TypeName {
        let start = self.current_span().start;
        let mut name = if self.at(TokenKind::KwNew) {
            let tok = self.bump();
            Identifier {
                name: self.token_text(tok).into_owned(),
                span: self.token_span(tok),
            }
        } else {
            self.parse_identifier()
        };
        // §8.24 out-of-block declaration, §8.23 class scope: the scope may
        // name a nested class (`function int outer::inner::m(...)`), so every
        // `::` link is a scope, the last name the method. Only one link was
        // read, and the second `::` was a parse error (#617).
        let mut scopes = Vec::new();
        while self.at(TokenKind::DoubleColon) {
            self.bump();
            let next = if self.at(TokenKind::KwNew) {
                let tok = self.bump();
                Identifier {
                    name: self.token_text(tok).into_owned(),
                    span: self.token_span(tok),
                }
            } else {
                self.parse_identifier()
            };
            scopes.push(crate::ast::types::TypeScope {
                name: std::mem::replace(&mut name, next),
                type_args: Vec::new(),
            });
        }
        TypeName {
            scopes,
            name,
            span: self.span_from(start),
            bound: Default::default(),
        }
    }
    /// The return type of a function declaration or prototype: an explicit
    /// `data_type_or_void`, an implicit type (`[7:0]` alone), or nothing.
    /// IEEE 1800-2023 A.2.2.1: `data_type ::= ... | [ class_scope |
    /// package_scope ] type_identifier { packed_dimension }`, so a
    /// typedef-named return type may carry packed dimensions (`M [1:0]`).
    /// Declarations and prototypes (`extern`, `pure virtual`, DPI imports and
    /// exports) share this, so a return type accepted on a body-ful function
    /// is accepted on its prototype too (#284).
    fn parse_function_return_type(&mut self, start: u32) -> DataType {
        // §25.9: `virtual` at the RETURN-TYPE position can only start a
        // virtual-interface type (`function automatic virtual bus_if #(4).drv
        // get(...)`) — a virtual METHOD's keyword sits BEFORE `function` and
        // was consumed by the caller.
        if self.is_data_type_keyword()
            || self.at(TokenKind::KwVoid)
            || self.at(TokenKind::KwVirtual)
            // §8.23 / §6.20.2.1: `function type(this) foo();` — a `type(...)`
            // return type resolves to the enclosing class name inside
            // `parse_data_type`.
            || (self.at(TokenKind::KwType) && self.peek_kind() == TokenKind::LParen)
            || (self.at(TokenKind::Identifier)
                && (self.peek_kind() == TokenKind::Identifier
                    || (self.peek_kind() == TokenKind::DoubleColon
                        && self.peek_kind_n(2) != TokenKind::KwNew
                        && !self.scoped_name_is_the_method_name())
                    || self.peek_kind() == TokenKind::Hash
                    // `function automatic typedef_t [7:0] name(...)` — packed
                    // dimension on a typedef-named return type.
                    || self.peek_kind() == TokenKind::LBracket))
        {
            self.parse_data_type()
        } else if self.at(TokenKind::LBracket) {
            // `function automatic [PtrW-1:0] name(...)` — implicit type
            // (just packed dimensions, no leading type name).
            let dims = self.parse_packed_dimensions();
            DataType::Implicit {
                signing: None,
                dimensions: dims,
                span: self.span_from(start),
            }
        } else {
            DataType::Implicit {
                signing: None,
                dimensions: Vec::new(),
                span: self.span_from(start),
            }
        }
    }

    /// Parse a function prototype (no body, no endfunction). Used for pure virtual.
    /// Syntax: `function [lifetime] [type] name(ports);`
    pub(super) fn parse_function_prototype(&mut self) -> FunctionDeclaration {
        let start = self.current_span().start;
        let _virt = self.eat(TokenKind::KwVirtual).is_some();
        self.expect(TokenKind::KwFunction);
        let specifier = self.parse_optional_method_specifier();

        let lifetime = self.parse_optional_lifetime();
        let return_type = self.parse_function_return_type(start);
        let name = self.parse_method_name();
        let (ports, default_args_pos) = if name.name.name == "new" {
            let saved = std::mem::replace(&mut self.prototype_ports, true);
            let res = self.parse_constructor_ports();
            self.prototype_ports = saved;
            res
        } else {
            (self.parse_prototype_ports(), None)
        };
        let default_args_pos = default_args_pos
            .and_then(|p| u16::try_from(p + 1).ok())
            .and_then(std::num::NonZeroU16::new);
        self.expect(TokenKind::Semicolon);
        FunctionDeclaration {
            lifetime,
            specifier,
            return_type,
            name,
            ports,
            items: Default::default(),
            endlabel: None,
            strict_body_ports: Vec::new(),
            default_args_pos,
            decl: Default::default(),
            span: self.span_from(start),
        }
    }

    pub(super) fn parse_task_prototype(&mut self) -> TaskDeclaration {
        let start = self.current_span().start;
        self.expect(TokenKind::KwTask);
        let specifier = self.parse_optional_method_specifier();
        let lifetime = self.parse_optional_lifetime();
        let name = self.parse_method_name();
        let ports = self.parse_prototype_ports();
        self.expect(TokenKind::Semicolon);
        TaskDeclaration {
            lifetime,
            specifier,
            name,
            ports,
            items: Default::default(),
            endlabel: None,
            strict_body_ports: Vec::new(),
            interface_port: None,
            prototype: true,
            forkjoin: false,
            decl: Default::default(),
            span: self.span_from(start),
        }
    }

    pub(super) fn parse_param_value(&mut self) -> ParamValue {
        // `.NAME(int'(...))` etc. — a type-keyword followed by `'` (apostrophe
        // tokenized as IntegerLiteral with text "'") is a casting expression,
        // not a type-parameter override. Defer to parse_expression in that case.
        let is_type_cast = (self.is_data_type_keyword() || self.at(TokenKind::KwVoid))
            && self.peek_kind() == TokenKind::IntegerLiteral
            && self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|t| self.token_text(t) == "'");
        if (self.is_data_type_keyword() || self.at(TokenKind::KwVoid)) && !is_type_cast {
            ParamValue::Type(self.parse_data_type())
        } else if self.at(TokenKind::KwVirtual)
            && (self.peek_kind() == TokenKind::KwInterface
                || self.peek_kind() == TokenKind::Identifier)
        {
            // §25.9 / §8.25.1: `virtual <iface_type>` or
            // `virtual interface <iface_type>` as a type-parameter argument
            // (e.g. `C#(virtual my_if)`). Parse as a Type so it binds to a
            // `type` parameter. May carry `#(...)` parameter args.
            ParamValue::Type(self.parse_data_type())
        } else {
            ParamValue::Expr(self.parse_expression())
        }
    }

    pub(super) fn parse_param_args(&mut self) -> Vec<ParamValue> {
        let mut args = Vec::new();
        let _has_hash = self.eat(TokenKind::Hash).is_some();
        // §28.3 gate/primitive delay without parens — `buf #2 b(o,i)`,
        // `ubuf #1.5 u(o,i)`. The old code ate the `#`, found no `(`, and
        // returned EMPTY, leaving the literal in the stream to trip the
        // instance-name parse ("expected identifier, found IntegerLiteral").
        // Accept a single NUMERIC literal as the one positional value; the
        // elaborator already reads a scalar delay out of `inst.params`, so
        // `#2` and `#(2)` converge downstream. Literals only — an identifier
        // delay would be ambiguous against too many neighbors.
        if _has_hash
            && matches!(
                self.current_kind(),
                TokenKind::IntegerLiteral | TokenKind::RealLiteral | TokenKind::TimeLiteral
            )
        {
            args.push(self.parse_param_value());
            return args;
        }
        if self.eat(TokenKind::LParen).is_none() {
            return args;
        }
        // Without the `#` this is a constructor's arguments, which may mix.
        if _has_hash {
            self.check_param_list_form();
        }
        if self.at(TokenKind::RParen) {
            self.bump();
            return args;
        }
        loop {
            if self.at(TokenKind::RParen) || self.at(TokenKind::Eof) {
                break;
            }
            // IEEE 1800-2017 §8.25 — `extends <base>#(.NAME(value), ...)` is
            // the named form of parameter binding. Keep the name as a
            // `NamedArg` (a type value as its `TypeLiteral`), so the value
            // binds to NAME rather than to whichever parameter comes first.
            if self.eat(TokenKind::Dot).is_some() {
                let name = self.parse_identifier();
                self.expect(TokenKind::LParen);
                if self.at(TokenKind::RParen) {
                    // `.NAME()` — empty binding; skip without pushing.
                    self.bump();
                } else {
                    let start = self.current_span().start;
                    let value = match self.parse_param_value() {
                        ParamValue::Expr(e) => e,
                        ParamValue::Type(dt) => crate::ast::expr::Expression::new(
                            crate::ast::expr::ExprKind::TypeLiteral(Box::new(dt)),
                            self.span_from(start),
                        ),
                    };
                    args.push(ParamValue::Expr(crate::ast::expr::Expression::new(
                        crate::ast::expr::ExprKind::NamedArg(Box::new(NamedArgData {
                            name,
                            expr: Some(Box::new(value)),
                        })),
                        self.span_from(start),
                    )));
                    self.expect(TokenKind::RParen);
                }
            } else {
                args.push(self.parse_param_value());
            }
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::RParen);
        args
    }
    /// A prototype's ports (an `extern`, `pure virtual` or DPI import): a
    /// formal may give only its type, `import "DPI-C" function int f(int);`
    /// (A.2.7 footnote 28, #655).
    fn parse_prototype_ports(&mut self) -> Vec<FunctionPort> {
        let saved = std::mem::replace(&mut self.prototype_ports, true);
        let ports = self.parse_function_ports();
        self.prototype_ports = saved;
        ports
    }

    pub(super) fn parse_function_ports(&mut self) -> Vec<FunctionPort> {
        self.parse_function_ports_inner(false).0
    }

    fn parse_function_ports_inner(
        &mut self,
        allow_ctor_default: bool,
    ) -> (Vec<FunctionPort>, Option<usize>) {
        let mut ports = Vec::new();
        let mut default_args_pos: Option<usize> = None;
        let mut just_saw_default = false;
        if self.eat(TokenKind::LParen).is_none() {
            return (ports, None);
        }
        if self.at(TokenKind::RParen) {
            self.bump();
            return (ports, None);
        }
        // §13.5.2: a formal whose direction is omitted takes the direction of
        // the PREVIOUS formal; only the first defaults to input. Defaulting
        // every one to input made `output logic [7:0] r0, r1, r2, r3` declare
        // r1..r3 as INPUTS — their copy-out silently vanished, so a caller saw
        // only the first result of a multi-output helper (an AES MixColumns
        // updated one byte per column and nothing else).
        let mut prev_direction = PortDirection::Input;
        loop {
            if self.at(TokenKind::RParen) || self.at(TokenKind::Eof) {
                break;
            }
            if allow_ctor_default && self.at(TokenKind::KwDefault) {
                let tok = self.bump();
                let span = self.token_span(tok);
                if !crate::is_sv2023() {
                    self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                        "'default' constructor argument forwarding requires SystemVerilog 2023 (IEEE 1800-2023 §8.17)",
                        span,
                    ));
                } else if default_args_pos.is_some() {
                    self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                        "duplicate 'default' in constructor argument list (IEEE 1800-2023 §8.17)",
                        span,
                    ));
                } else {
                    default_args_pos = Some(ports.len());
                }
                prev_direction = PortDirection::Input;
                just_saw_default = true;
                if self.eat(TokenKind::Comma).is_none() {
                    break;
                }
                continue;
            }
            let start = self.current_span().start;
            let mut var_kw = self.eat(TokenKind::KwVar).is_some();
            let _const_kw = self.eat(TokenKind::KwConst).is_some();
            if !var_kw && self.at(TokenKind::KwVar) {
                var_kw = self.eat(TokenKind::KwVar).is_some();
            } // Handle var after const
            let explicit_direction = self.parse_optional_direction();
            let direction = explicit_direction.unwrap_or(prev_direction);
            prev_direction = direction;
            // §13.3: `input var int x` — `var` may follow the direction too.
            if !var_kw && self.at(TokenKind::KwVar) {
                var_kw = self.eat(TokenKind::KwVar).is_some();
            }
            // §13.5 (1800-2023): a formal written with neither a data type
            // nor a direction (`input int a, b`) takes the previous formal's
            // data type; first, or with a direction, it is `logic`. It was left
            // untyped, so `b` was not sized like `a` and an import passed it to
            // C as an svLogic.
            let inherited_type = if just_saw_default {
                just_saw_default = false;
                None
            } else {
                ports
                    .last()
                    .filter(|_| explicit_direction.is_none() && !var_kw)
                    .map(|p: &FunctionPort| p.data_type.clone())
            };

            // Handle `virtual interface <name>` port type (legacy form)
            // and the LRM 1800-2017 §25.9 form `virtual <iface_type>` /
            // `virtual <iface_type>.<modport> <name>` (no `interface`
            // keyword). Both produce a TypeReference for the iface.
            if self.at(TokenKind::KwVirtual)
                && (self.peek_kind() == TokenKind::KwInterface
                    || self.peek_kind() == TokenKind::Identifier)
            {
                self.bump(); // virtual
                if self.at(TokenKind::KwInterface) {
                    self.bump();
                }
                let iface_name = self.parse_identifier();
                // §25.9: the interface may be PARAMETERIZED —
                // `virtual bus_if #(D, A) vif`. Without consuming the
                // `#(...)` here the formal failed to parse entirely (the
                // class-property form already accepted it via
                // `parse_data_type`). The args are consumed and discarded like
                // the modport below: the data type records only the interface,
                // and the binding is resolved by name at elaboration.
                if self.at(TokenKind::Hash) {
                    let _ = self.parse_param_args();
                }
                // Optional `.<modport>` suffix — for now consumed and
                // discarded (the data_type just records the iface).
                if self.at(TokenKind::Dot) {
                    self.bump();
                    let _modport = self.parse_identifier();
                }
                let name = self.parse_identifier();
                let data_type = DataType::TypeReference {
                    name: Box::new(TypeName {
                        scopes: Vec::new(),
                        name: iface_name,
                        span: self.span_from(start),
                        bound: Default::default(),
                    }),
                    dimensions: Vec::new(),
                    type_args: Vec::new(),
                    span: self.span_from(start),
                };
                let dimensions = self.parse_unpacked_dimensions();
                let default = if self.eat(TokenKind::Assign).is_some() {
                    Some(Box::new(self.parse_expression()))
                } else {
                    None
                };
                ports.push(FunctionPort {
                    direction,
                    var_kw,
                    data_type,
                    name,
                    dimensions,
                    default,
                    span: self.span_from(start),
                });
                if self.eat(TokenKind::Comma).is_none() {
                    break;
                }
                continue;
            }

            let data_type = if self.is_data_type_keyword() || self.at(TokenKind::KwVoid) {
                self.parse_data_type()
            } else if self.at(TokenKind::Identifier)
                && self.peek_kind() == TokenKind::LBracket
                && self.peek_kind_n(2) == TokenKind::Dollar
                && self.peek_kind_n(3) == TokenKind::RBracket
            {
                // §6.3/§13.3: inherited-type port — `name [$]` where the type
                // is inherited from the previous port (e.g. the second arg in
                // `function f(string src, dest[$])`). The identifier is the
                // PORT NAME, `[$]` is the unpacked queue dimension, and the
                // data type is Implicit (elaboration copies the previous
                // port's resolved type). Handle the whole port inline to
                // avoid the later `parse_identifier` consuming the `[`.
                let name = self.parse_identifier();
                let dimensions = self.parse_unpacked_dimensions();
                let data_type = inherited_type.unwrap_or_else(|| DataType::Implicit {
                    signing: None,
                    dimensions: Vec::new(),
                    span: self.span_from(start),
                });
                let default = if self.eat(TokenKind::Assign).is_some() {
                    Some(Box::new(self.parse_expression()))
                } else {
                    None
                };
                ports.push(FunctionPort {
                    direction,
                    var_kw,
                    data_type,
                    name,
                    dimensions,
                    default,
                    span: self.span_from(start),
                });
                if self.eat(TokenKind::Comma).is_none() {
                    break;
                }
                continue;
            } else if self.at(TokenKind::Identifier)
                && matches!(
                    self.peek_kind(),
                    TokenKind::Identifier | TokenKind::Hash | TokenKind::DoubleColon
                )
            {
                self.parse_data_type()
            } else if self.at(TokenKind::Identifier) && self.peek_kind() == TokenKind::LBracket {
                // `typedef_t [7:0] port_name` — user-defined type with packed
                // dimensions. Look ahead past the [..] balanced brackets: if
                // the next token after the close-bracket is an identifier
                // (the port name), this is a typedef-with-packed-dims; parse
                // it as a full data type. Otherwise it's the legacy
                // implicit-name-with-unpacked-dims fallback.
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
                                // `u7_t [R-1:0][C-1:0] name`: several packed
                                // dimension groups precede the port name —
                                // keep scanning through consecutive groups.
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
                if matches!(next_after, TokenKind::Identifier) {
                    self.parse_data_type()
                } else {
                    // Implicit-typed port name with UNPACKED dims —
                    // `function parity(input bit_array[3:0])` (ivtest
                    // br1015b): the identifier is the PORT NAME, the
                    // brackets its unpacked dimension. Handle the whole
                    // port inline, mirroring the `name [$]` arm above.
                    let name = self.parse_identifier();
                    let dimensions = self.parse_unpacked_dimensions();
                    let data_type = inherited_type.unwrap_or_else(|| DataType::Implicit {
                        signing: None,
                        dimensions: Vec::new(),
                        span: self.span_from(start),
                    });
                    let default = if self.eat(TokenKind::Assign).is_some() {
                        Some(Box::new(self.parse_expression()))
                    } else {
                        None
                    };
                    ports.push(FunctionPort {
                        direction,
                        var_kw,
                        data_type,
                        name,
                        dimensions,
                        default,
                        span: self.span_from(start),
                    });
                    if self.eat(TokenKind::Comma).is_none() {
                        break;
                    }
                    continue;
                }
            } else if self.at(TokenKind::LBracket) {
                let dims = self.parse_packed_dimensions();
                DataType::Implicit {
                    signing: None,
                    dimensions: dims,
                    span: self.span_from(start),
                }
            } else {
                inherited_type.unwrap_or_else(|| DataType::Implicit {
                    signing: None,
                    dimensions: Vec::new(),
                    span: self.span_from(start),
                })
            };
            // An unnamed formal of a prototype: a placeholder name by position.
            let name = if self.prototype_ports
                && matches!(
                    self.current_kind(),
                    TokenKind::RParen | TokenKind::Comma | TokenKind::LBracket
                )
                && !matches!(data_type, DataType::Implicit { .. })
            {
                Identifier {
                    name: format!("__arg{}", ports.len()),
                    span: self.current_span(),
                }
            } else {
                self.parse_identifier()
            };
            let dimensions = self.parse_unpacked_dimensions();
            let default = if self.eat(TokenKind::Assign).is_some() {
                Some(Box::new(self.parse_expression()))
            } else {
                None
            };
            ports.push(FunctionPort {
                direction,
                var_kw,
                data_type,
                name,
                dimensions,
                default,
                span: self.span_from(start),
            });
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::RParen);
        (compact_syntax_list(ports), default_args_pos)
    }

    pub(super) fn parse_package_item(&mut self) -> Option<PackageItem> {
        match self.current_kind() {
            TokenKind::KwTimeunit | TokenKind::KwTimeprecision => Some(PackageItem::TimeunitsDecl(
                self.parse_timeunits_declaration(),
            )),
            TokenKind::KwParameter => {
                Some(PackageItem::Parameter(self.parse_parameter_decl_stmt()))
            }
            TokenKind::KwLocalparam => {
                Some(PackageItem::Parameter(self.parse_parameter_decl_stmt()))
            }
            TokenKind::KwTypedef => {
                Some(PackageItem::Typedef(Box::new(self.parse_typedef_declaration())))
            }
            TokenKind::KwFunction => {
                Some(PackageItem::Function(Box::new(self.parse_function_declaration())))
            }
            TokenKind::KwTask => Some(PackageItem::Task(Box::new(self.parse_task_declaration()))),
            TokenKind::KwImport => {
                if self.peek_kind() == TokenKind::StringLiteral {
                    Some(PackageItem::DPIImport(Box::new(self.parse_dpi_import())))
                } else {
                    Some(PackageItem::Import(self.parse_import_declaration()))
                }
            }
            TokenKind::KwExport => {
                if self.peek_kind() == TokenKind::StringLiteral {
                    Some(PackageItem::DPIExport(Box::new(self.parse_dpi_export())))
                } else {
                    // §26.6 `export P::*;` / `export P::sym;` / `export *::*;`
                    // — modeled so a wildcard import only re-exposes nested
                    // imports the package actually EXPORTS (and, for
                    // wildcards, references). `*::*` records package "*".
                    let start_sp = self.current_span().start;
                    self.bump(); // export
                    let mut items = Vec::new();
                    loop {
                        let item_start = self.current_span().start;
                        let package = if self.at(TokenKind::Star) {
                            self.bump();
                            Identifier {
                                name: "*".to_string(),
                                span: crate::ast::Span {
                                    start: item_start,
                                    end: item_start,
                                },
                            }
                        } else {
                            self.parse_identifier()
                        };
                        self.expect(TokenKind::DoubleColon);
                        let item = if self.eat(TokenKind::Star).is_some() {
                            None
                        } else {
                            Some(self.parse_identifier())
                        };
                        items.push(ImportItem {
                            package,
                            item,
                            span: self.span_from(item_start),
                        });
                        if self.eat(TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    self.expect(TokenKind::Semicolon);
                    Some(PackageItem::Export(ImportDeclaration {
                        items,
                        span: self.span_from(start_sp),
                    }))
                }
            }
            // §8.26: `interface class …` inside a package is a class.
            TokenKind::KwInterface if self.peek_kind() == TokenKind::KwClass => {
                Some(PackageItem::Class(Box::new(self.parse_class_declaration())))
            }
            TokenKind::KwClass => {
                Some(PackageItem::Class(Box::new(self.parse_class_declaration())))
            }
            // §19.3: a covergroup declared in a package.
            TokenKind::KwCovergroup => {
                Some(PackageItem::Covergroup(Box::new(
                    self.parse_covergroup_declaration(),
                )))
            }
            TokenKind::KwChecker => {
                if let Some(ModuleItem::CheckerDeclaration(c)) = self.parse_module_item() {
                    Some(PackageItem::Checker(c))
                } else {
                    None
                }
            }
            TokenKind::KwLet => {
                if let Some(ModuleItem::LetDeclaration(l)) = self.parse_module_item() {
                    Some(PackageItem::Let(l))
                } else {
                    None
                }
            }
            // §26.2: named property / sequence declarations at package
            // scope. Without these arms `property` was read as a type name
            // and every token after it derailed the whole package.
            TokenKind::KwProperty => match self.parse_module_item() {
                Some(ModuleItem::PropertyDeclaration(pd)) => Some(PackageItem::Property(pd)),
                _ => Some(PackageItem::Null),
            },
            TokenKind::KwSequence => match self.parse_module_item() {
                Some(ModuleItem::SequenceDeclaration(sd)) => Some(PackageItem::Sequence(sd)),
                _ => Some(PackageItem::Null),
            },
            TokenKind::KwNettype => {
                if let Some(ModuleItem::NettypeDeclaration(n)) = self.parse_module_item() {
                    Some(PackageItem::Nettype(n))
                } else {
                    None
                }
            }
            TokenKind::KwExtern => {
                self.bump();
                if self.at(TokenKind::KwFunction) {
                    Some(PackageItem::Function(Box::new(self.parse_function_prototype())))
                } else if self.at(TokenKind::KwTask) {
                    Some(PackageItem::Task(Box::new(self.parse_task_prototype())))
                } else {
                    // Could be extern module etc, but UVM uses it for methods
                    self.parse_package_item()
                }
            }
            TokenKind::KwVirtual => {
                if self.peek_kind() == TokenKind::KwClass {
                    Some(PackageItem::Class(Box::new(self.parse_class_declaration())))
                } else if self.peek_kind() == TokenKind::KwFunction {
                    let func = self.parse_function_declaration();
                    // Mark as virtual if we had the keyword (though PackageItem doesn't track it)
                    Some(PackageItem::Function(Box::new(func)))
                } else if self.peek_kind() == TokenKind::KwTask {
                    let task = self.parse_task_declaration();
                    Some(PackageItem::Task(Box::new(task)))
                } else {
                    // §25.9 / §26.2: a package may own a virtual-interface
                    // variable; its instance binding is assigned at runtime.
                    Some(PackageItem::Data(self.parse_data_declaration()))
                }
            }
            // §26.2 / A.1.11: a package may declare nets. A net with an
            // implicit data type (`wire [W-1:0] t;`, `wire t;`) went to the
            // data-declaration parser, which needs an explicit type (#602).
            // Parse it as a module item does and keep it as package data,
            // as `wire logic [...] t;` already was.
            _ if self.is_net_type_keyword() => match self.parse_module_item() {
                Some(ModuleItem::NetDeclaration(n)) => Some(PackageItem::Data(DataDeclaration {
                    net_type: Some(n.net_type),
                    const_kw: false,
                    var_kw: false,
                    lifetime: None,
                    data_type: n.data_type,
                    declarators: n
                        .declarators
                        .into_iter()
                        .map(|d| VarDeclarator {
                            decl: crate::ast::binding::Bound::UNSET,
                            // §6.6: an undriven net holds z (a supply net its
                            // constant), where a package variable would start
                            // at its type's default.
                            init: Some(d.init.unwrap_or_else(|| {
                                let fill = match n.net_type {
                                    NetType::Supply1 => '1',
                                    NetType::Supply0 => '0',
                                    _ => 'z',
                                };
                                Box::new(crate::ast::expr::Expression::new(
                                    crate::ast::expr::ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::UnbasedUnsized(fill))),
                                    d.span,
                                ))
                            })),
                            name: d.name,
                            dimensions: d.dimensions,
                            span: d.span,
                        })
                        .collect(),
                    span: n.span,
                })),
                _ => Some(PackageItem::Null),
            },
            _ if self.is_data_type_keyword()
                || self.at(TokenKind::KwVar)
                || self.at(TokenKind::KwConst) =>
            {
                Some(PackageItem::Data(self.parse_data_declaration()))
            }
            TokenKind::Identifier => Some(PackageItem::Data(self.parse_data_declaration())),
            TokenKind::Directive => {
                self.bump();
                self.parse_package_item()
            }
            // A.1.11: `;` is an empty package item. It used to skip ahead to
            // the next item, so at the end of a package the caller, given
            // none, consumed `endpackage` itself (#658).
            TokenKind::Semicolon => {
                self.bump();
                Some(PackageItem::Null)
            }
            _ => None,
        }
    }
}
