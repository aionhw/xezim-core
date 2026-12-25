//! Recursive descent parser for SystemVerilog IEEE 1800-2017/2023.

mod declarations;
mod expressions;
mod global_clock;
mod helpers;
mod items;
mod lets;
mod statements;
mod types;

use crate::ast::decl::{ModuleItem, PackageItem, ParameterDeclaration};
use crate::ast::*;
use crate::diagnostics::Diagnostic;
use crate::lexer::stream::TokenStream;
use crate::lexer::token::{Token, TokenKind};
use items::ConstraintPos;

/// Finish an owned syntax list before its AST is published. A fresh buffer
/// releases spare storage even when the allocator would keep a shrunk one.
fn compact_syntax_list<T>(mut items: Vec<T>) -> Vec<T> {
    if items.len() == items.capacity() || std::mem::size_of::<T>() == 0 {
        return items;
    }
    let mut compact = Vec::with_capacity(items.len());
    compact.append(&mut items);
    compact
}

#[derive(Clone)]
struct DesignHeader {
    lifetime: Option<crate::ast::types::Lifetime>,
    imports: Vec<ModuleItem>,
    params: Vec<ParameterDeclaration>,
    ports: crate::ast::module::PortList,
    port_exprs: Vec<(usize, crate::ast::expr::Expression)>,
}

/// Extern design headers recorded while parsing one compilation unit.
#[derive(Default)]
pub struct ExternDesignHeaders(std::collections::HashMap<(String, bool), DesignHeader>);

pub struct Parser<'a> {
    // §22.8 directive transitions in source order, consumed outside the grammar.
    default_net_types: Vec<(u32, Option<crate::ast::types::NetType>)>,
    tokens: TokenStream<'a>,
    pos: usize,
    diagnostics: Vec<Diagnostic>,
    /// IEEE 1800-2017 §12.6: `.name` pattern bindings collected while parsing a
    /// pattern (`tagged X '{… , .v}` / `expr matches tagged a '{.v}`). The
    /// enclosing `if`/`case … matches` consumes these to synthesize local
    /// variable declarations so the binding is in scope in the matched
    /// statement. Drained at each consumption point.
    pending_pattern_bindings: Vec<Identifier>,
    /// Indices of the generate loops of the design element being parsed that
    /// do not declare `genvar` in their header.
    pub(super) plain_loop_vars: Vec<Identifier>,
    /// IEEE 1800-2017 §16.9: true while parsing a property/sequence body, so
    /// the keyword sequence operators `and`/`or` are recognised as binary SVA
    /// operators. Outside this context `or` stays an event-list separator
    /// (`@(a or b)`) and `and` a gate primitive, so the flag is essential.
    in_sva_seq: bool,
    /// An argument takes an expression, not a class or array constructor.
    in_call_argument: bool,
    /// §16.7: the next primary is a `##` cycle-delay count, a constant
    /// primary: a name followed by `(` there is the count, and the
    /// parenthesis starts the next sequence (`##N (x)`), not a call.
    sva_delay_count: bool,
    /// Parsing a function or task prototype's ports, where a formal's name
    /// may be omitted (A.2.7 footnote 28).
    prototype_ports: bool,
    /// True while parsing the initializer of an UNPACKED declarator (a queue
    /// or unpacked-array literal `{a, b}`), so a `{ ... }` there is treated as
    /// an unpacked element list, not a value concatenation (IEEE 1800-2023
    /// §11.4.11: only a PACKED concatenation that names an unsized constant
    /// warns).
    unsized_concat_suppress: bool,
    /// The items of the cross whose bin selects are being parsed, so
    /// `binsof` can name a hierarchical item (XEZIM_RELAX_CROSS_HIER_ITEM).
    cross_items: Vec<String>,
    /// The classes of this file so far, for the strict inheritance checks.
    pub(super) class_infos: Vec<ClassInfo>,
    /// `pure constraint` names of the class being parsed.
    pub(super) pure_constraints: Vec<String>,
    /// True while parsing the expression of a CONSTRAINT item, so the
    /// parenthesized-primary parser accepts the nonstandard-but-tolerated
    /// `( expr dist { ... } )` form (§18.5.4; a reference simulator warns
    /// `Illegal use of parenthesis around 'dist' constraint` and accepts it).
    pub(super) in_constraint: bool,
    /// The dist body captured by that paren form, handed back to
    /// `parse_constraint_item` once the enclosing expression finishes.
    pub(super) pending_paren_dist: Vec<(
        Vec<crate::ast::decl::ConstraintRange>,
        Vec<Option<crate::ast::decl::DistWeight>>,
    )>,
    /// Extra module items produced while parsing another one (a `specparam`
    /// inside a specify block), appended right after it by the item loops.
    pub(super) pending_module_items: Vec<ModuleItem>,
    /// Nesting depth of generate regions/blocks being parsed. A generate item
    /// is a `module_or_generate_item` (§A.1.4), which excludes `specparam`
    /// and module declarations.
    pub(super) generate_depth: u32,
    /// Nesting depth of checker bodies being parsed: `rand` declares a free
    /// checker variable only there (§17.7).
    pub(super) checker_depth: u32,
    /// Port expressions of the non-ANSI port list just parsed (`.a(b[3:0])`,
    /// `{a, b}`, `a[7:0]`), by position in that list. The enclosing module
    /// declaration lowers them once its body is parsed.
    pub(super) port_exprs: Vec<(usize, crate::ast::expr::Expression)>,
    /// §11.13: the enclosing scopes and the lets each declares, innermost
    /// last (see `lets.rs`), and how many lets they hold in all.
    pub(super) let_scopes: Vec<lets::LetScope>,
    pub(super) let_live: usize,
    /// §11.13: parallel to `let_scopes` — whether each scope is a design-element
    /// (module / interface / program / package) body. Free identifiers of a
    /// `let` declared in such a scope bind there (§11.13), not at a call site.
    pub(super) let_scope_is_design: Vec<bool>,
    /// §18.17.7: the productions of the randsequence rule being parsed. A
    /// code block of the rule reads each as an implicit variable.
    pub(super) rs_values: Vec<String>,
    /// §23.5: extern headers by name and whether they declare an interface.
    extern_headers: std::collections::HashMap<(String, bool), DesignHeader>,
    /// §14.14: the global clocking of the design element being parsed, found
    /// by a look-ahead when its header was read (see `global_clock.rs`).
    pub(super) global_clock: Option<global_clock::GlobalClock>,
    /// §16.9.4: the operand of a future sampled value function is being parsed.
    pub(super) in_future_gclk: bool,
    /// Nesting depth of an `always_comb` / `always_latch` process body being
    /// parsed. A blocking intra-assignment timing control (`y = #5 a`,
    /// `repeat(3) @(posedge clk) x = b`) is illegal there (§9.2.2.2/§9.2.2.3),
    /// but the delay itself is otherwise discarded by the parser, so the flag
    /// lets `skip_intra_assignment_timing` reject it while reading.
    pub(super) always_comb_latch_depth: usize,
}

impl<'a> Parser<'a> {
    /// A.2.2.3 `delay_value ::= ... | 1step`: the lexer reads `1` and an
    /// adjacent `step`. Right after `#` or inside `#( )` they are one delay
    /// value, the global time precision (§3.14.3): rejoin them as the
    /// identifier `1step`, which no source identifier can spell, so every
    /// delay form (`#1step;`, `a = #1step b;`, `assign #1step y = x;`, a gate
    /// delay, a clocking skew) reads it alike. Anywhere else (`x = 1step;`)
    /// they stay apart, an error. It was a delay of 1 and a stray `step`
    /// (#615).
    fn join_one_step(mut tokens: TokenStream<'a>) -> TokenStream<'a> {
        let joinable = |i: usize| {
            let tok = tokens[i];
            let next = tokens[i + 1];
            tok.kind == TokenKind::IntegerLiteral
                && tok.raw_len() == 1
                && next.kind == TokenKind::Identifier
                && next.raw_len() == 4
                && tokens.span(next).start == tokens.span(tok).end
                && tokens.text(tok) == "1"
                && tokens.text(next) == "step"
                && (tokens[i - 1].kind == TokenKind::Hash
                    || (tokens[i - 1].kind == TokenKind::LParen
                        && i >= 2
                        && tokens[i - 2].kind == TokenKind::Hash
                        && tokens.get(i + 2).is_some_and(|t| t.kind == TokenKind::RParen))
                    // xezim canonicalizes `a = #d b;` to the internal call
                    // `$__xz_intra_delay(d, b)` before parsing.
                    || (tokens[i - 1].kind == TokenKind::LParen
                        && i >= 2
                        && tokens[i - 2].kind == TokenKind::SystemIdentifier
                        && tokens[i - 2].raw_len() == 17
                        && tokens.text_at(i - 2) == "$__xz_intra_delay"
                        && tokens.get(i + 2).is_some_and(|t| t.kind == TokenKind::Comma)))
        };
        let joins: Vec<usize> = (1..tokens.len().saturating_sub(1))
            .filter(|&i| joinable(i))
            .collect();
        if joins.is_empty() {
            return tokens;
        }
        // One pass: removing each `step` in place shifted the whole tail.
        let long_ends = tokens.take_long_ends();
        let mut out = TokenStream::with_long_ends(tokens.source(), long_ends)
            .with_span_base(tokens.span_base());
        let mut ji = 0usize;
        let mut i = 0usize;
        let n = tokens.len();
        while i < n {
            tokens.release_before(i);
            if ji < joins.len() && joins[ji] == i {
                ji += 1;
                let tok = tokens[i];
                // Adjacent `"1"` and `"step"` slice as `"1step"` (CLOCKING_ONE_STEP).
                out.push_raw(Token::from_raw(
                    TokenKind::Identifier,
                    tok.start() as u32,
                    5,
                ));
                i += 2;
            } else {
                out.push_raw(tokens[i]);
                i += 1;
            }
        }
        out.finish();
        out
    }

    pub fn new(tokens: TokenStream<'a>) -> Self {
        crate::record_reference_census(&tokens);
        let tokens = Self::join_one_step(tokens);
        let (tokens, default_net_types) = Self::take_default_net_types(tokens);
        let mut parser = Self::new_sub(tokens);
        parser.default_net_types = default_net_types;
        parser
    }

    /// Drop each `` `default_nettype `` directive and its net type token,
    /// retaining the net kind and source position for each declaration.
    fn take_default_net_types(
        mut tokens: TokenStream<'a>,
    ) -> (
        TokenStream<'a>,
        Vec<(u32, Option<crate::ast::types::NetType>)>,
    ) {
        let is_directive = |tokens: &TokenStream<'a>, tok: Token| {
            tok.kind == TokenKind::Directive && tokens.text(tok) == "`default_nettype"
        };
        if !tokens.iter().any(|tok| is_directive(&tokens, tok)) {
            return (tokens, Vec::new());
        }
        let mut default_net_types = Vec::new();
        let long_ends = tokens.take_long_ends();
        let mut out = TokenStream::with_long_ends(tokens.source(), long_ends)
            .with_span_base(tokens.span_base());
        let mut after_directive = false;
        for i in 0..tokens.len() {
            tokens.release_before(i);
            let tok = tokens[i];
            if after_directive {
                after_directive = false;
                use crate::ast::types::NetType;
                let net = match tok.kind {
                    TokenKind::KwTri => Some(NetType::Tri),
                    TokenKind::KwTri0 => Some(NetType::Tri0),
                    TokenKind::KwTri1 => Some(NetType::Tri1),
                    TokenKind::KwWand => Some(NetType::Wand),
                    TokenKind::KwWor => Some(NetType::Wor),
                    TokenKind::KwTriand => Some(NetType::TriAnd),
                    TokenKind::KwTrior => Some(NetType::TriOr),
                    TokenKind::KwTrireg => Some(NetType::TriReg),
                    TokenKind::KwUwire => Some(NetType::Uwire),
                    TokenKind::Eof => {
                        out.push_raw(tok);
                        continue;
                    }
                    _ if tokens.text(tok) == "none" => None,
                    _ => Some(NetType::Wire),
                };
                default_net_types.push((tokens.span(tok).start, net));
                continue;
            }
            after_directive = is_directive(&tokens, tok);
            if !after_directive {
                out.push_raw(tok);
            }
        }
        out.finish();
        (out, default_net_types)
    }

    fn default_net_type_at(&self, offset: u32) -> Option<crate::ast::types::NetType> {
        let n = self
            .default_net_types
            .partition_point(|(pos, _)| *pos <= offset);
        n.checked_sub(1)
            .map_or(Some(crate::ast::types::NetType::Wire), |i| {
                self.default_net_types[i].1
            })
    }

    pub(super) fn new_sub(tokens: TokenStream<'a>) -> Self {
        Self {
            default_net_types: Vec::new(),
            tokens,
            pos: 0,
            diagnostics: Vec::new(),
            pending_pattern_bindings: Vec::new(),
            plain_loop_vars: Vec::new(),
            in_sva_seq: false,
            in_call_argument: false,
            sva_delay_count: false,
            prototype_ports: false,
            unsized_concat_suppress: false,
            cross_items: Vec::new(),
            class_infos: Vec::new(),
            pure_constraints: Vec::new(),
            in_constraint: false,
            pending_paren_dist: Vec::new(),
            pending_module_items: Vec::new(),
            generate_depth: 0,
            checker_depth: 0,
            port_exprs: Vec::new(),
            let_scopes: Vec::new(),
            let_live: 0,
            let_scope_is_design: Vec::new(),
            rs_values: Vec::new(),
            extern_headers: std::collections::HashMap::new(),
            global_clock: None,
            in_future_gclk: false,
            always_comb_latch_depth: 0,
        }
    }

    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    pub fn has_errors(&self) -> bool {
        self.diagnostics
            .iter()
            .any(|d| d.severity == crate::diagnostics::Severity::Error)
    }

    /// source_text ::= { description }
    /// Parse one source of a compilation unit, keeping preceding extern
    /// headers visible while spans still refer to this file.
    pub fn parse_source_text_with_externs(&mut self, externs: &mut ExternDesignHeaders) -> SourceText {
        std::mem::swap(&mut self.extern_headers, &mut externs.0);
        let source = self.parse_source_text();
        std::mem::swap(&mut self.extern_headers, &mut externs.0);
        source
    }

    pub fn parse_source_text(&mut self) -> SourceText {
        let start = self.current_span().start;
        let mut descriptions = Vec::new();
        while !self.at(TokenKind::Eof) {
            let before = self.pos;
            let desc = self.parse_description();
            if self.pos == before {
                // No progress — genuinely stuck, whether or not it produced a
                // Description (a Some(..) from a branch that consumed nothing
                // would otherwise loop forever). Force progress.
                let text = self.current_text().into_owned();
                self.error(format!("unexpected token: {:?}", text));
                self.bump();
                self.release_consumed_tokens();
                continue;
            }
            if let Some(desc) = desc {
                descriptions.push(desc);
            }
            self.release_consumed_tokens();
            // A None that advanced (e.g. a stray top-level `;` consumed by the
            // Semicolon arm) is a clean skip, not an error.
        }
        if crate::strict_checks() {
            self.check_pure_constraints();
        }
        SourceText {
            descriptions,
            span: self.span_from(start),
        }
    }

    /// §18.5.2: a non-abstract class (a) declares no `pure constraint` of
    /// its own, and (b) implements every pure constraint it inherits. A
    /// chain through a class of another file is not followed.
    fn check_pure_constraints(&mut self) {
        let find = |n: &str| self.class_infos.iter().find(|c| c.name.name == n);
        let mut errs = Vec::new();
        for c in self
            .class_infos
            .iter()
            .filter(|c| !c.is_virtual && !c.is_interface)
        {
            // (a) §18.5.2: "It shall be an error to declare a pure
            // constraint in a non-abstract class." A pure declaration creates
            // an obligation for a concrete subclass.
            if let Some(n) = c.pure_constraints.first() {
                errs.push(Diagnostic::error(
                    format!(
                        "pure constraint '{n}' must be declared in a virtual \
                         (abstract) class, not a non-abstract class '{}' \
                         (IEEE 1800-2017 §18.5.2)",
                        c.name.name
                    ),
                    c.name.span,
                ));
                continue;
            }
            // (b) §18.5.2: "It shall be an error if a non-abstract class does
            // not have an implementation of every pure constraint that it
            // inherits."
            let mut pure: Vec<&str> = Vec::new();
            let mut defined: Vec<&str> = c.constraints.iter().map(|s| s.as_str()).collect();
            let mut cur = c.bases.first().map(|b| b.0.as_str());
            let mut complete = true;
            for _ in 0..32 {
                let Some(b) = cur else { break };
                let Some(bi) = find(b) else {
                    complete = false;
                    break;
                };
                pure.extend(bi.pure_constraints.iter().map(|s| s.as_str()));
                defined.extend(bi.constraints.iter().map(|s| s.as_str()));
                cur = bi.bases.first().map(|b| b.0.as_str());
            }
            if complete && let Some(n) = pure.iter().find(|n| !defined.contains(n)) {
                errs.push(Diagnostic::error(
                    format!(
                        "class '{}' does not implement the inherited pure constraint '{n}' \
                         (IEEE 1800-2017 §18.5.2)",
                        c.name.name
                    ),
                    c.name.span,
                ));
            }
        }
        self.diagnostics.extend(errs);
    }

    /// §23.11: bind targets retain constant selects until elaboration, at
    /// both compilation-unit and module scope.
    pub(super) fn try_bind_directive(&mut self) -> Option<crate::ast::decl::BindDirective> {
        let start_byte = self.current_span().start;
        let restart = self.pos;
        let first = self.parse_bind_path();
        let target = first.first()?.name.clone();
        let mut target_path = Vec::new();
        let mut extra_paths = Vec::new();
        if self.eat(TokenKind::Colon).is_some() {
            target_path = self.parse_bind_path();
            while self.eat(TokenKind::Comma).is_some() {
                extra_paths.push(self.parse_bind_path());
            }
        } else if first.len() > 1 || !first[0].selects.is_empty() {
            target_path = first;
        }
        let bind_mod = self.parse_identifier();
        // `bind dut harness #(.N(N)) v_h (.*);` — the parameter value
        // assignment used to make this routine give up, and the caller
        // turned the whole directive into a silent `Null` item: the harness
        // was never instantiated and every hierarchical call into it was a
        // no-op.
        let bind_params = self.parse_instantiation_params();
        // §23.11: the bind instantiation is an ordinary instantiation, so it
        // can name several instances, `bind t c a(), b();`. Only the first
        // was read, and the comma then dropped the whole directive.
        let mut instances = Vec::new();
        let mut complete = false;
        while self.at(TokenKind::Identifier) || self.at(TokenKind::EscapedIdentifier) {
            let inst_start = self.current_span().start;
            let name = self.parse_identifier();
            let dimensions = self.parse_unpacked_dimensions();
            let connections = self.parse_port_connections();
            instances.push(crate::ast::decl::HierarchicalInstance {
                decl: crate::ast::binding::Bound::UNSET,
                name,
                dimensions,
                connections,
                gen_indices: Vec::new(),
                span: self.span_from(inst_start),
            });
            if self.eat(TokenKind::Comma).is_none() {
                complete = true;
                break;
            }
        }
        // `complete` is false when a comma was not followed by an instance.
        if complete && self.at(TokenKind::Semicolon) {
            self.bump();
            let span = self.span_from(start_byte);
            let instantiation = crate::ast::decl::ModuleInstantiation {
                strength: None,
                module_name: bind_mod,
                params: bind_params,
                instances,
                scope: None,
                span,
            };
            return Some(crate::ast::decl::BindDirective {
                target_module: target,
                target_path,
                extra_paths,
                gen_scope: String::new(),
                instantiation,
                span,
            });
        }
        // Not a bind directive this parser reads. Report it rather than drop
        // it silently, then rewind and swallow until the next ';'.
        self.error("bind directive not understood: expected a bind target, a module name and instances (IEEE 1800-2017 §23.11)");
        self.pos = restart;
        let mut depth_paren = 0i32;
        while !self.at(TokenKind::Eof) {
            match self.current_kind() {
                TokenKind::LParen => {
                    depth_paren += 1;
                    self.bump();
                }
                TokenKind::RParen => {
                    depth_paren -= 1;
                    self.bump();
                }
                TokenKind::Semicolon if depth_paren <= 0 => {
                    self.bump();
                    break;
                }
                _ => {
                    self.bump();
                }
            }
        }
        None
    }

    fn parse_bind_path(&mut self) -> Vec<crate::ast::expr::HierPathSegment> {
        let mut path = Vec::new();
        loop {
            // §23.11/§23.8: an absolute bind path may start at $root.
            let name = if path.is_empty()
                && self.at(TokenKind::SystemIdentifier)
                && self.current_text() == "$root"
            {
                let token = self.bump();
                crate::ast::Identifier {
                    name: "$root".into(),
                    span: self.token_span(token),
                }
            } else {
                self.parse_identifier()
            };
            let mut selects = Vec::new();
            while self.eat(TokenKind::LBracket).is_some() {
                selects.push(self.parse_expression());
                self.expect(TokenKind::RBracket);
            }
            path.push(crate::ast::expr::HierPathSegment {
                name,
                selects,
                scoped: false,
            });
            if self.eat(TokenKind::Dot).is_none() {
                break;
            }
        }
        path
    }

    /// §23.5: retain the extern header for a later (.*) definition.
    /// If the header cannot be read, restore the position for recovery.
    fn record_extern_prototype(&mut self, is_interface: bool) -> bool {
        let saved_pos = self.pos;
        let saved_diagnostics = self.diagnostics.len();
        let lifetime = self.parse_optional_lifetime();
        if self.at(TokenKind::Identifier) || self.at(TokenKind::EscapedIdentifier) {
            let name = self.parse_identifier();
            let imports = self.parse_module_header_imports();
            let params = self.parse_parameter_port_list();
            let ports = self.parse_port_list();
            let port_exprs = std::mem::take(&mut self.port_exprs);
            if self.at(TokenKind::Semicolon) && self.diagnostics.len() == saved_diagnostics {
                self.bump();
                self.extern_headers.insert(
                    (name.name, is_interface),
                    DesignHeader {
                        lifetime,
                        imports,
                        params,
                        ports,
                        port_exprs,
                    },
                );
                return true;
            }
        }
        self.pos = saved_pos;
        self.diagnostics.truncate(saved_diagnostics);
        self.port_exprs.clear();
        false
    }

    fn parse_description(&mut self) -> Option<Description> {
        match self.current_kind() {
            // §23.5: `extern module <name> [#(params)] (ports);` — a PROTOTYPE
            // for a module defined elsewhere. The definition itself is what
            // gets elaborated; consume the prototype through its `;` and move
            // on. (Also covers `extern primitive` and `extern interface`.)
            TokenKind::KwExtern
                if matches!(
                    self.peek_kind(),
                    TokenKind::KwModule
                        | TokenKind::KwMacromodule
                        | TokenKind::KwPrimitive
                        | TokenKind::KwInterface
                ) =>
            {
                self.bump(); // extern
                let proto_kind = self.current_kind();
                self.bump(); // module/primitive/interface
                // Record the ports of a module or interface prototype for a
                // later `(.*)` definition; anything else, or a prototype that
                // does not read as a plain header, is skipped as before.
                if matches!(
                    proto_kind,
                    TokenKind::KwModule | TokenKind::KwMacromodule | TokenKind::KwInterface
                ) && self.record_extern_prototype(proto_kind == TokenKind::KwInterface)
                {
                    return None;
                }
                while !self.at(TokenKind::Semicolon) && !self.at(TokenKind::Eof) {
                    self.bump();
                }
                self.expect(TokenKind::Semicolon);
                self.parse_description()
            }
            // §33.4: a configuration (`config cfg; design work.top; ...
            // endconfig`). xezim takes its tops from `-s` or the design and
            // has no library mapping, so the declaration is read and set
            // aside with a warning; it was a stream of "unexpected token"
            // errors (#603).
            TokenKind::KwConfig => {
                let start = self.current_span().start;
                self.bump(); // config
                let name = if self.at(TokenKind::Identifier) {
                    self.current_text().into_owned()
                } else {
                    String::new()
                };
                while !self.at(TokenKind::KwEndconfig) && !self.at(TokenKind::Eof) {
                    self.bump();
                }
                if self.eat(TokenKind::KwEndconfig).is_some()
                    && self.eat(TokenKind::Colon).is_some()
                    && self.at(TokenKind::Identifier)
                {
                    self.bump();
                }
                self.diagnostics
                    .push(crate::diagnostics::Diagnostic::warning(
                        format!(
                            "configuration '{name}' is ignored: xezim selects the design \
                         top with -s and maps no libraries (IEEE 1800-2017 §33.4)"
                        ),
                        self.span_from(start),
                    ));
                None
            }
            TokenKind::KwModule | TokenKind::KwMacromodule => {
                Some(Description::Module(self.parse_module_declaration()))
            }
            // IEEE 1800-2017 §8.26: `interface class …` is a class, not a
            // module-style interface — route it to the class parser.
            TokenKind::KwInterface if self.peek_kind() == TokenKind::KwClass => {
                Some(Description::Class(self.parse_class_declaration()))
            }
            TokenKind::KwInterface => {
                Some(Description::Interface(self.parse_interface_declaration()))
            }
            TokenKind::KwProgram => Some(Description::Program(self.parse_program_declaration())),
            // IEEE 1800-2017 §29 User-Defined Primitive. Parsed into a real
            // `Description::Udp` carrying the truth table; on any table-row it
            // cannot parse, `parse_primitive` emits a loud warning and falls
            // back to the historical empty-module stub for that UDP only.
            TokenKind::KwPrimitive => Some(self.parse_primitive()),
            TokenKind::KwPackage => Some(Description::Package(self.parse_package_declaration())),
            TokenKind::KwNettype => {
                if let Some(ModuleItem::NettypeDeclaration(n)) = self.parse_module_item() {
                    Some(Description::PackageItem(PackageItem::Nettype(n)))
                } else {
                    None
                }
            }
            TokenKind::KwClass => Some(Description::Class(self.parse_class_declaration())),
            // §19.3: a covergroup declared at file ($unit) scope.
            TokenKind::KwCovergroup => Some(Description::PackageItem(PackageItem::Covergroup(
                Box::new(self.parse_covergroup_declaration()),
            ))),
            TokenKind::KwChecker => {
                if let Some(ModuleItem::CheckerDeclaration(c)) = self.parse_module_item() {
                    Some(Description::PackageItem(PackageItem::Checker(c)))
                } else {
                    None
                }
            }
            TokenKind::KwVirtual if self.peek_kind() == TokenKind::KwClass => {
                Some(Description::Class(self.parse_class_declaration()))
            }
            TokenKind::KwLet => {
                if let Some(ModuleItem::LetDeclaration(l)) = self.parse_module_item() {
                    Some(Description::PackageItem(PackageItem::Let(l)))
                } else {
                    None
                }
            }
            TokenKind::KwTypedef => {
                Some(Description::TypedefDecl(self.parse_typedef_declaration()))
            }
            // IEEE 1800-2017 §3.12 / §6.20: compilation-unit ($unit) scope
            // `parameter`/`localparam` declarations. Surface them as a
            // PackageItem::Parameter so elaboration can hoist them into every
            // module (like $unit functions/tasks). Without this the top-level
            // `parameter int N = 1;` form was an "unexpected token".
            TokenKind::KwParameter | TokenKind::KwLocalparam => Some(Description::PackageItem(
                PackageItem::Parameter(self.parse_parameter_decl_stmt()),
            )),
            TokenKind::KwImport => {
                if self.peek_kind() == TokenKind::StringLiteral {
                    Some(Description::DPIImport(self.parse_dpi_import()))
                } else {
                    Some(Description::ImportDecl(self.parse_import_declaration()))
                }
            }
            TokenKind::KwExport => {
                if self.peek_kind() == TokenKind::StringLiteral {
                    Some(Description::DPIExport(self.parse_dpi_export()))
                } else {
                    self.bump();
                    while !self.at(TokenKind::Semicolon) && !self.at(TokenKind::Eof) {
                        self.bump();
                    }
                    self.expect(TokenKind::Semicolon);
                    self.parse_description()
                }
            }
            TokenKind::KwExtern => {
                self.bump();
                self.parse_description()
            }
            TokenKind::KwBind => {
                // IEEE 1800-2023 §23.11: `bind <target> <bind_mod> <inst>(<ports>);`
                // at compilation-unit scope. Surface a BindDirective so
                // elaboration appends the bound instantiation to every instance
                // of <target>; unhandled selectors fall back to skip-parse.
                self.bump();
                match self.try_bind_directive() {
                    Some(b) => Some(Description::Bind(b)),
                    None => self.parse_description(),
                }
            }
            TokenKind::KwConstraint => {
                // §18.5.1 out-of-class constraint definition at $unit scope:
                // `constraint ClassName::name { ... }[;]`. Capture the
                // (class, constraint) pair so elaboration can satisfy the
                // class's `extern constraint name;`; the body is consumed.
                self.bump();
                let hid = self.parse_hierarchical_identifier();
                let (class_name, constraint_name) = if hid.path.len() >= 2 {
                    (
                        hid.path[hid.path.len() - 2].name.name.clone(),
                        hid.path[hid.path.len() - 1].name.name.clone(),
                    )
                } else {
                    (
                        String::new(),
                        hid.path
                            .last()
                            .map(|s| s.name.name.clone())
                            .unwrap_or_default(),
                    )
                };
                let mut items = Vec::new();
                if self.at(TokenKind::LBrace) {
                    self.bump();
                    while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
                        items.push(self.parse_constraint_item(ConstraintPos::BlockItem));
                    }
                    self.expect(TokenKind::RBrace);
                }
                if self.at(TokenKind::Semicolon) {
                    self.bump();
                }
                if class_name.is_empty() {
                    self.parse_description()
                } else {
                    Some(Description::OutOfClassConstraint {
                        class_name,
                        constraint_name,
                        items,
                    })
                }
            }
            TokenKind::KwTimeunit | TokenKind::KwTimeprecision => Some(Description::TimeunitsDecl(
                self.parse_timeunits_declaration(),
            )),
            TokenKind::KwFunction => {
                Some(Description::PackageItem(self.parse_package_item().unwrap()))
            }
            TokenKind::KwTask => Some(Description::PackageItem(self.parse_package_item().unwrap())),
            // §3.12.1, A.1.11: a property or sequence declaration is a
            // package item, so it may sit at compilation-unit scope (#653).
            TokenKind::KwProperty | TokenKind::KwSequence => {
                self.parse_package_item().map(Description::PackageItem)
            }
            TokenKind::Directive => {
                if !self.recover_undefined_macro() {
                    self.bump();
                }
                self.parse_description()
            }
            // Stray top-level `;` — e.g. `endmodule;` (an empty
            // compilation-unit item, §A.1.2). Skip and continue.
            TokenKind::Semicolon => {
                self.bump();
                self.parse_description()
            }
            _ => {
                // Compilation-unit ($unit) scope data declaration like
                // `string label = "...";`. Surface it as a PackageItem::Data so
                // elaboration can hoist it into modules (and thus make it
                // visible to class methods that reference it — UVM code does
                // `string label = "X"; … \`uvm_info(label, …)`).
                //
                // Also accept a USER-DEFINED type (class/typedef name): at
                // $unit scope a leading Identifier is always a data
                // declaration (module instances cannot exist at $unit scope,
                // LRM §23.3), e.g. `rw_tr q[$];` or `pkg::T x;`. Without this
                // the guard only admitted builtin type keywords, leaving
                // `rw_tr q[$];` as an unexpected token.
                let is_user_type_decl = self.at(TokenKind::Identifier)
                    && matches!(
                        self.peek_kind(),
                        TokenKind::Identifier
                            | TokenKind::DoubleColon
                            | TokenKind::Hash
                            | TokenKind::LBracket
                    );
                // §A.2.1.3: a data_declaration may carry an explicit LIFETIME
                // (`static int n = 0;`). `parse_data_declaration` already eats
                // it, but this guard did not admit one, so a $unit-scope
                // `static`/`automatic` declaration — the usual way a testbench
                // keeps a shared failure counter — died as "unexpected token".
                //
                // §6.7: a net TYPE keyword (wire/tri/…) heads a NET
                // declaration, which is legal at compilation-unit scope and
                // interplayed with the delayed cleanup that follows.
                if self.is_net_type_keyword() {
                    let before = self.pos;
                    let net = self.parse_net_declaration();
                    // Guard against a parse that made no progress (avoid a
                    // hang): fall back to the brute-force skip.
                    if self.pos > before {
                        return Some(Description::PackageItem(PackageItem::Net(net)));
                    }
                    while !self.at(TokenKind::Eof) && !self.at(TokenKind::Semicolon) {
                        self.bump();
                    }
                    self.expect(TokenKind::Semicolon);
                    return self.parse_description();
                }
                if self.is_data_type_keyword()
                    || self.at(TokenKind::KwVar)
                    || self.at(TokenKind::KwConst)
                    || is_user_type_decl
                    || self.at(TokenKind::KwStatic)
                    || self.at(TokenKind::KwAutomatic)
                {
                    let before = self.pos;
                    let decl = self.parse_data_declaration();
                    // Guard against a parse that made no progress (avoid a
                    // hang): fall back to the brute-force skip.
                    if self.pos > before {
                        return Some(Description::PackageItem(PackageItem::Data(decl)));
                    }
                    let mut depth = 0i32;
                    while !self.at(TokenKind::Eof) {
                        match self.current_kind() {
                            TokenKind::LBrace | TokenKind::LParen | TokenKind::LBracket => {
                                depth += 1
                            }
                            TokenKind::RBrace | TokenKind::RParen | TokenKind::RBracket => {
                                depth -= 1
                            }
                            TokenKind::Semicolon if depth <= 0 => {
                                self.bump();
                                break;
                            }
                            _ => {}
                        }
                        self.bump();
                    }
                    return self.parse_description();
                }
                None
            }
        }
    }

    /// IEEE 1800-2017 §29 user-defined primitive. Produces a real
    /// `Description::Udp` with the parsed truth table. If the header or any
    /// table row cannot be understood, emits a loud multi-line warning and
    /// falls back to the historical empty-module stub for THIS udp only, so a
    /// malformed table never crashes the parse nor silently mis-simulates.
    fn parse_primitive(&mut self) -> Description {
        use crate::ast::decl::{UdpDecl, UdpOut, UdpSym, UdpTableRow};
        let start = self.current_span().start;
        self.bump(); // `primitive`
        let name = self.parse_identifier();

        // --- Header: collect port names (depth-1 identifiers, in order) and
        // detect an ANSI `output reg` (=> sequential). Works for ANSI and
        // non-ANSI headers alike since port names are always identifiers.
        let mut ports: Vec<crate::ast::Identifier> = Vec::new();
        let mut is_sequential = false;
        // A.5.2: `output reg q = v` gives the start state in either header form.
        let mut init: Option<char> = None;
        if self.eat(TokenKind::LParen).is_some() {
            let mut depth = 1i32;
            let mut init_val: Option<String> = None;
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
                    TokenKind::KwReg if depth == 1 => {
                        is_sequential = true;
                        self.bump();
                    }
                    TokenKind::Assign | TokenKind::Eq if depth == 1 && is_sequential => {
                        init_val = Some(String::new());
                        self.bump();
                    }
                    TokenKind::Comma if depth == 1 => {
                        if let Some(v) = init_val.take() {
                            init = Some(Self::udp_init_symbol(&v));
                        }
                        self.bump();
                    }
                    _ if depth == 1 && init_val.is_some() => {
                        let txt = self.current_text();
                        if let Some(v) = init_val.as_mut() {
                            v.push_str(&txt);
                        }
                        self.bump();
                    }
                    TokenKind::Identifier | TokenKind::EscapedIdentifier if depth == 1 => {
                        ports.push(self.parse_identifier());
                    }
                    _ => {
                        self.bump();
                    }
                }
            }
            if let Some(v) = init_val {
                init = Some(Self::udp_init_symbol(&v));
            }
        }
        self.eat(TokenKind::Semicolon);

        // --- Body declarations up to `table`: pick up `reg` (=> sequential)
        // and `initial out = 1'bX;` (start state).
        while !self.at(TokenKind::KwTable)
            && !self.at(TokenKind::KwEndprimitive)
            && !self.at(TokenKind::Eof)
        {
            match self.current_kind() {
                TokenKind::KwReg => {
                    is_sequential = true;
                    self.skip_udp_to_semi();
                }
                TokenKind::KwInitial => {
                    self.bump(); // `initial`
                    // out = <value> ;  — collect value tokens after `=`.
                    let mut seen_eq = false;
                    let mut val = String::new();
                    while !self.at(TokenKind::Semicolon)
                        && !self.at(TokenKind::Eof)
                        && !self.at(TokenKind::KwTable)
                    {
                        let k = self.current_kind();
                        if k == TokenKind::Assign || k == TokenKind::Eq {
                            seen_eq = true;
                        } else if seen_eq {
                            val.push_str(&self.current_text());
                        }
                        self.bump();
                    }
                    self.eat(TokenKind::Semicolon);
                    init = Some(Self::udp_init_symbol(&val));
                }
                // §29.3.2, A.5.2: in the body of a non-ANSI header the output
                // may be declared `output reg q [= v];`, which is the reg
                // declaration of a sequential UDP and may give its start
                // state. It was skipped whole, so the UDP lost its state.
                _ => {
                    let mut output = false;
                    let mut reg = false;
                    let mut val: Option<String> = None;
                    while !self.at(TokenKind::Semicolon)
                        && !self.at(TokenKind::Eof)
                        && !self.at(TokenKind::KwTable)
                        && !self.at(TokenKind::KwEndprimitive)
                    {
                        match self.current_kind() {
                            TokenKind::KwOutput => output = true,
                            TokenKind::KwReg if output => reg = true,
                            TokenKind::Assign | TokenKind::Eq if reg => val = Some(String::new()),
                            _ => {
                                if val.is_some() {
                                    let txt = self.current_text();
                                    if let Some(v) = val.as_mut() {
                                        v.push_str(&txt);
                                    }
                                }
                            }
                        }
                        self.bump();
                    }
                    self.eat(TokenKind::Semicolon);
                    if reg {
                        is_sequential = true;
                        if let Some(v) = val {
                            init = Some(Self::udp_init_symbol(&v));
                        }
                    }
                }
            }
        }

        // --- Table.
        let n_inputs = ports.len().saturating_sub(1);
        let mut rows: Vec<UdpTableRow> = Vec::new();
        let mut table_ok = true;
        let mut fail_detail = String::new();
        // Where the warning points: the row that failed, else the table.
        let mut fail_span = self.current_span();
        if self.eat(TokenKind::KwTable).is_some() {
            // Gather raw table tokens up to `endtable`.
            let mut toks: Vec<Token> = Vec::new();
            while !self.at(TokenKind::KwEndtable)
                && !self.at(TokenKind::Eof)
                && !self.at(TokenKind::KwEndprimitive)
            {
                toks.push(self.bump());
            }
            self.eat(TokenKind::KwEndtable);
            // Split into rows on `;`.
            let mut row_start = 0usize;
            for i in 0..=toks.len() {
                let at_end = i == toks.len();
                if at_end || toks[i].kind == TokenKind::Semicolon {
                    let slice = &toks[row_start..i];
                    row_start = i + 1;
                    if slice.iter().all(|t| t.kind == TokenKind::Semicolon) || slice.is_empty() {
                        continue;
                    }
                    if crate::strict_checks()
                        && !ports.is_empty()
                        && let Some(msg) =
                            Self::udp_row_static_errors(&self.tokens, slice, n_inputs, is_sequential)
                    {
                        let span = Span::new(
                            self.tokens.span(slice[0]).start,
                            self.tokens.span(slice[slice.len() - 1]).end,
                        );
                        self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                            format!("in primitive '{}': {}", name.name, msg),
                            span,
                        ));
                    }
                    match Self::parse_udp_row(&self.tokens, slice, n_inputs) {
                        Some(r) => rows.push(r),
                        None => {
                            table_ok = false;
                            let txt: String = slice
                                .iter()
                                .map(|&t| self.tokens.text(t))
                                .collect::<Vec<_>>()
                                .join(" ");
                            fail_detail = txt;
                            if let (Some(&f), Some(&l)) = (slice.first(), slice.last()) {
                                fail_span =
                                    Span::new(self.tokens.span(f).start, self.tokens.span(l).end);
                            }
                            break;
                        }
                    }
                }
            }
        } else {
            table_ok = false;
            fail_detail = "missing `table` … `endtable`".to_string();
        }

        // Consume `endprimitive` and optional `: label`.
        while !self.at(TokenKind::KwEndprimitive) && !self.at(TokenKind::Eof) {
            self.bump();
        }
        self.expect(TokenKind::KwEndprimitive);
        if self.eat(TokenKind::Colon).is_some() {
            let _ = self.parse_identifier();
        }

        let span = self.span_from(start);
        let _ = UdpOut::NoChange; // (variant use silence if unused paths)
        let _ = UdpSym::AnyQ;

        if table_ok && !rows.is_empty() {
            Description::Udp(UdpDecl {
                name,
                ports,
                is_sequential,
                init,
                rows,
                span,
            })
        } else {
            // FAIL LOUD: name exactly what could not be parsed and the
            // consequence, then fall back to an empty-module stub (output
            // net left undriven) for this UDP only. The driver prints parser
            // warnings with their source location.
            self.diagnostics
                .push(crate::diagnostics::Diagnostic::warning(
                    format!(
                        "UNSUPPORTED UDP TABLE in primitive '{}': could not parse the \
                         row `{}`; the primitive is treated as an EMPTY module, so every \
                         instance's output net is left undriven (IEEE 1800-2017 §29)",
                        name.name, fail_detail
                    ),
                    fail_span,
                ));
            Description::Module(crate::ast::module::ModuleDeclaration {
                default_net_type: self.default_net_type_at(span.start),
                lexical_parent: None,
                attrs: Vec::new(),
                kind: crate::ast::module::ModuleKind::Module,
                lifetime: None,
                name,
                params: Vec::new(),
                ports: crate::ast::module::PortList::NonAnsi(ports),
                items: Vec::new(),
                endlabel: None,
                span,
            })
        }
    }

    /// Consume tokens up to and including the next `;` (UDP body decls).
    /// The start state an initial value `1'b0`, `1`, `1'bx` gives a UDP
    /// output (§29.3.3): 0, 1, or x for anything else. §29.3.3 allows a
    /// constant-expression initial value; strip enclosing parentheses and
    /// a leading complement so `(1'b0)` and `~1'b1` give the right state too.
    fn udp_init_symbol(val: &str) -> char {
        // Joining the emitted token text may carry whitespace/spaces between
        // `(` and the literal; strip it, then peel balanced parens `( … )`.
        let mut s: String = val.chars().filter(|c| !c.is_whitespace()).collect();
        while s.starts_with('(') && s.ends_with(')') {
            s = s[1..s.len() - 1].to_string();
        }
        let low = s.to_ascii_lowercase();
        let negated = low.starts_with('~');
        let body = if negated { &low[1..] } else { low.as_str() };
        let sym = if body.contains('x') || body.contains('z') {
            'x'
        } else if body.ends_with('1') {
            '1'
        } else if body.ends_with('0') {
            '0'
        } else {
            'x'
        };
        if negated {
            match sym {
                '0' => '1',
                '1' => '0',
                _ => 'x',
            }
        } else {
            sym
        }
    }

    fn skip_udp_to_semi(&mut self) {
        while !self.at(TokenKind::Semicolon)
            && !self.at(TokenKind::Eof)
            && !self.at(TokenKind::KwTable)
            && !self.at(TokenKind::KwEndprimitive)
        {
            self.bump();
        }
        self.eat(TokenKind::Semicolon);
    }

    /// §29.3.6: a combinational table entry is `inputs : output`, a sequential
    /// one `inputs : state : output`, with one symbol per input and a single
    /// state and output symbol. Symbols are counted per character (the lexer
    /// may join adjacent ones into one token) and a parenthesized edge counts
    /// once. Beyond the raw shape this also applies the clause 29
    /// parser/static-check rules: reject `z` table symbols (§29.3.5), reject
    /// an edge symbol in a combinational input or in the sequential
    /// current-state field (§29.3.6), reject a `-` no-change output in a
    /// combinational UDP (§29.3.6), and reject more than one edge per row
    /// (§29.3.4).
    fn udp_row_static_errors(
        stream: &TokenStream<'a>,
        slice: &[Token],
        n_inputs: usize,
        is_sequential: bool,
    ) -> Option<String> {
        // Split into fields on top-level `:`. Each field collects one
        // placeholder symbol per input symbol (a parenthesized edge `(01)` is
        // ONE symbol — the two level chars are its transition, not two
        // separate inputs), plus a per-field edge count and a row-wide
        // `z`-seen flag for the §29.3.5 rejection.
        let mut fields: Vec<Vec<char>> = Vec::new();
        let mut cur: Vec<char> = Vec::new();
        let mut in_edge = false;
        let mut edge_has_z = false;
        let mut z_seen = false;
        // Per-field edge count; entry [0] is the input field's running count
        // (a new field is pushed on each top-level `:`), so edge-looking
        // symbols in the very first field are counted before any colon.
        let mut field_edges: Vec<usize> = vec![0];
        for &t in slice {
            match t.kind {
                TokenKind::Colon if !in_edge => {
                    fields.push(std::mem::take(&mut cur));
                    field_edges.push(0);
                }
                TokenKind::LParen => {
                    in_edge = true;
                    edge_has_z = false;
                    // One symbol for the whole coordinated edge group.
                    *field_edges.last_mut().unwrap() += 1;
                    cur.push('(');
                }
                TokenKind::RParen => {
                    in_edge = false;
                    if edge_has_z {
                        z_seen = true;
                    }
                }
                TokenKind::Semicolon => {}
                _ => {
                    let txt = stream.text(t);
                    for c in txt.chars().filter(|c| !c.is_whitespace()) {
                        if c == 'z' || c == 'Z' {
                            if in_edge {
                                edge_has_z = true;
                            } else {
                                z_seen = true;
                            }
                        }
                        if in_edge {
                            // Inside `(…)` the level chars are part of the one
                            // edge and do not add symbol width.
                        } else {
                            if matches!(
                                c, 'r' | 'R' | 'f' | 'F' | 'p' | 'P' | 'n' | 'N' | '*'
                            ) {
                                *field_edges.last_mut().unwrap() += 1;
                            }
                            cur.push(c);
                        }
                    }
                }
            }
        }
        if !cur.is_empty() {
            fields.push(std::mem::take(&mut cur));
        }
        let nf = fields.len();
        // Field-count rule: exactly 2 (combinational) or exactly 3
        // (sequential) `:`-separated fields, and a combinational UDP cannot use
        // the 3-field sequential form (and vice versa).
        let expected = if is_sequential { 3 } else { 2 };
        if nf != expected {
            return Some(format!(
                "a {} UDP table entry must have {expected} ':'-separated fields \
                 (inputs{} output), found {nf} (IEEE 1800-2017 §29.3.6)",
                if is_sequential { "sequential" } else { "combinational" },
                if is_sequential { ": current-state :" } else { ":" },
            ));
        }
        let inputs = &fields[0];
        let state = if nf == 3 { Some(&fields[1]) } else { None };
        let output = &fields[nf - 1];
        // Input-count rule.
        if inputs.len() != n_inputs {
            return Some(format!(
                "UDP table entry has {} input symbol(s) but the primitive has {n_inputs} \
                 input(s) (IEEE 1800-2017 §29.3.6)",
                inputs.len()
            ));
        }
        if output.len() != 1 || state.map_or(false, |s| s.len() != 1) {
            return Some(
                "the current-state and output fields of a UDP table entry take a single \
                 symbol (IEEE 1800-2017 §29.3.6)"
                    .to_string(),
            );
        }
        // §29.3.5: no `z` symbol is legal in any UDP table entry (z is not a
        // defined level for a table symbol; an input wire carrying z is still
        // normalized to x at run time, which is a separate concern).
        if z_seen {
            return Some(
                "the `z` symbol is not allowed in a UDP table entry; inputs must be \
                 0/1/x (an input carrying z at run time is normalized to x) \
                 (IEEE 1800-2017 §29.3.5)"
                    .to_string(),
            );
        }
        // §29.3.6: an edge symbol in a combinational input field is illegal;
        // the sequential current-state field must be a level symbol.
        if !is_sequential && field_edges[0] > 0 {
            return Some(format!(
                "edge symbol(s) in a combinational UDP input field are not allowed; \
                 combinational entries use only level symbols (IEEE 1800-2017 §29.3.6) \
                 (found {} edge(s))",
                field_edges[0]
            ));
        }
        if state.is_some() && field_edges[1] > 0 {
            return Some(
                "edge symbol(s) are not allowed in the current-state field of a sequential \
                 UDP table entry (IEEE 1800-2017 §29.3.6)"
                    .to_string(),
            );
        }
        // §29.3.4: at most one edge per row (a row may rely on at most one
        // input changing).
        if is_sequential && field_edges[0] > 1 {
            return Some(format!(
                "more than one edge per UDP table row is not allowed (the row may depend on \
                 a transition of only one input) (IEEE 1800-2017 §29.3.4) (found {} edges)",
                field_edges[0]
            ));
        }
        // §29.3.6: a `-` no-change output is only meaningful in a sequential
        // UDP; combinational outputs must be 0/1/x.
        if !is_sequential && output.len() == 1 && output[0] == '-' {
            return Some(
                "the no-change `-` output is only allowed in a sequential UDP; a \
                 combinational output must be 0, 1, or x (IEEE 1800-2017 §29.3.6)"
                    .to_string(),
            );
        }
        None
    }

    /// 1-based source line of the current token (best-effort).
    /// Parse one truth-table row from a raw token slice (columns are
    /// `:`-separated; combinational = 2 fields, sequential = 3). Returns
    /// `None` on any unrecognised symbol or shape so the caller can fall back.
    fn parse_udp_row(
        stream: &TokenStream<'a>,
        slice: &[Token],
        n_inputs: usize,
    ) -> Option<crate::ast::decl::UdpTableRow> {
        use crate::ast::decl::{UdpOut, UdpTableRow};
        // Split fields on `:`.
        let mut fields: Vec<&[Token]> = Vec::new();
        let mut fs = 0usize;
        for i in 0..=slice.len() {
            if i == slice.len() || slice[i].kind == TokenKind::Colon {
                fields.push(&slice[fs..i]);
                fs = i + 1;
            }
        }
        let (input_f, state_f, out_f) = match fields.len() {
            2 => (fields[0], None, fields[1]),
            3 => (fields[0], Some(fields[1]), fields[2]),
            _ => return None,
        };
        let inputs = Self::parse_udp_syms(stream, input_f)?;
        if inputs.len() != n_inputs {
            return None;
        }
        let state = match state_f {
            Some(f) => {
                let mut s = Self::parse_udp_syms(stream, f)?;
                if s.len() != 1 {
                    return None;
                }
                Some(s.remove(0))
            }
            None => None,
        };
        // Output field: single symbol 0/1/x, or `-` (sequential no-change).
        if out_f.len() != 1 {
            return None;
        }
        let output = match stream.text(out_f[0]).as_ref() {
            "0" => UdpOut::Level('0'),
            "1" => UdpOut::Level('1'),
            "x" | "X" => UdpOut::Level('x'),
            "-" => UdpOut::NoChange,
            _ => return None,
        };
        let span = slice
            .first()
            .map(|&t| stream.span(t))
            .unwrap_or(crate::ast::Span::dummy());
        Some(UdpTableRow {
            inputs,
            state,
            output,
            span,
        })
    }

    /// Parse a sequence of input/state symbols from a token slice.
    fn parse_udp_syms(
        stream: &TokenStream<'a>,
        field: &[Token],
    ) -> Option<Vec<crate::ast::decl::UdpSym>> {
        use crate::ast::decl::UdpSym;
        let mut out = Vec::new();
        let mut i = 0usize;
        while i < field.len() {
            let t = field[i];
            match t.kind {
                TokenKind::LParen => {
                    // Edge `(vw)` — concatenate token text until `)`.
                    let mut j = i + 1;
                    let mut txt = String::new();
                    while j < field.len() && field[j].kind != TokenKind::RParen {
                        txt.push_str(&stream.text(field[j]));
                        j += 1;
                    }
                    if j >= field.len() {
                        return None;
                    } // unmatched `(`
                    i = j + 1;
                    let chars: Vec<char> = txt.chars().filter(|c| !c.is_whitespace()).collect();
                    if chars.len() != 2 {
                        return None;
                    }
                    let from = Self::udp_norm_level(chars[0])?;
                    let to = Self::udp_norm_level(chars[1])?;
                    out.push(UdpSym::Edge { from, to });
                }
                // A.5.3: each symbol is one character, and adjacent symbols
                // (`01`, `bB`, `x0`) reach here as one token, so take every
                // character of the token as its own symbol.
                _ => {
                    for c in stream.text(t).chars() {
                        out.push(match c {
                            '0' => UdpSym::Level('0'),
                            '1' => UdpSym::Level('1'),
                            'x' | 'X' => UdpSym::Level('x'),
                            'z' | 'Z' => UdpSym::Level('x'), // input z ⇒ x
                            '?' => UdpSym::AnyQ,
                            'b' | 'B' => UdpSym::B,
                            'r' | 'R' => UdpSym::EdgeShort('r'),
                            'f' | 'F' => UdpSym::EdgeShort('f'),
                            'p' | 'P' => UdpSym::EdgeShort('p'),
                            'n' | 'N' => UdpSym::EdgeShort('n'),
                            '*' => UdpSym::EdgeShort('*'),
                            _ => return None,
                        });
                    }
                    i += 1;
                }
            }
        }
        Some(out)
    }

    fn udp_norm_level(c: char) -> Option<char> {
        match c {
            '0' => Some('0'),
            '1' => Some('1'),
            'x' | 'X' => Some('x'),
            'z' | 'Z' => Some('x'),
            '?' => Some('?'),
            'b' | 'B' => Some('b'),
            _ => None,
        }
    }
}

/// What the strict inheritance checks need to know about one class.
pub(super) struct ClassInfo {
    pub name: Identifier,
    pub is_virtual: bool,
    pub is_interface: bool,
    /// Base classes with the text of their parameter value lists.
    pub bases: Vec<(String, String)>,
    /// Parameter and typedef names the class declares.
    pub type_names: Vec<String>,
    pub pure_constraints: Vec<String>,
    pub constraints: Vec<String>,
}
