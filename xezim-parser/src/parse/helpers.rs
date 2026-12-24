//! Parser helpers: token stream navigation and error recovery.

use std::borrow::Cow;

use super::Parser;
use crate::ast::{Identifier, Span};
use crate::diagnostics::Diagnostic;
use crate::lexer::token::{Token, TokenKind};

impl<'a> Parser<'a> {
    /// §22.5.1: preserve the preprocessor's undefined-macro diagnostic while
    /// recovering a whole invocation, rather than parsing its commas as code.
    pub(super) fn recover_undefined_macro(&mut self) -> bool {
        if !self.at(TokenKind::Directive)
            || crate::preprocessor::COMPILER_DIRECTIVES
                .contains(&self.current_text().trim_start_matches('`'))
        {
            return false;
        }
        let invocation = self.bump();
        if self.eat(TokenKind::LParen).is_some() {
            // Balanced arguments are opaque tokens: commas, strings and even
            // statement bodies belong to the macro, not to the surrounding SV.
            let mut nesting = 1;
            let closing = self.tokens.iter_from(self.pos).position(|token| {
                match token.kind {
                    TokenKind::LParen => nesting += 1,
                    TokenKind::RParen => nesting -= 1,
                    _ => {}
                }
                nesting == 0
            });
            if let Some(offset) = closing {
                for _ in 0..=offset {
                    self.bump();
                }
                return true;
            }
            let mut depth = 1;
            while depth != 0
                && !self.at_any(&[
                    TokenKind::Eof,
                    TokenKind::KwEnd,
                    TokenKind::KwJoin,
                    TokenKind::KwJoin_any,
                    TokenKind::KwJoin_none,
                    TokenKind::KwEndfunction,
                    TokenKind::KwEndtask,
                    TokenKind::KwEndmodule,
                    TokenKind::KwEndclass,
                    TokenKind::Semicolon,
                ])
            {
                match self.bump().kind {
                    TokenKind::LParen => depth += 1,
                    TokenKind::RParen => depth -= 1,
                    _ => {}
                }
            }
            if depth != 0 {
                let span = self.token_span(invocation);
                self.diagnostics.push(Diagnostic::error(
                    "unterminated undefined macro argument list".to_string(),
                    span,
                ));
            }
        }
        true
    }

    #[inline]
    pub(super) fn current(&self) -> Token {
        self.tokens.get_clamped(self.pos)
    }

    #[inline]
    pub(super) fn current_kind(&self) -> TokenKind {
        self.current().kind
    }

    #[inline]
    pub(super) fn current_span(&self) -> Span {
        self.tokens.span(self.current())
    }

    #[inline]
    pub(super) fn current_text(&self) -> Cow<'a, str> {
        self.tokens.text(self.current())
    }

    #[inline]
    pub(super) fn token_span(&self, tok: Token) -> Span {
        self.tokens.span(tok)
    }

    #[inline]
    pub(super) fn token_text(&self, tok: Token) -> Cow<'a, str> {
        self.tokens.text(tok)
    }

    #[inline]
    pub(super) fn release_consumed_tokens(&mut self) {
        self.tokens.release_before(self.pos.saturating_sub(4));
    }

    pub(super) fn peek_kind(&self) -> TokenKind {
        self.tokens
            .get(self.pos + 1)
            .map(|t| t.kind)
            .unwrap_or(TokenKind::Eof)
    }

    /// True when the current position sits on the 3-character `&&&` predicate
    /// conjunction operator (IEEE 1800-2023 §12.6.2, §12.6.3), which the
    /// scanner tokenizes as adjacent `LogAnd` (`&&`) + `BitAnd` (`&`) with no
    /// intervening whitespace. Distinguished from `a && &b` by contiguous spans.
    pub(super) fn at_cond_and(&self) -> bool {
        if !self.at(TokenKind::LogAnd) {
            return false;
        }
        let Some(next) = self.tokens.get(self.pos + 1) else {
            return false;
        };
        next.kind == TokenKind::BitAnd
            && self.current_span().end == self.token_span(next).start
    }

    /// The lexer represents the stand-alone apostrophe of a cast as an
    /// integer-literal token, distinct from based and unbased literals.
    pub(super) fn followed_by_cast_quote(&self) -> bool {
        self.tokens.get(self.pos + 1).is_some_and(|next|
            next.kind == TokenKind::IntegerLiteral && self.token_text(next) == "'")
    }

    #[allow(dead_code)]
    pub(super) fn peek_kind_n(&self, n: usize) -> TokenKind {
        self.tokens
            .get(self.pos + n)
            .map(|t| t.kind)
            .unwrap_or(TokenKind::Eof)
    }

    pub(super) fn at(&self, kind: TokenKind) -> bool {
        self.current_kind() == kind
    }

    pub(super) fn at_any(&self, kinds: &[TokenKind]) -> bool {
        kinds.contains(&self.current_kind())
    }

    pub(super) fn bump(&mut self) -> Token {
        let tok = self.current();
        if self.pos < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    pub(super) fn expect(&mut self, kind: TokenKind) -> Token {
        if self.at(kind) {
            self.bump()
        } else {
            let tok = self.current();
            let span = self.token_span(tok);
            let text = self.token_text(tok);
            self.diagnostics.push(Diagnostic::error(
                format!("expected {:?}, found {:?} '{}'", kind, tok.kind, text),
                span,
            ));
            tok
        }
    }

    pub(super) fn eat(&mut self, kind: TokenKind) -> Option<Token> {
        if self.at(kind) {
            Some(self.bump())
        } else {
            None
        }
    }

    pub(super) fn span_from(&self, start: u32) -> Span {
        let end = if self.pos > 0 {
            self.tokens.span_at(self.pos - 1).end
        } else {
            start
        };
        Span { start, end }
    }

    pub(super) fn error(&mut self, msg: impl Into<String>) {
        let span = self.current_span();
        self.diagnostics.push(Diagnostic::error(msg, span));
    }

    /// Consume a `#( … )` parameter value list — the current token is
    /// `#` and the next is `(` — and return its canonical text: the
    /// tokens space-joined, as a `Specialization` node carries it so the
    /// simulator can key per-specialization statics (§8.25). Nested
    /// parentheses (a nested `#(…)` argument) are balanced, not parsed.
    pub(super) fn parse_hash_param_text(&mut self) -> String {
        self.bump(); // #
        self.bump(); // (
        self.check_param_list_form();
        let mut depth = 1;
        let mut text = String::new();
        while depth > 0 && !self.at(TokenKind::Eof) {
            match self.current_kind() {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => depth -= 1,
                _ => {}
            }
            if depth > 0 {
                if !text.is_empty() {
                    text.push(' ');
                }
                text.push_str(&self.current_text());
            }
            self.bump();
        }
        text
    }

    /// A.4.1.1: a parameter value list is all ordered or all named, and a
    /// comma must be followed by another assignment. Call just past `#(`.
    /// This only looks ahead, so each caller reads the list its own way.
    pub(super) fn check_param_list_form(&mut self) {
        if !crate::strict_checks() {
            return;
        }
        let mut depth = 0usize;
        let mut at_entry_start = true;
        let mut first_is_named = None;
        let mut mixed_at = None;
        let mut comma_at = None;
        let mut trailing_at = None;
        for token in self.tokens.iter_from(self.pos) {
            if depth == 0 && token.kind == TokenKind::RParen && at_entry_start {
                trailing_at = comma_at;
            }
            if at_entry_start && !(depth == 0 && token.kind == TokenKind::RParen) {
                let named = token.kind == TokenKind::Dot;
                if *first_is_named.get_or_insert(named) != named {
                    mixed_at = Some(self.token_span(token));
                    break;
                }
                at_entry_start = false;
            }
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
                TokenKind::Comma if depth == 0 => {
                    at_entry_start = true;
                    comma_at = Some(self.token_span(token));
                }
                TokenKind::Semicolon | TokenKind::Eof => break,
                _ => {}
            }
        }
        if let Some(span) = mixed_at {
            self.diagnostics.push(Diagnostic::error(
                "a parameter value list cannot mix ordered and named entries \
                 (IEEE 1800-2017 A.4.1.1); --no-strict accepts it",
                span,
            ));
        }
        if let Some(span) = trailing_at {
            self.diagnostics.push(Diagnostic::error(
                "a parameter value list cannot end with a comma \
                 (IEEE 1800-2017 A.4.1.1); --no-strict accepts it",
                span,
            ));
        }
    }

    #[allow(dead_code)]
    pub(super) fn skip_to_semi(&mut self) {
        while !self.at(TokenKind::Semicolon) && !self.at(TokenKind::Eof) {
            self.bump();
        }
        if self.at(TokenKind::Semicolon) {
            self.bump();
        }
    }

    pub(super) fn parse_identifier(&mut self) -> Identifier {
        let tok = self.current();
        let span = self.token_span(tok);
        match tok.kind {
            TokenKind::EscapedIdentifier => {
                self.bump();
                // IEEE 1800-2017 §5.6.1: an escaped identifier (`\cpu3 `) is the
                // same identifier as the nonescaped spelling (`cpu3`). Strip the
                // leading backslash so both forms resolve to one symbol.
                let text = self.token_text(tok);
                let name = text.strip_prefix('\\').unwrap_or(&text).to_string();
                Identifier { name, span }
            }
            TokenKind::Identifier => {
                self.bump();
                Identifier {
                    name: self.token_text(tok).into_owned(),
                    span,
                }
            }
            _ => {
                let text = self.token_text(tok);
                self.error(format!(
                    "expected identifier, found {:?} '{}'",
                    tok.kind, text
                ));
                Identifier {
                    name: String::from("<e>"),
                    span,
                }
            }
        }
    }

    /// The name after a `.`: a named port or parameter connection
    /// (`.int(i)`, `#(.logic(1))`, §23.3.2), a named argument, or a
    /// hierarchical/member reference (`u.int`, §23.6). A module read with
    /// an older keyword set (§22.14) may declare a port, parameter or
    /// member whose name a newer set reserves, and the referencing file —
    /// SystemVerilog — must still be able to name it, so a keyword a
    /// Verilog-1364 set frees is accepted as the name here. Only those:
    /// a word every set reserves (`end`, `begin`, `module`, ...) after a
    /// `.` is the diagnosed "expected identifier" it always was, not a
    /// member name that eats the enclosing construct. The array methods
    /// `and`/`or`/`xor` (§7.12.3) keep their long-standing allowance
    /// (`arr.and`); `new` and `unique` are in the freed set already.
    pub(super) fn parse_binding_name(&mut self) -> Identifier {
        let tok = self.current();
        if !matches!(
            tok.kind,
            TokenKind::Identifier | TokenKind::EscapedIdentifier
        ) {
            let text = self.token_text(tok);
            if crate::lexer::scanner::is_legacy_name_keyword(&text)
                || matches!(text.as_ref(), "and" | "or" | "xor")
            {
                self.bump();
                return Identifier {
                    name: text.into_owned(),
                    span: self.token_span(tok),
                };
            }
        }
        self.parse_identifier()
    }

    pub(super) fn parse_end_label(&mut self) -> Option<Identifier> {
        if self.eat(TokenKind::Colon).is_some() {
            let id = if self.at(TokenKind::KwNew) {
                let tok = self.bump();
                Identifier {
                    name: self.token_text(tok).into_owned(),
                    span: self.token_span(tok),
                }
            } else {
                self.parse_identifier()
            };
            // Some sources spell `endpackage : name;` with a trailing `;`
            // (lenient over strict SV §22.4.2 grammar — accepted by other
            // simulators). Eat it here so the outer description
            // loop doesn't trip on the lone semicolon.
            let _ = self.eat(TokenKind::Semicolon);
            Some(id)
        } else {
            None
        }
    }

    /// IEEE 1800-2023 §8.20.5: optional `:final` / `:extends` / `:initial`
    /// specifier(s) on a method/class (`:final :extends`, `:extends :final`,
    /// `:final :initial`, `:initial :final` are also legal combinations).
    /// Consumes each colon and keyword together only when (a) SV-2023 is
    /// enabled and (b) the next two tokens form a valid specifier; otherwise
    /// leaves the cursor untouched.
    pub(super) fn parse_optional_method_specifier(
        &mut self,
    ) -> Option<crate::ast::decl::MethodSpecifier> {
        use crate::ast::decl::MethodSpecifier;
        if !crate::is_sv2023() {
            return None;
        }
        let mut combined: Option<MethodSpecifier> = None;
        loop {
            if !self.at(TokenKind::Colon) {
                break;
            }
            let next = self.peek_kind();
            let spec = match next {
                TokenKind::KwFinal => MethodSpecifier::Final,
                TokenKind::KwExtends => MethodSpecifier::Extends,
                TokenKind::KwInitial => MethodSpecifier::Initial,
                _ => break,
            };
            self.bump(); // ':'
            self.bump(); // keyword
            combined = match (combined, spec) {
                (None, s) => Some(s),
                (Some(MethodSpecifier::Final), MethodSpecifier::Extends)
                | (Some(MethodSpecifier::Extends), MethodSpecifier::Final) => {
                    Some(MethodSpecifier::FinalExtends)
                }
                (Some(MethodSpecifier::Final), MethodSpecifier::Initial)
                | (Some(MethodSpecifier::Initial), MethodSpecifier::Final) => {
                    Some(MethodSpecifier::FinalInitial)
                }
                (Some(prev), s) if prev == s || prev.is_final() && s == MethodSpecifier::Final => {
                    self.error(format!(
                        "Duplicate method specifier ':{:?}' (IEEE 1800-2023 §8.20.5)",
                        s
                    ));
                    Some(prev)
                }
                (Some(prev), s) => {
                    self.error(format!(
                        "Conflicting method specifiers '{:?}' and '{:?}' (IEEE 1800-2023 §8.20.5)",
                        prev, s
                    ));
                    Some(prev)
                }
            };
        }
        combined
    }

    /// Parse an optional `: <name>` end-label on a named `begin`/`fork` block
    /// and, under strict checks, reject a label that disagrees with the block
    /// name (IEEE 1800-2017 §9.3.4). Unlike `parse_end_label_checked` this is
    /// gated on `strict_checks()` (on by default) rather than SV-2023, because
    /// block end-label matching is not a 2023-only rule.
    pub(super) fn parse_block_end_label_checked(&mut self, expected: &str) -> Option<Identifier> {
        let label = self.parse_end_label();
        if crate::strict_checks() {
            if let Some(ref l) = label {
                if l.name != expected && l.name != "<e>" {
                    self.error(format!(
                        "block end label '{}' does not match block name '{}' (IEEE 1800-2017 §9.3.4)",
                        l.name, expected
                    ));
                }
            }
        }
        label
    }

    /// True when the `begin`/`fork` at the cursor follows a `label :` prefix,
    /// which names the block (§9.3.5). Also true after a case-item label; an
    /// end label is then simply not checked.
    pub(super) fn after_block_label(&self) -> bool {
        self.pos >= 2
            && self.tokens[self.pos - 1].kind == TokenKind::Colon
            && matches!(
                self.tokens[self.pos - 2].kind,
                TokenKind::Identifier | TokenKind::EscapedIdentifier
            )
    }

    /// §9.3.4 / §27.3: only a named block may carry an end label.
    pub(super) fn unnamed_block_end_label(&mut self, label: &Identifier) {
        if crate::strict_checks() {
            self.diagnostics.push(crate::diagnostics::Diagnostic::error(
                format!(
                    "end label '{}' on an unnamed block; only a named block may have an \
                     end label (IEEE 1800-2017 §9.3.4)",
                    label.name
                ),
                label.span,
            ));
        }
    }

    /// Parse an optional `: <name>` end-label and, when SV-2023 is enabled,
    /// emit a diagnostic if the label disagrees with the enclosing decl's
    /// name (IEEE 1800-2023 §27.2.1).
    pub(super) fn parse_end_label_checked(&mut self, expected: &str) -> Option<Identifier> {
        let label = self.parse_end_label();
        if crate::is_sv2023() {
            if let Some(ref l) = label {
                if l.name != expected && l.name != "<e>" {
                    self.error(format!(
                        "end-label '{}' does not match declared name '{}' (IEEE 1800-2023 §27.2.1)",
                        l.name, expected
                    ));
                }
            }
        }
        label
    }

    /// Check if the current identifier begins a class-scope EXPRESSION
    /// rather than a type declaration. Walks the full `::`-chained scope
    /// prefix — `pkg::cls::member` (IEEE 1800-2017 §8.23) and
    /// `cls#(N)::member` (§8.25.1) — then classifies by what follows the
    /// chain: an identifier, directly or after balanced `[...]` groups or a
    /// `#(...)` specialization, means a TYPE declaration
    /// (`pkg::cls::TYPE var;`); anything else (`=`, `;`, `(`, `'`, `.`)
    /// means a scoped expression (`pkg::cls::member = 1;`).
    ///
    /// The walk used to stop after ONE `::` link, so a legal
    /// `pkg::cls::TYPE var;` statement looked like a scoped expression and
    /// was routed to the expression parser, which died on the trailing
    /// declarator.
    pub(super) fn peek_is_class_scope(&self) -> bool {
        if !self.at(TokenKind::Identifier) {
            return false;
        }
        let mut p = self.pos + 1;
        let mut guard = 0;
        loop {
            guard += 1;
            if guard > 512 {
                return true;
            }
            match self.tokens.get(p).map(|t| t.kind) {
                // `x ::` — the chain continues with the next link (which
                // may itself carry a `#(...)` before ITS `::`).
                Some(TokenKind::DoubleColon) => {
                    p += 1;
                    match self.tokens.get(p).map(|t| t.kind) {
                        Some(TokenKind::Identifier) => p += 1,
                        // Malformed (`pkg::;`) — let the expression path
                        // report it, as the old single-link walk did.
                        _ => return true,
                    }
                }
                // `x #(...)` — a specialization of the link just consumed.
                // `::` after it continues the chain (class scope,
                // `cls#(N)::member`); an identifier means a declaration
                // (`cls#(N) var;`); anything else is an expression.
                Some(TokenKind::Hash)
                    if self.tokens.get(p + 1).map(|t| t.kind) == Some(TokenKind::LParen) =>
                {
                    p = self.peek_past_balanced_parens(p + 1);
                    match self.tokens.get(p).map(|t| t.kind) {
                        Some(TokenKind::DoubleColon) => {}
                        Some(TokenKind::Identifier) => return false,
                        _ => return true,
                    }
                }
                // `Type var` — a declaration.
                Some(TokenKind::Identifier) => return false,
                // `Type [dims] var` — a declaration with packed dimensions
                // (§7.4.1: possibly several consecutive bracket groups).
                // Balance them all, then decide.
                Some(TokenKind::LBracket) => {
                    let mut depth: i32 = 0;
                    while p < self.tokens.len() {
                        match self.tokens[p].kind {
                            TokenKind::LBracket => depth += 1,
                            TokenKind::RBracket => {
                                depth -= 1;
                                if depth == 0 {
                                    p += 1;
                                    if self.tokens.get(p).map(|t| t.kind)
                                        != Some(TokenKind::LBracket)
                                    {
                                        break;
                                    }
                                    continue;
                                }
                            }
                            TokenKind::Eof => break,
                            _ => {}
                        }
                        p += 1;
                    }
                    return self.tokens.get(p).map(|t| t.kind) != Some(TokenKind::Identifier);
                }
                // `=`, `;`, `(`, `'`, `.`, … — a scoped expression.
                _ => return true,
            }
        }
    }

    /// Index just past the `)` matching the `(` at `open_idx` (or the end
    /// of the token stream if unbalanced). Pure lookahead helper.
    fn peek_past_balanced_parens(&self, open_idx: usize) -> usize {
        let mut p = open_idx;
        // Start at 0 so the `(` at `open_idx` itself brings the depth to 1;
        // starting at 1 double-counted it and the walk then overshot the
        // matching `)` (to the next `)` or EOF), misclassifying
        // `Alpha#(int) a;` as a scoped expression.
        let mut depth = 0;
        while p < self.tokens.len() {
            match self.tokens[p].kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => depth -= 1,
                _ => {}
            }
            p += 1;
            if depth == 0 {
                break;
            }
        }
        p
    }
}
