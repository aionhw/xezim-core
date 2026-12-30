//! IEEE 1800-2023 §33.4 / A.1.5 configuration declarations.

use super::Parser;
use crate::ast::config::*;
use crate::ast::decl::ParamConnection;
use crate::diagnostics::Diagnostic;
use crate::lexer::token::TokenKind;

impl<'a> Parser<'a> {
    /// `config name; {localparam …;} design …; {rule;} endconfig [: name]`.
    pub(super) fn parse_config_declaration(&mut self) -> ConfigDeclaration {
        let start = self.current_span().start;
        self.bump(); // config
        let name = self.parse_identifier();
        self.expect(TokenKind::Semicolon);
        let mut localparams = Vec::new();
        while self.at(TokenKind::KwLocalparam) {
            localparams.push(self.parse_parameter_declaration());
            self.expect(TokenKind::Semicolon);
        }
        // §33.4.1.1: one design statement, before every rule.
        let mut design = Vec::new();
        if self.eat(TokenKind::KwDesign).is_some() {
            // parse_identifier reports an error without consuming an invalid
            // token. Only enter on a cell name and leave delimiters for recovery.
            while self.at(TokenKind::Identifier) || self.at(TokenKind::EscapedIdentifier) {
                design.push(self.parse_cell_ref());
            }
            self.expect(TokenKind::Semicolon);
        } else {
            self.error_here(format!(
                "configuration '{}' has no design statement (IEEE 1800-2023 §33.4.1.1)",
                name.name
            ));
        }
        let mut rules = Vec::new();
        while !self.at(TokenKind::KwEndconfig) && !self.at(TokenKind::Eof) {
            if self.at(TokenKind::KwDesign) {
                self.error_here(
                    "a configuration has one design statement, before its rules \
                     (IEEE 1800-2023 §33.4.1.1)",
                );
            }
            match self.parse_config_rule() {
                Some(rule) => rules.push(rule),
                None => self.skip_past_semicolon(),
            }
        }
        if self.eat(TokenKind::KwEndconfig).is_some() && self.eat(TokenKind::Colon).is_some() {
            let end = self.parse_identifier();
            if end.name != name.name {
                self.diagnostics.push(Diagnostic::error(
                    format!(
                        "end label '{}' does not match configuration '{}'",
                        end.name, name.name
                    ),
                    end.span,
                ));
            }
        }
        ConfigDeclaration {
            name,
            localparams,
            design,
            rules,
            span: self.span_from(start),
        }
    }

    fn parse_config_rule(&mut self) -> Option<ConfigRule> {
        let start = self.current_span().start;
        let selector = match self.current_kind() {
            TokenKind::KwDefault => {
                self.bump();
                ConfigSelector::Default
            }
            TokenKind::KwInstance => {
                self.bump();
                let mut path = vec![self.parse_identifier()];
                while self.eat(TokenKind::Dot).is_some() {
                    path.push(self.parse_identifier());
                }
                ConfigSelector::Instance(path)
            }
            TokenKind::KwCell => {
                self.bump();
                ConfigSelector::Cell(self.parse_cell_ref())
            }
            _ => {
                self.error_here(
                    "expected 'default', 'instance' or 'cell' in a configuration \
                     (IEEE 1800-2023 §33.4.1)",
                );
                return None;
            }
        };
        let expansion = match self.current_kind() {
            TokenKind::KwLiblist => {
                self.bump();
                let mut libs = Vec::new();
                while self.at(TokenKind::Identifier) {
                    libs.push(self.parse_identifier());
                }
                ConfigExpansion::Liblist(libs)
            }
            TokenKind::KwUse => {
                self.bump();
                ConfigExpansion::Use(self.parse_use_clause())
            }
            _ => {
                self.error_here("expected 'liblist' or 'use' (IEEE 1800-2023 §33.4.1)");
                return None;
            }
        };
        self.expect(TokenKind::Semicolon);
        Some(ConfigRule {
            selector,
            expansion,
            span: self.span_from(start),
        })
    }

    /// §33.4.1.6 / §33.4.3: `[lib.]cell`, a parameter list, or both, then
    /// `:config`.
    fn parse_use_clause(&mut self) -> UseClause {
        let cell = self
            .at(TokenKind::Identifier)
            .then(|| self.parse_cell_ref());
        let params = if self.at(TokenKind::Hash) {
            self.parse_instantiation_params().unwrap_or_default()
        } else if self.at(TokenKind::Dot) {
            self.parse_bare_named_params()
        } else {
            Vec::new()
        };
        let config = if self.eat(TokenKind::Colon).is_some() {
            if self.eat(TokenKind::KwConfig).is_none() {
                self.error_here("expected 'config' after ':' (IEEE 1800-2023 §33.4.1.6)");
            }
            true
        } else {
            false
        };
        if cell.is_none() && params.is_empty() {
            self.error_here("a use clause names a cell or parameters (IEEE 1800-2023 §33.4.1.6)");
        }
        UseClause {
            cell,
            params,
            config,
        }
    }

    /// `named_parameter_assignment {, named_parameter_assignment}` without
    /// the `#( )` around it (A.1.5).
    fn parse_bare_named_params(&mut self) -> Vec<ParamConnection> {
        let mut params = Vec::new();
        while self.eat(TokenKind::Dot).is_some() {
            let name = self.parse_identifier();
            self.expect(TokenKind::LParen);
            let value = (!self.at(TokenKind::RParen)).then(|| self.parse_param_value());
            self.expect(TokenKind::RParen);
            params.push(ParamConnection::Named { name, value });
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        params
    }

    fn parse_cell_ref(&mut self) -> CellRef {
        let first = self.parse_identifier();
        if self.at(TokenKind::Dot) && self.peek_kind() == TokenKind::Identifier {
            self.bump();
            let cell = self.parse_identifier();
            CellRef {
                library: Some(first),
                cell,
            }
        } else {
            CellRef {
                library: None,
                cell: first,
            }
        }
    }

    fn error_here(&mut self, message: impl Into<String>) {
        let span = self.current_span();
        self.diagnostics.push(Diagnostic::error(message, span));
    }

    fn skip_past_semicolon(&mut self) {
        while !self.at(TokenKind::Semicolon)
            && !self.at(TokenKind::KwEndconfig)
            && !self.at(TokenKind::Eof)
        {
            self.bump();
        }
        self.eat(TokenKind::Semicolon);
    }
}
