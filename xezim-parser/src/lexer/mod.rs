//! Lexer module.

pub mod scanner;
pub mod stream;
pub mod token;

pub use scanner::LanguageMode;
pub use scanner::Lexer;
pub use stream::{TokenIter, TokenStream};
pub use token::{OwnedToken, Token, TokenKind};
