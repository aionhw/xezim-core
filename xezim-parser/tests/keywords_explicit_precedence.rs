//! §22.14: an explicit `--keywords` choice is part of the effective
//! keyword set — it wins over the per-extension mode and over `-sv`
//! (which only lifts the `.v` default), and the cache key distinguishes
//! it from no choice even when it names the full latest set. The
//! setters are process-wide, so this file holds a single test that
//! walks the states in order.

use sv_parser::lexer::scanner::{
    LanguageMode, default_keywords_key, keywords_version_for_file, set_default_keywords,
    set_language_mode_override,
};
use sv_parser::lexer::{Lexer, TokenKind};

fn kind(word: &str, file: &str) -> TokenKind {
    Lexer::new_for_file(word, Some(file)).tokenize()[0].kind
}

#[test]
fn explicit_keywords_win_over_sv_and_key_the_cache() {
    // No choice: a `.v` file is Verilog-2005 (`int` a name, `uwire`
    // reserved), a `.sv` file SystemVerilog.
    let plain_key = default_keywords_key();
    assert_eq!(kind("int", "dut.v"), TokenKind::Identifier);
    assert_ne!(kind("uwire", "dut.v"), TokenKind::Identifier);
    assert_ne!(kind("int", "dut.sv"), TokenKind::Identifier);
    assert_eq!(
        keywords_version_for_file(Some("dut.v")).as_deref(),
        Some("1364-2005")
    );

    // `-sv` lifts the `.v` default.
    set_language_mode_override(Some(LanguageMode::SystemVerilog));
    assert_ne!(kind("int", "dut.v"), TokenKind::Identifier);
    set_language_mode_override(None);

    // An explicit `--keywords 1800-2023` reads a `.v` file as
    // SystemVerilog where no flag reads it as Verilog-2005, so the
    // cache key must differ from the no-choice key.
    set_default_keywords("1800-2023").unwrap();
    assert_ne!(kind("int", "dut.v"), TokenKind::Identifier);
    assert_ne!(
        default_keywords_key(),
        plain_key,
        "explicit 1800-2023 must not share the no-choice cache key"
    );

    // `-sv` never beats the explicit choice: under
    // `--keywords 1800-2005`, `checker`/`let` (1800-2009 words) stay
    // names with or without `-sv`.
    set_default_keywords("1800-2005").unwrap();
    assert_eq!(kind("checker", "dut.sv"), TokenKind::Identifier);
    set_language_mode_override(Some(LanguageMode::SystemVerilog));
    assert_eq!(kind("checker", "dut.sv"), TokenKind::Identifier);
    assert_eq!(kind("let", "dut.v"), TokenKind::Identifier);
    set_language_mode_override(None);
}
