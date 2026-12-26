//! Integration tests linked together to share one test executable.

mod annex_e_directive_arguments;
mod compact_tokens;
mod directive_word_boundary;
mod literal_macro_udp_whitespace;
mod literal_validation;
mod macro_empty_actual;
mod string_quotes_in_macro_arguments;
mod macro_in_string_literal;
mod macro_stringify_chain;
mod non_ascii_source_text;
mod pragma_protect_begin;
mod pragma_protect_keywords;
mod preprocessor_bulk_copy;
mod preprocessor_diagnostic_location;
mod source_map_locations;
mod undefined_macro_recovery;
