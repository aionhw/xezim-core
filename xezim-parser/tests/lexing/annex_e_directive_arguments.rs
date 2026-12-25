//! IEEE 1800-2023 Annex E.2, E.3 (informative): `default_decay_time` takes
//! an integer, a real or `infinite`, and `default_trireg_strength` an
//! integer. The argument reached the parser as a stray token, so a source
//! using either directive failed to parse.

use sv_parser::parse;

#[test]
fn annex_e_directives_with_arguments_parse() {
    for directive in [
        "`default_decay_time 10",
        "`default_decay_time 2.5",
        "`default_decay_time infinite",
        "`default_trireg_strength 10",
        "`delay_mode_zero",
        "`delay_mode_unit",
        "`delay_mode_path",
        "`delay_mode_distributed",
    ] {
        let src = format!("{directive}\nmodule m; trireg t; endmodule\n");
        let r = parse(&src);
        assert!(r.errors.is_empty(), "{directive}: {:?}", r.errors);
        assert_eq!(r.source.descriptions.len(), 1, "{directive}");
    }
}

#[test]
fn code_after_the_argument_is_kept() {
    let r = parse("`default_decay_time 10 module m; endmodule\n");
    assert!(r.errors.is_empty(), "{:?}", r.errors);
    assert_eq!(r.source.descriptions.len(), 1);
}

#[test]
fn the_argument_and_following_source_expand_macros() {
    let r = parse(
        "`define DECAY 10\n`define TOP m\n`default_decay_time `DECAY module `TOP; endmodule\n",
    );
    assert!(r.errors.is_empty(), "{:?}", r.errors);
    assert!(matches!(&r.source.descriptions[..],
        [sv_parser::ast::Description::Module(m)] if m.name.name == "m"));
}

/// Annex E.4–E.7: a delay mode directive applies to the design elements
/// declared after it, until another one or `resetall`.
#[test]
fn delay_mode_directives_mark_the_modules_after_them() {
    let mut pp = sv_parser::preprocessor::Preprocessor::new();
    pp.preprocess(
        "module before; endmodule\n\
         `delay_mode_zero\n\
         module z1; endmodule\n\
         module z2; endmodule\n\
         `delay_mode_unit module u1; endmodule\n\
         `delay_mode_path\n\
         module p1; endmodule\n\
         `delay_mode_distributed\n\
         module d1; endmodule\n\
         `resetall\n\
         module after; endmodule\n",
    );
    assert!(pp.errors().is_empty(), "{:?}", pp.errors());
    let mut got: Vec<(&str, u8)> =
        pp.module_delay_modes.iter().map(|(k, v)| (k.as_str(), *v)).collect();
    got.sort();
    assert_eq!(got, [("d1", 3), ("p1", 4), ("u1", 2), ("z1", 1), ("z2", 1)]);
}
