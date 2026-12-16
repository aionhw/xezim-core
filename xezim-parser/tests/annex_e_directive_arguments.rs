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
