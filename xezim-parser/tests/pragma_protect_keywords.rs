//! IEEE 1800-2023 §22.11, §34.3, §34.5.3, §34.5.4: `begin_protected` and
//! `end_protected` are found among the comma-separated pragma expressions of
//! a `protect` pragma, not only as its first keyword.

use sv_parser::preprocessor::Preprocessor;

fn envelope(begin: &str, end: &str) -> String {
    format!(
        "module m;\n`pragma protect {begin}\n`pragma protect data_block\naW5jb3JyZWN0\n`pragma protect {end}\nwire after;\nendmodule\n"
    )
}

#[test]
fn begin_and_end_protected_after_other_expressions() {
    for (begin, end) in [
        ("begin_protected", "end_protected"),
        (
            "data_method = \"aes128-cbc\", begin_protected",
            "end_protected, reset",
        ),
        (
            "encoding = (enctype = \"base64\", bytes = 9), begin_protected",
            "author = \"a, b\", end_protected",
        ),
        ("begin_protected,encrypt_agent = \"x\"", "end_protected"),
    ] {
        assert_eq!(
            Preprocessor::new().preprocess(&envelope(begin, end)),
            "module m;\n\n\n\n\nwire after;\nendmodule\n",
            "{begin} / {end}"
        );
    }
}

#[test]
fn a_keyword_inside_a_value_does_not_open_an_envelope() {
    for begin in [
        "author = \"begin_protected\"",
        "encoding = (enctype = \"base64\", begin_protected)",
        "begin_protectedx",
    ] {
        let src = format!("module m;\n`pragma protect {begin}\nwire kept;\nendmodule\n");
        assert_eq!(
            Preprocessor::new().preprocess(&src),
            "module m;\n\nwire kept;\nendmodule\n",
            "{begin}"
        );
    }
}
