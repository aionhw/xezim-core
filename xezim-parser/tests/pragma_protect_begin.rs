//! IEEE 1800-2023 §34.2, §34.3.1, §34.5.1–§34.5.4 encryption and decryption envelopes.

use std::path::Path;
use sv_parser::{ast::Span, preprocessor::Preprocessor};

#[test]
fn bare_envelope_preserves_text_and_physical_lines() {
    let src = "module m;\n`pragma protect begin\nwire kept;\n`pragma protect end\nendmodule\n";
    let mut pp = Preprocessor::new();
    let text = pp.preprocess_file(src, Some(Path::new("envelope.sv")));
    assert_eq!(text, "module m;\n\nwire kept;\n\nendmodule\n");
    let map = pp.take_line_map().expect("line map");
    let offset = text.find("kept").expect("preserved declaration");
    assert_eq!(
        map.location_string(&text, Span::from_usize(offset, offset + 4))
            .as_deref(),
        Some("envelope.sv:3:6")
    );
}

#[test]
fn compound_and_mixed_envelopes_preserve_text() {
    for begin in ["key_method=\"rsa\", begin", "begin"] {
        let src = format!(
            "module m;\n`pragma protect {begin}\nwire kept;\n`pragma protect end, reset\nendmodule\n"
        );
        assert_eq!(
            Preprocessor::new().preprocess(&src),
            "module m;\n\nwire kept;\n\nendmodule\n"
        );
    }
}

#[test]
fn plaintext_around_encrypted_payload_is_preserved() {
    let src = r#"module m;
`pragma protect begin
wire before_payload;
`pragma protect begin_protected
`pragma protect encoding = (enctype = "base64", bytes = 9)
`pragma protect data_block
aW5jb3JyZWN0
`pragma protect end_protected
wire after_payload;
`pragma protect end
endmodule
"#;
    assert_eq!(
        Preprocessor::new().preprocess(src),
        "module m;\n\nwire before_payload;\n\n\n\n\n\nwire after_payload;\n\nendmodule\n"
    );
}

#[test]
fn encrypted_envelope_retains_blank_lines() {
    let src = r#"module m;
`pragma protect begin_protected
`pragma protect encoding = (enctype = "base64", bytes = 9)
`pragma protect data_block
aW5jb3JyZWN0

`pragma protect end_protected
endmodule
"#;
    assert_eq!(
        Preprocessor::new().preprocess(src),
        "module m;\n\n\n\n\n\n\nendmodule\n"
    );
}

#[test]
fn bare_end_does_not_close_encrypted_envelope() {
    let src = r#"module m;
`pragma protect begin_protected
aW5jb3JyZWN0
`pragma protect end
!!! still encrypted !!!
`pragma protect end_protected
wire after;
endmodule
"#;
    assert_eq!(
        Preprocessor::new().preprocess(src),
        "module m;\n\n\n\n\n\nwire after;\nendmodule\n"
    );
}
