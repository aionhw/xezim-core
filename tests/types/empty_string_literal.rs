//! Issue #2029 #2: an empty string literal `""` is a packed array holding one
//! NUL byte — width 8 (§6.16), not a zero-width value. So `$bits("")` is 8,
//! and in a sized integral context `{"A",""}` is the 16-bit 8'h41 || 8'h00 =
//! 16'h4100 rather than the 8-bit string "A". (Verified byte-for-byte against
//! a reference simulator.)

use xezim_core::{
    ast::Description,
    elaborate::{Definition, elaborate_module},
    hasher::HashMap,
};

#[test]
fn empty_string_literal_is_one_nul_byte() {
    let parsed = xezim_core::parse_str(
        r#"
module top;
  localparam int BITS = $bits("");
  localparam bit[15:0] CB = {"A",""};
  localparam string CST = {"A",""};
  localparam bit[23:0] C3 = {"AB",""};
  localparam bit[7:0] E = "";
endmodule
"#,
    )
    .expect("parse");
    let Description::Module(module) = &parsed.source.descriptions[0] else {
        panic!("module");
    };
    let model =
        elaborate_module(Definition::Module(module), &HashMap::default()).expect("elaborate");
    // `$bits("")` is one byte.
    assert_eq!(model.parameters["BITS"].to_i64(), Some(8));
    // Integral contexts bit-concatenate string literals, each contributing
    // 8 bits per character (empty = 8'h00).
    assert_eq!(model.parameters["CB"].to_i64(), Some(0x4100));
    // A `string` target still text-concatenates (empty contributes nothing).
    let cst = &model.parameters["CST"];
    assert_eq!(cst.width, 8);
    assert_eq!(
        &cst.sv_string_bytes(),
        b"A",
        "\"A\" + \"\" text-concatenates to just \"A\""
    );
    assert_eq!(model.parameters["C3"].to_i64(), Some(0x414200));
    // Assigning "" to an 8-bit packed vector yields 8'h00.
    assert_eq!(model.parameters["E"].to_i64(), Some(0));
    assert_eq!(model.parameters["E"].width, 8);
}