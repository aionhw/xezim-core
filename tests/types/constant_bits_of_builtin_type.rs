//! §20.6.2: `$bits` of a built-in type given by its keyword is that type's size wherever a constant is needed.

use xezim_core::{
    ast::Description,
    elaborate::{Definition, elaborate_module},
    hasher::HashMap,
};

/// Elaborates `source`'s first module and gives its parameters' values by name.
fn parameters(source: &str) -> impl Fn(&str) -> Option<i64> {
    let parsed = xezim_core::parse_str(source).expect("parse");
    let Description::Module(module) = &parsed.source.descriptions[0] else {
        panic!("module");
    };
    let model =
        elaborate_module(Definition::Module(module), &HashMap::default()).expect("elaborate");
    move |name| model.parameters[name].to_i64()
}

#[test]
fn bits_of_type_keyword() {
    let p = parameters(
        r#"
module top;
  localparam BIT = $bits(bit), LOGIC = $bits(logic), REG = $bits(reg);
  localparam BYTE = $bits(byte), SHORTINT = $bits(shortint), INT = $bits(int);
  localparam INTEGER = $bits(integer), LONGINT = $bits(longint), TIME = $bits(time);
  localparam SHORTREAL = $bits(shortreal), REAL = $bits(real), REALTIME = $bits(realtime);
  localparam int TYPED = $bits(logic);
endmodule
"#,
    );
    for (name, bits) in [
        ("BIT", 1),
        ("LOGIC", 1),
        ("REG", 1),
        ("BYTE", 8),
        ("SHORTINT", 16),
        ("INT", 32),
        ("INTEGER", 32),
        ("LONGINT", 64),
        ("TIME", 64),
        ("SHORTREAL", 32),
        ("REAL", 64),
        ("REALTIME", 64),
        ("TYPED", 1),
    ] {
        assert_eq!(p(name), Some(bits), "{name}");
    }
}

#[test]
fn bits_of_type_keyword_in_expressions() {
    let p = parameters(
        r#"
module top;
  function automatic int count();
    count = 0;
    for (int i = 0; i < $bits(real); i++) count++;
  endfunction
  localparam SUM = $bits(logic) + 3;
  localparam PAREN = ($bits(logic));
  localparam CHOICE = $bits(logic) > 0 ? 7 : 9;
  localparam LOG2 = $clog2($bits(real));
  localparam CALL = count();
endmodule
"#,
    );
    for (name, value) in [
        ("SUM", 4),
        ("PAREN", 1),
        ("CHOICE", 7),
        ("LOG2", 6),
        ("CALL", 64),
    ] {
        assert_eq!(p(name), Some(value), "{name}");
    }
}
