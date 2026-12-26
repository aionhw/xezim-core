//! IEEE 1800-2023 §8.25, §23.10: a typedef in an instantiated module
//! specializes a class with the parameters of that instance.

use xezim_core::ast::types::DataType;

#[test]
fn typedef_arguments_take_the_values_of_the_instance() {
    let src = r#"module m #(parameter int W = 16, parameter type T = logic [4:0], parameter string S = "m");
  class c #(int N = 1); endclass
  class t #(type U = int); endclass
  class g #(string X = "d"); endclass
  typedef c #(W + 1) c1; typedef t #(T) tt; typedef g #({S, "!"}) gs;
  c1 a; tt b; gs d;
endmodule
module top; m u(); m #(8, logic [8:0], "n") v(); endmodule"#;
    let design = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["typedefs.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    let argument = |name: &str| match &design.typedef_types[name] {
        DataType::TypeReference { type_args, .. } => format!("{:?}", type_args[0].kind),
        other => panic!("{name} is {other:?}"),
    };
    for (name, want) in [
        ("u.c1", "\"17\""),
        ("v.c1", "\"9\""),
        ("u.gs", "\"m!\""),
        ("v.gs", "\"n!\""),
        ("u.tt", "IntegerVector"),
        ("v.tt", "IntegerVector"),
    ] {
        assert!(argument(name).contains(want), "{name}: {}", argument(name));
    }
}
