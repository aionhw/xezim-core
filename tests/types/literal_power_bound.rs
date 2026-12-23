//! A bound of literals folds without a parameter table (§11.4.3),
//! such as the `2**3-1` of a compiled function's local `logic [2**3-1:0] l`.
use xezim_core::Value;
use xezim_core::ast::Description;
use xezim_core::ast::decl::ParameterKind;
use xezim_core::ast::types::{DataType, PackedDimension};
use xezim_core::elaborate::const_eval_i64_with_params;
use xezim_core::hasher::HashMap;

#[test]
fn literal_bounds_fold_without_parameters() {
    let parsed = xezim_core::parse(
        r#"
module m #(
  parameter int A = 2**3-1,
  parameter int B = 4'sd3 ** 3,
  parameter int C = 2 ** -1,
  parameter int D = 2 ** 4'bx,
  parameter int E = 2 ** N,
  parameter int F = 2 ** (N ==? 0)
);
endmodule
"#,
    );
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let Description::Module(m) = &parsed.source.descriptions[0] else {
        panic!("expected a module");
    };
    let empty: HashMap<String, Value> = HashMap::default();
    for params in [None, Some(&empty)] {
        let values: Vec<Option<i64>> = m
            .params
            .iter()
            .map(|p| match &p.kind {
                ParameterKind::Data { assignments, .. } => {
                    const_eval_i64_with_params(assignments[0].init.as_ref().unwrap(), params)
                }
                _ => panic!("expected a value parameter"),
            })
            .collect();
        let (known, unknown) = values.split_at(3);
        assert_eq!(known, [Some(7), Some(-5), Some(0)]);
        assert_eq!(unknown[..2], [None, None]);
        if params.is_none() {
            assert_eq!(unknown[2], None);
        }
    }
}

/// §6.20.2, §23.10: a power of a parameter waits for the instance's own value,
/// not the value the parent has under the same name.
#[test]
fn a_power_of_a_parameter_uses_the_instances_value() {
    let source = r#"
module child #(parameter int N = 1); localparam logic [2**N-1:0] P = '1; endmodule
module top; parameter int N = 2; child #(.N(3)) u(); endmodule
"#;
    let design = xezim_core::parse_and_elaborate_multi(
        &[source.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    let declared = design.param_decl_types.get("u.P").expect("declared type");
    let DataType::IntegerVector { dimensions, .. } = declared else {
        panic!("expected a vector");
    };
    let [PackedDimension::Range { left, .. }] = &dimensions[..] else {
        panic!("expected one range");
    };
    let none: Option<&HashMap<String, Value>> = None;
    assert_eq!(const_eval_i64_with_params(left, none), Some(7));
}
