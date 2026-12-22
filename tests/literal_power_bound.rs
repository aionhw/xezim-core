//! A bound of literals folds without a parameter table (§11.4.3, §11.4.6),
//! such as the `2**3-1` of a compiled function's local `logic [2**3-1:0] l`.
use xezim_core::Value;
use xezim_core::ast::Description;
use xezim_core::ast::decl::ParameterKind;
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
  parameter int D = 4'b1010 ==? 4'b10xx,
  parameter int E = 4'b1010 !=? 4'b10xx,
  parameter int F = 2 ** 4'bx,
  parameter int G = 2 ** N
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
        let (known, unknown) = values.split_at(5);
        assert_eq!(known, [Some(7), Some(-5), Some(0), Some(1), Some(0)]);
        assert_eq!(unknown, [None, None]);
    }
}
