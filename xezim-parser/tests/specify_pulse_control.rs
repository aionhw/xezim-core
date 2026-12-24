//! IEEE 1800-2023 §30.7: the pulse controls of a specify block. They were
//! skipped, and a `specparam` list holding a `PATHPULSE$` pair was dropped
//! with its other parameters.

use sv_parser::ast::decl::{ModuleItem, PULSE_ONDETECT, PULSE_SHOWCANCELLED, SpecifyBlock};
use sv_parser::ast::{Description, expr::ExprKind};

/// The specify block of the module in `src`, and its `specparam` names.
fn specify(src: &str) -> (SpecifyBlock, Vec<String>) {
    let result = sv_parser::parse(src);
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let Some(Description::Module(m)) = result.source.descriptions.first() else {
        panic!("module expected");
    };
    let mut names = Vec::new();
    let mut block = None;
    for i in &m.items {
        match i {
            ModuleItem::SpecifyBlock(sb) => block = Some(sb.clone()),
            ModuleItem::LocalparamDeclaration(pd) => {
                if let sv_parser::ast::decl::ParameterKind::Data { assignments, .. } = &pd.kind {
                    names.extend(assignments.iter().map(|a| a.name.name.to_string()));
                }
            }
            _ => {}
        }
    }
    (block.expect("specify block"), names)
}

/// The limits of each path as source numbers.
fn limits(sb: &SpecifyBlock) -> Vec<Vec<u64>> {
    let value = |e: &sv_parser::ast::expr::Expression| match &e.kind {
        ExprKind::Number(n) => match n.as_ref() {
            sv_parser::ast::expr::NumberLiteral::Integer { value, .. } => value.parse().unwrap(),
            other => panic!("{other:?}"),
        },
        other => panic!("{other:?}"),
    };
    sb.paths
        .iter()
        .map(|p| p.pulse_limits.iter().map(value).collect())
        .collect()
}

#[test]
fn pathpulse_limits_follow_the_standards_example() {
    // §30.7.1: a named limit covers every path of the declaration whose first
    // terminals it names, a plain `PATHPULSE$` the rest, one that names other
    // terminals is ignored. The declaration's other parameter stays.
    let (sb, names) = specify(
        "module m(input clk, data, clr, pre, output q);
           specify
             (clk => q) = 12;
             (data => q) = 10;
             (clr, pre *> q) = 4;
             specparam PATHPULSE$clk$q = (2, 9), tp = 5, PATHPULSE$clr$q = (0:0:1, 4),
                       PATHPULSE$pre$q = (7), PATHPULSE$ = 3;
           endspecify
         endmodule",
    );
    assert_eq!(limits(&sb), [vec![2, 9], vec![3, 3], vec![0, 4]]);
    assert_eq!(names, ["tp"]);
}

#[test]
fn pulse_styles_belong_to_the_outputs_they_name() {
    let (sb, _) = specify(
        "module m(input a, output x, y, z);
           specify
             showcancelled x, y;
             pulsestyle_ondetect y;
             noshowcancelled x;
             pulsestyle_onevent z;
             (a *> x, y) = 5;
             (a => z) = 5;
           endspecify
         endmodule",
    );
    assert_eq!(
        sb.paths[0].pulse_styles,
        [0, PULSE_ONDETECT | PULSE_SHOWCANCELLED]
    );
    assert!(sb.paths[1].pulse_styles.is_empty());
    assert!(sb.paths[1].pulse_limits.is_empty());
}

/// The tokens of earlier module items are released while a long module is
/// parsed; the look-ahead for `PATHPULSE$` started from the first token and
/// panicked in a specify block more than 4096 tokens into the source.
#[test]
fn a_specparam_far_into_the_source_is_read() {
    let wires: String = (0..3000).map(|i| format!("wire w{i};\n")).collect();
    let src = format!(
        "module m(input a, output y);\n{wires}specify\n\
         specparam T = 3;\nspecparam PATHPULSE$ = (1, 2), U = 4;\n(a => y) = T;\n\
         endspecify\nendmodule\n"
    );
    let (_, names) = specify(&src);
    assert_eq!(names, ["T", "U"]);
}
