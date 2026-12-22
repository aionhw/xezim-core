//! §20.11: an elaboration system task (`$fatal`, `$error`, `$warning`,
//! `$info`) written as a module or generate item is kept by the parser and
//! recorded by elaboration where the design takes it: in each instance, and
//! in each generate block the expansion selects, with its scope and its
//! constant arguments folded in that scope.

use xezim_core::ElaboratedModule;
use xezim_core::ast::expr::{ExprKind, Expression, NumberBase, NumberLiteral};

fn elaborate(src: &str, top: &str) -> ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some(top),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1
}

/// A string argument as written, an integer one as its decimal value.
fn arg_text(e: &Expression) -> String {
    match &e.kind {
        ExprKind::StringLiteral(s) => s.clone(),
        ExprKind::Number(n) if matches!(**n, NumberLiteral::Integer { .. }) => {
            let NumberLiteral::Integer { base, value, .. } = &**n else { unreachable!() };
            let radix = match base {
                NumberBase::Decimal => 10,
                NumberBase::Binary => 2,
                NumberBase::Octal => 8,
                NumberBase::Hex => 16,
            };
            let digits: String = value.chars().filter(|c| *c != '_').collect();
            i64::from_str_radix(&digits, radix)
                .map(|v| v.to_string())
                .unwrap_or(digits)
        }
        other => format!("{other:?}"),
    }
}

fn tasks(m: &ElaboratedModule) -> Vec<(String, String, Vec<String>)> {
    m.elab_system_tasks
        .iter()
        .map(|t| {
            (
                t.name.clone(),
                t.scope.clone(),
                t.args.iter().map(arg_text).collect(),
            )
        })
        .collect()
}

#[test]
fn selected_generate_blocks_and_instances_record_their_tasks() {
    let src = r#"
module m #(parameter W = 3) ();
  for (genvar i = 0; i < W; i++) begin : L
    if (i == 0) begin : c0
      $info("i=0 branch");
    end else begin : c
      $info("i=%0d branch", i);
    end
  end
  if (W == 1) begin : e
    $warning("W is 1");
  end
endmodule
module t;
  m #(3) u();
  $info("top info");
endmodule
"#;
    let got = tasks(&elaborate(src, "t"));
    let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    assert_eq!(
        got,
        vec![
            ("$info".into(), "".into(), s(&["top info"])),
            ("$info".into(), "u.L[0].c0".into(), s(&["i=0 branch"])),
            ("$info".into(), "u.L[1].c".into(), s(&["i=%0d branch", "1"])),
            ("$info".into(), "u.L[2].c".into(), s(&["i=%0d branch", "2"])),
        ]
    );
}

#[test]
fn unselected_block_records_nothing() {
    let src = r#"
module t;
  localparam N = 3;
  if (N != 3) begin : chk
    $error("N must be 3");
  end
endmodule
"#;
    assert!(elaborate(src, "t").elab_system_tasks.is_empty());
}
