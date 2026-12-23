//! §27.4, §6.21: in a generate-for iteration the genvar is a localparam of
//! the block, so a process local declared with it (`bit [k-1:0] a;`) has
//! the iteration's width. The local's type kept the bare genvar, which
//! named nothing once the iteration was flattened, so it was 1 bit wide.

use xezim_core::ast::stmt::{Statement, StatementKind};

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".into()],
        &[],
    )
    .unwrap_or_else(|e| panic!("{e}\n{src}"))
    .1
}

/// The packed width of each process local `stmt` declares, by name.
fn local_widths(m: &xezim_core::ElaboratedModule, stmt: &Statement, out: &mut Vec<(String, u32)>) {
    match &stmt.kind {
        StatementKind::SeqBlock { stmts, .. } => {
            stmts.iter().for_each(|s| local_widths(m, s, out));
        }
        StatementKind::VarDecl {
            data_type,
            declarators,
            ..
        } => {
            let w = xezim_core::elaborate::resolve_type_width(
                data_type,
                Some(&m.parameters),
                Some(&m.typedefs),
            );
            out.extend(declarators.iter().map(|d| (d.name.name.clone(), w)));
        }
        _ => {}
    }
}

#[test]
fn genvar_sized_process_locals_take_the_iteration_value() {
    let src = "\
module top;
  for (genvar k = 4; k <= 5; k++) begin : g
    initial begin
      bit [k-1:0] a;
      logic [2*k:0] b;
      bit [k-1:0][1:0] c;
      a = '1;
    end
  end
endmodule
";
    let m = elaborate(src);
    let mut got = Vec::new();
    for ib in &m.initial_blocks {
        local_widths(&m, &ib.stmt, &mut got);
    }
    got.sort();
    assert_eq!(
        got,
        [
            ("a".to_string(), 4),
            ("a".to_string(), 5),
            ("b".to_string(), 9),
            ("b".to_string(), 11),
            ("c".to_string(), 8),
            ("c".to_string(), 10),
        ],
        "{got:?}"
    );
}
