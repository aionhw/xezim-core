//! IEEE 1800-2023 §6.21, §8.12, §11.9: a process's local that shares its name
//! with another variable of the module is renamed. The object a shallow copy
//! copies, and the member value of a tagged union expression, follow it.

use std::collections::HashSet;
use xezim_core::elaborate::rename_process_shadowed_locals;

/// The `initial` block with its local `a` renamed, as text.
fn renamed(body: &str) -> String {
    let src = format!(
        "module top;
           class item; int n; endclass
           typedef union tagged {{ int I; int J; }} un_t;
           initial begin {body} end
         endmodule"
    );
    let (_, elab) = xezim_core::parse_and_elaborate_multi(
        &[src],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .unwrap_or_else(|e| panic!("{body}: {e}"));
    let taken = HashSet::from(["a".to_string()]);
    let stmt = rename_process_shadowed_locals(&elab.initial_blocks[0].stmt, &taken, "p0")
        .expect("the local is renamed");
    format!("{stmt:?}")
}

#[test]
fn operands_follow_a_renamed_local() {
    for body in [
        "automatic item a = new; automatic item d; d = a;",
        "automatic item a = new; automatic item d; d = new a;",
        "automatic item a = new; automatic item d = new a;",
        "automatic item a[2]; automatic item d; d = new a[1];",
        "automatic int a = 1; automatic un_t u; u = tagged I (a);",
        "automatic int a = 1; automatic un_t u; u = tagged I a;",
    ] {
        let text = renamed(body);
        assert_eq!(
            text.matches(r#"name: "a__shadow_p0""#).count(),
            2,
            "{body}: {text}"
        );
        assert!(!text.contains(r#"name: "a""#), "{body}: {text}");
    }
}
