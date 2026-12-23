//! IEEE 1800-2023 §6.19.6, §12.7.1: a variable is in scope in its own
//! initializer (`Colors c = c.first;`), in a block and in a `for` loop's
//! declaration. A constant is not, and neither is any later name.

fn elaborate(body: &str) -> Result<(), String> {
    let src = format!(
        "module top; typedef enum {{ red, green }} Colors; initial begin {body} end endmodule"
    );
    xezim_core::parse_and_elaborate_multi(&[src], Some("top"), &[], &["top.sv".to_string()], &[])
        .map(|_| ())
        .map_err(|e| e.to_string())
}

#[test]
fn a_variable_may_name_itself() {
    elaborate("for (Colors c = c.first(); c != green; c = c.next()) ;").expect("for loop");
    elaborate("automatic Colors c = c.first;").expect("block variable");
    elaborate("for (int x = x; x < 1; x++) ;").expect("plain loop variable");
    elaborate("automatic int x = x + 1;").expect("plain block variable");
}

#[test]
fn other_names_stay_undeclared() {
    for (body, name) in [
        ("for (int i = j; i < 2; i++) ;", "j"),
        ("for (int i = j, int j = 0; i < 2; i++) ;", "j"),
        ("for (int i = 0; i < 2; i++) ; $display(i);", "i"),
        ("localparam int P = P;", "P"),
    ] {
        let err = elaborate(body)
            .err()
            .unwrap_or_else(|| panic!("`{body}` was accepted"));
        assert!(
            err.contains(&format!("Undeclared identifier '{name}'")),
            "`{body}`: {err}"
        );
    }
}
