//! §18.17.3: "The production associated with the first case-item
//! expression that matches the case expression is generated." A `case`
//! production item is not terminated by `;`, so the production
//! definitions after `endcase` must not be read as further items of the
//! enclosing rule — when they were, the arm's production was never
//! defined and the arm expanded to nothing.

#[test]
fn case_arm_production_defined_after_endcase_expands() {
    let source = r#"
module top;
  int d, x;
  initial begin
    d = 1;
    randsequence (S)
      S: case (d & 7) 1, 2: D; default: M; endcase
      D: {x = 1;};
      M: {x = 2;};
    endsequence
  end
endmodule
"#;
    let result = sv_parser::parse(source);
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let ast = format!("{:?}", result.source);
    // Both arm productions expand to their action blocks; before the fix
    // the matching arm was a Null statement and only the default arm's
    // assignment appeared.
    assert_eq!(ast.matches("BlockingAssign").count(), 3, "{ast}");
}
