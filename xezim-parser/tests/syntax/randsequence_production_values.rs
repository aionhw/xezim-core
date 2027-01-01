//! §18.17.7: a production's return value is read through an implicitly
//! declared variable of the same name in the enclosing production — an
//! array starting at 1 when the production appears multiple times,
//! including occurrences nested in `if`/`case`/`repeat` arms. §18.17.1:
//! a weighted alternative may carry a code block
//! (`add := 5 {return "+";}`), whose return is that alternative's value.

fn ast(source: &str) -> String {
    let result = sv_parser::parse(source);
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    format!("{:?}", result.source)
}

#[test]
fn if_else_occurrences_declare_implicit_array() {
    // `d` occurs in both arms, so the enclosing production declares
    // `int d[1:2]` and the following code block reads `d[1]`/`d[2]`.
    let ast = ast(r#"
module top;
  int d1, d2;
  initial begin
    randsequence (A)
      A: if (1) d(5) else d(20) {d1 = d[1]; d2 = d[2];};
      int d(int p): {return p;};
    endsequence
  end
endmodule
"#);
    assert!(ast.contains("Range"), "{ast}");
    // d1/d2 assignments plus the two return-value stores into d[1]/d[2].
    assert!(ast.matches("BlockingAssign").count() >= 4, "{ast}");
}

#[test]
fn weighted_alternative_code_block_returns_value() {
    // Each weighted alternative's code block returns the operator string;
    // before the fix the blocks were left unconsumed and no return store
    // was generated for them.
    let ast = ast(r#"
module top;
  string op;
  initial begin
    randsequence (M)
      M: operator {op = operator;};
      string operator: add := 5 {return "+";} | dec := 2 {return "-";};
      add:;
      dec:;
    endsequence
  end
endmodule
"#);
    assert!(ast.matches("StringLiteral").count() >= 2, "{ast}");
    assert!(ast.matches("RsReturn").count() >= 2, "{ast}");
}
