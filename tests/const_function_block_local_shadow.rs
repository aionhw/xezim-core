//! §13.4.1, §9.3.4: a declaration in a named block of a constant function
//! lives only in that block. A block local named like an input (`integer x;`
//! inside `begin : blk`) shadows it there and leaves the input as it was
//! after the block. The constant evaluator kept one flat map of locals, so
//! the block's `x = 7` overwrote the input and `P = f(1)` was 8, not 2.

fn param(src: &str, name: &str) -> Option<u64> {
    let (_, m) = xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("r"),
        &[],
        &["r.sv".to_string()],
        &[],
    )
    .expect("elaborate");
    m.parameters.get(name).and_then(|v| v.to_u64())
}

#[test]
fn block_local_shadows_an_input_only_inside_the_block() {
    let src = r#"
module r;
  function integer f(input integer x);
    begin
      begin : blk
        integer x;
        x = 7;
      end
      f = x + 1;
    end
  endfunction
  localparam P = f(1);
endmodule
"#;
    assert_eq!(param(src, "P"), Some(2));
}

#[test]
fn block_local_reads_its_own_value_inside_the_block() {
    let src = r#"
module r;
  function automatic int f(input int x);
    int y;
    begin : blk
      int x;
      x = 7;
      y = x;
    end
    return x * 10 + y;
  endfunction
  localparam P = f(1);
endmodule
"#;
    assert_eq!(param(src, "P"), Some(17));
}
