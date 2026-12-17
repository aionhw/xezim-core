//! IEEE 1800-2023 §8.20 and §26.3. A virtual signature can name a package
//! typedef directly or through its package. An identically spelled type in
//! another package can still make an override incompatible.

fn elaborate(src: &str) -> Result<(), String> {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_owned()],
        Some("top"),
        &[],
        &["top.sv".to_owned()],
        &[],
    )
    .map(|_| ())
}

#[test]
fn a_qualified_typedef_matches_its_unqualified_declaration() {
    elaborate(
        r#"
package original;
  typedef logic signed [63:0] field_t;
  typedef class payload;
  class base;
    virtual function field_t pack(input field_t value);
      return value;
    endfunction
    virtual task write(input field_t value);
    endtask
    virtual function void bind_payload(input payload value);
    endfunction
  endclass
  class payload;
  endclass
endpackage
package extension;
  class derived extends original::base;
    function original::field_t pack(input original::field_t value);
      return value + 1;
    endfunction
    task write(input original::field_t value);
    endtask
    function void bind_payload(input original::payload value);
    endfunction
  endclass
endpackage
module top;
  extension::derived d;
endmodule
"#,
    )
    .expect("matching formal and return types");
}

#[test]
fn the_package_scope_distinguishes_incompatible_typedefs() {
    let error = elaborate(
        r#"
package expected;
  typedef logic signed [15:0] field_t;
  class base;
    virtual function void pack(input field_t value);
    endfunction
  endclass
endpackage
package different;
  typedef logic signed [7:0] field_t;
endpackage
class derived extends expected::base;
  function void pack(input different::field_t value);
  endfunction
endclass
module top;
  derived d;
endmodule
"#,
    )
    .expect_err("different packed widths change the formal type");
    assert!(
        error.contains("argument 'value' type is incompatible"),
        "{error}"
    );
}
