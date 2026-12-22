//! IEEE 1800-2023 §26.3, §9.3.4: a package import is a block item
//! declaration. `import p::cfg;` (or `import p::*;`) inside a begin-end block
//! makes `cfg` visible from there to the end of the block, also in a module
//! that is instantiated or one of several tops. The parser dropped the
//! import, so the name was bound upward and `cfg #(int)::hello(1)` was an
//! undeclared identifier in an instantiated module.

fn elaborate(source: &str, top: Option<&str>) -> Result<(), String> {
    xezim_core::parse_and_elaborate_multi(
        &[source.to_string()],
        top,
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .map(|_| ())
}

const PKG: &str = r#"
package p;
  class cfg #(type T = int);
    static function void hello(T v); $display("hello %0d", v); endfunction
  endclass
  class plain;
    static function void hi(int v); $display("hi %0d", v); endfunction
  endclass
endpackage
"#;

#[test]
fn explicit_block_import_in_an_instantiated_module() {
    let src = format!(
        "{PKG}
module a;
  initial begin
    import p::cfg;
    import p::plain;
    plain::hi(2);
    cfg #(int)::hello(1);
  end
endmodule
module top;
  a u();
endmodule
"
    );
    elaborate(&src, Some("top")).expect("block import is visible in the block");
}

#[test]
fn wildcard_block_import_with_two_tops() {
    let src = format!(
        "{PKG}
module a;
  initial begin
    import p::*;
    cfg #(int)::hello(1);
  end
endmodule
module b;
  int x;
endmodule
"
    );
    elaborate(&src, None).expect("wildcard block import is visible in the block");
}

#[test]
fn block_import_is_not_visible_outside_its_block() {
    let src = format!(
        "{PKG}
module a;
  initial begin
    import p::cfg;
    cfg #(int)::hello(1);
  end
  initial cfg #(int)::hello(2);
endmodule
module top;
  a u();
endmodule
"
    );
    let err = elaborate(&src, Some("top")).expect_err("no import in the second block");
    assert!(err.contains("Undeclared identifier 'cfg'"), "{err}");
    assert!(err.contains("top.sv:16:"), "the error is at the second block: {err}");
}
