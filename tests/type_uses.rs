//! IEEE 1800-2023 §6.18, §8.18, §8.27: a type is declared before it is used,
//! and a `local` or `protected` one is used where it is visible.

fn verdict(src: &str) -> Result<(), String> {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        None,
        &[],
        &["types.sv".to_string()],
        &[],
    )
    .map(|_| ())
}

#[test]
fn a_type_used_before_its_declaration_is_an_error() {
    for src in [
        "module top; initial C::go(); class C; static function void go(); endfunction endclass endmodule",
        "C c; class C; endclass module top; endmodule",
        "module top; C c; class C; int i; endclass endmodule",
        "package p; C c; class C; endclass endpackage module top; endmodule",
        "class O; I i; class I; endclass endclass module top; endmodule",
        "module top; w_t w; typedef logic [7:0] w_t; endmodule",
        "module top; typedef C c_t; class C; endclass endmodule",
        "class G #(type T = int); endclass module top; G #(C) g; class C; endclass endmodule",
        "module top; struct { C c; } s; class C; endclass endmodule",
        "module top; int m[k_t]; typedef byte k_t; endmodule",
        "module top; int i = C::s; class C; static int s = 1; endclass endmodule",
        "module top; function e_t f(); return A; endfunction typedef enum {A} e_t; endmodule",
    ] {
        let got = verdict(src);
        assert!(
            got.as_ref().is_err_and(|m| m.contains("before it is declared")),
            "{src}: {got:?}"
        );
    }
}

#[test]
fn a_type_that_an_earlier_declaration_supplies_is_legal() {
    for src in [
        // A forward typedef, of the class or without a kind.
        "typedef class C; C c; class C; endclass module top; endmodule",
        "module top; typedef t; t v; typedef int t; endmodule",
        // An outer scope, an import or a base class has the name already.
        "typedef int t; module top; t v; typedef byte t; endmodule",
        "package p; typedef int t; endpackage module top; import p::t; t v; endmodule",
        "class B; typedef int t; endclass class D extends B; t v; endclass module top; endmodule",
        "class C #(type T = int); T v; endclass module top; C #(byte) c; endmodule",
        // A class names itself, and a forward declaration makes the qualifier visible.
        "class C; C next; static C all[$]; endclass module top; C c; endmodule",
        "module top; typedef class C; initial C::go(); class C; static function void go(); endfunction endclass endmodule",
        // A definition is not a type.
        "module top; s u(); endmodule module s; endmodule",
    ] {
        assert_eq!(verdict(src), Ok(()), "{src}");
    }
}

#[test]
fn a_hidden_typedef_is_visible_in_its_class() {
    const C: &str = "class C; local typedef int l_t; protected typedef byte p_t; l_t a; p_t b;
        function void f(); l_t x; C::p_t y; endfunction endclass\n";
    for (hidden, src) in [
        ("local", "module top; C::l_t x; endmodule"),
        ("protected", "module top; C::p_t x; endmodule"),
        ("local", "class D extends C; l_t x; endclass module top; endmodule"),
        ("local", "class D extends C; function C::l_t f(); return 0; endfunction endclass module top; endmodule"),
    ] {
        let got = verdict(&format!("{C}{src}"));
        assert!(
            got.as_ref().is_err_and(|m| m.contains(&format!("is a {hidden} type of class 'C'"))),
            "{src}: {got:?}"
        );
    }
    for src in [
        "class D extends C; p_t x; C::p_t y; endclass module top; endmodule",
        "class D extends C; typedef int l_t; l_t x; endclass module top; endmodule",
        "typedef int l_t; module top; l_t x; endmodule",
        "module top; C c; endmodule",
    ] {
        assert_eq!(verdict(&format!("{C}{src}")), Ok(()), "{src}");
    }
}
