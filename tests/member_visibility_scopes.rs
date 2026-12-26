//! IEEE 1800-2023 §8.18: a `local` member is visible in its class and a
//! `protected` one in the classes derived from it too, in every place that can
//! name it: an instance, an interface, a constraint, a body outside its class
//! and a derived class that names it alone.

fn elaborate(design: &str) -> Result<(), String> {
    const BASE: &str = "class C; local rand int i; protected int p; int pub; C link;
        local function int f(); return i; endfunction
        function bit same(C o); return o.i == i && o.f() == f(); endfunction endclass\n";
    xezim_core::parse_and_elaborate_multi(
        &[format!("{BASE}{design}")],
        Some("top"),
        &[],
        &["t.sv".to_string()],
        &[],
    )
    .map(|_| ())
}

fn rejected(cases: &[(&str, &str)]) {
    for (design, member) in cases {
        let got = elaborate(design);
        let want = format!("member '{member}'");
        assert!(got.as_ref().is_err_and(|m| m.contains(&want)), "{design}: {got:?}");
    }
}

fn accepted(designs: &[&str]) {
    for design in designs {
        assert_eq!(elaborate(design), Ok(()), "{design}");
    }
}

#[test]
fn in_an_instance_and_an_interface() {
    rejected(&[
        ("module s; C c = new; initial c.i = 2; endmodule module top; s u(); endmodule", "i"),
        ("module s; C c = new; int x; always @(x) $display(c.f()); endmodule module top; s u(); endmodule", "f"),
        ("interface s; C c = new; initial c.p = 2; endinterface module top; s u(); endmodule", "p"),
        ("module s; C a[2]; initial a[0].i = 2; endmodule module top; s u(); endmodule", "i"),
        ("module top; initial begin C q[$]; q[0].i = 1; end endmodule", "i"),
    ]);
    // A variable of the top module with the name of another one's handle.
    accepted(&[
        "class P; int i; endclass module s; P c = new; initial c.i = 2; endmodule module top; C c = new; s u(); endmodule",
        "module s; C c = new; initial c.pub = 2; endmodule module top; s u(); endmodule",
    ]);
}

#[test]
fn by_name_alone_in_a_derived_class() {
    rejected(&[
        ("class D extends C; function void g(); i = 2; endfunction endclass module top; endmodule", "i"),
        ("class D extends C; function int g(); return f(); endfunction endclass module top; endmodule", "f"),
        ("class D extends C; constraint k { i > 2; } endclass module top; endmodule", "i"),
        ("class D extends C; int x = i; endclass module top; endmodule", "i"),
        ("class D extends C; extern function void g(); endclass function void D::g(); i = 2; endfunction module top; endmodule", "i"),
    ]);
    accepted(&[
        "class D extends C; function void g(); p = 2; endfunction endclass module top; endmodule",
        "class D extends C; int i; function void g(); i = 2; endfunction endclass module top; endmodule",
        "class D extends C; typedef enum {i} e; function int g(); return i; endfunction endclass module top; endmodule",
        "class D extends C; function void g(int i); i = 2; endfunction endclass module top; endmodule",
        "class D extends C; int q[$]; function int g(); return q.sum(i) with (i); endfunction endclass module top; endmodule",
        "class D extends C; struct { int i; } s; function void g(); s = '{i: 1}; endfunction endclass module top; endmodule",
        "class D extends C; int q[2]; function void g(); foreach (q[i]) q[i] = i; endfunction endclass module top; endmodule",
    ]);
}

#[test]
fn in_an_inline_constraint() {
    rejected(&[
        ("class E; rand int x; endclass module top; C c = new; E e = new; initial void'(e.randomize() with { x == c.i; }); endmodule", "i"),
        ("module top; C c = new; initial void'(c.randomize() with { i == 1; }); endmodule", "i"),
        ("class D extends C; rand int x; function void g(); void'(randomize() with { x == i; }); endfunction endclass module top; endmodule", "i"),
        ("module top; int x; C c = new; initial void'(std::randomize(x) with { x == c.i; }); endmodule", "i"),
    ]);
    accepted(&[
        // `c` is the member of the object, and `i` a name of its own.
        "class P; int i; endclass class E; rand int x; P c; endclass module top; C c = new; E e = new; initial void'(e.randomize() with { x == c.i; }); endmodule",
        "class E; rand int i; rand int a[3]; endclass module top; E e = new; initial void'(e.randomize() with { foreach (a[i]) a[i] == i; }); endmodule",
        "class E; rand int x; endclass module top; int i; E e = new; initial void'(e.randomize() with { x == i; }); endmodule",
    ]);
}
