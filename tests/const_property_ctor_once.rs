//! IEEE 1800-2017 §8.19: an instance constant (a `const` class property with
//! no initial value) can be assigned only once, in the class constructor.
//! A constructor that always assigns it twice (`i = 20; i++;`) was accepted.

fn elaborate(src: &str) -> Result<xezim_core::ElaboratedModule, String> {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["t.sv".to_string()],
        &[],
    )
    .map(|(_, m)| m)
}

fn rejected(src: &str, want: &str) {
    match elaborate(src) {
        Err(e) => assert!(e.contains(want), "expected `{want}`, got: {e}"),
        Ok(_) => panic!("must be rejected (`{want}`):\n{src}"),
    }
}

const TWICE: &str = "it is already assigned in the constructor";

#[test]
fn an_instance_constant_assigned_twice_in_the_constructor_is_rejected() {
    rejected(
        "class A; const int i; function new(); i = 20; i++; endfunction endclass\n\
         module top; A a = new(); endmodule\n",
        TWICE,
    );
    rejected(
        "class A; const int i; function new(); this.i = 1; begin i = 2; end endfunction endclass\n\
         module top; A a = new(); endmodule\n",
        TWICE,
    );
}

#[test]
fn one_assignment_on_each_path_is_accepted() {
    elaborate(
        "class A; const int i; const int j;\n\
         function new(bit b); int i2; if (b) i = 1; else i = 2; j = 3; i2 = 4; i2++; endfunction\n\
         endclass\n\
         module top; A a = new(1); endmodule\n",
    )
    .expect("one write per path, and writes to a local");
}

/// §8.19, §11.4.12: a constant written as an operand of a concatenation, or
/// in part, is written.
#[test]
fn a_write_through_a_concatenation_or_a_select_is_a_write() {
    rejected(
        "class C; const int h; int z; function new(); h = 1; {h, z} = 64'd5; endfunction endclass\n\
         module top; C c = new; endmodule\n",
        TWICE,
    );
    rejected(
        "class C; const int h; int z; function new(); {z, {h}} = 64'd5; h = 2; endfunction endclass\n\
         module top; C c = new; endmodule\n",
        TWICE,
    );
    for stmt in [
        "{c.k, x} = 5;",
        "{x, {c.k, x}} = 5;",
        "{>>{c.k}} = 5;",
        "c.k[0] = 1;",
        "c.k[3:0] = 1;",
        "c.a[1] = 1;",
        "{c.a[1], x} = 1;",
    ] {
        rejected(
            &format!(
                "class C; const int k = 3; const int a[2] = '{{1, 2}}; endclass\n\
                 module top; C c = new; int x; initial begin {stmt} end endmodule\n"
            ),
            "Cannot assign to const property",
        );
    }
}

/// §13.5: a subroutine writes the actual of an `output` or `inout` argument.
#[test]
fn a_constant_as_an_output_actual_is_rejected() {
    for call in [
        "q(c.k);",
        "q(.o(c.k));",
        "io(5, c.k);",
        "x = fo(c.k);",
        "void'(fo(c.k));",
        "d.m(c.k);",
    ] {
        rejected(&with_subroutines(call), "Cannot assign to const property");
    }
    rejected(
        "class C; const int k = 3; task set(output int o); o = 1; endtask\n\
         task t(); set(k); endtask endclass\n\
         module top; C c = new; endmodule\n",
        "Cannot assign to const property",
    );
}

fn with_subroutines(stmt: &str) -> String {
    format!(
        "class C; const int k = 3; int z; endclass\n\
         class D; task m(output int o); o = 1; endtask task n(input int i); endtask endclass\n\
         module top; C c = new; D d = new; int x;\n\
         task q(output int o); o = 1; endtask\n\
         task io(input int i, inout int o); o = i; endtask\n\
         function int fo(output int o); o = 1; return 1; endfunction\n\
         task tin(input int i, input int j); endtask\n\
         task automatic rc(const ref int i); endtask\n\
         initial begin {stmt} end endmodule\n"
    )
}

/// Reading a constant, and writing what is not one, stays legal.
#[test]
fn reads_and_other_writes_are_accepted() {
    for stmt in [
        "tin(c.k, c.k);",
        "tin(.j(c.k), .i(1));",
        "rc(c.k);",
        "d.n(c.k);",
        "io(c.k, x);",
        "q(c.z);",
        "x = fo(c.z);",
        "{x, c.z} = {c.k, c.k};",
        "x = c.k[0];",
    ] {
        elaborate(&with_subroutines(stmt)).unwrap_or_else(|e| panic!("`{stmt}`: {e}"));
    }
    // One write of the constant, whole or in parts, and a local of its name.
    for body in [
        "{h, z} = 64'd5; a[0] = 1; a[1] = 2;",
        "h[7:0] = 1; h[31:8] = 2; a[0] = 1;",
        "int h; h = 1; h = 2; {h, z} = 3;",
        "out(h);",
    ] {
        elaborate(&format!(
            "class C; const int h; const int a[2]; int z;\n\
             function void out(output int o); o = 1; endfunction\n\
             function new(); {body} endfunction endclass\n\
             module top; C c = new; endmodule\n"
        ))
        .unwrap_or_else(|e| panic!("`{body}`: {e}"));
    }
}
