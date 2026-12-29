//! IEEE 1800-2023 §3.13, §23.9: a name is declared once in its scope, whatever
//! kinds of declaration use it.

fn errors(src: &str) -> Vec<String> {
    let parsed = sv_parser::parse(src);
    let mut out: Vec<String> = parsed.errors.iter().map(|e| e.message.clone()).collect();
    out.extend(
        sv_parser::strict_check::strict_diagnostics(&parsed.source.descriptions)
            .iter()
            .map(|e| e.message.clone()),
    );
    out
}

#[test]
fn a_second_declaration_of_a_name_is_an_error() {
    for src in [
        "module top; function int f(); return 1; endfunction int f; endmodule",
        "module top; logic a, clk; a: assert property (@(posedge clk) 1); endmodule",
        "module top; logic k, clk; clocking k @(posedge clk); endclocking endmodule",
        "module top; int g; covergroup g; endgroup endmodule",
        "module top; int p; property p; 1; endproperty endmodule",
        "module s; endmodule module top; int u; s u(); endmodule",
        "module top; if (1) begin : g end int g; endmodule",
        "module top; typedef enum {A, B} e; int A; endmodule",
        "module top; typedef struct { int a; byte a; } t; endmodule",
        "module top; function int f(int a); int a; return a; endfunction endmodule",
        "module top; task t(input int a); int a; endtask endmodule",
        "module top; initial begin int a; typedef int a; end endmodule",
        "package p; int a; int a; endpackage",
        "package p; function void f(); endfunction int f; endpackage",
        "class C; rand int c; constraint c { c > 1; } endclass",
        "class C; int a; function void a(); endfunction endclass",
        "class C; function void f(); endfunction task f(); endtask endclass",
        "interface i; logic m; modport m(input m); endinterface",
    ] {
        let got = errors(src);
        assert!(got.iter().any(|m| m.contains("§3.13")), "{src}: {got:?}");
    }
}

#[test]
fn names_in_other_scopes_and_completions_are_legal() {
    for src in [
        // A port and its type in the older form.
        "module m(a, b); input a; output b; wire a; reg b; endmodule",
        "module m; function f; input l, r; reg [7:0] l, r; f = l; endfunction endmodule",
        // A block, a subroutine and a class have scopes of their own.
        "module m; int a; initial begin int a; begin int a; end end endmodule",
        "module m; int a; function int f(int a); begin int a; return a; end endfunction endmodule",
        "class C; int a; function void set(int a); this.a = a; endfunction endclass",
        "class C; int a; endclass class D extends C; int a; endclass",
        // Generate blocks of one conditional share a name.
        "module m #(P = 1); if (P) begin : g end else begin : g end endmodule",
        "module m #(P = 1); case (P) 1: begin : g end default: begin : g end endcase endmodule",
        // A forward typedef, an extern method and its body.
        "typedef class C; class C; endclass",
        "class C; extern function void f(); endclass function void C::f(); endfunction",
        // The members of a structure and a loop variable.
        "module m; int a; struct { int a; } s; for (genvar a = 0; a < 2; a++) begin end endmodule",
        // Modules and packages have a name space of their own.
        "module a; endmodule module top; int a; endmodule",
        // An imported name gives way to a declaration.
        "package p; int a; endpackage module m; import p::*; int a; endmodule",
        // The formals of a sequence and a property.
        "module m; logic a; sequence s(a); a; endsequence property p(a); a; endproperty endmodule",
    ] {
        let got = errors(src);
        assert!(got.is_empty(), "{src}: {got:?}");
    }
}
