//! IEEE 1800-2017 §26.3, §9.3.1, A.2.8: a package import is a block item
//! declaration, so declarations, typedefs and more imports may follow it in
//! a block or a subroutine body. A declaration after a statement is still an
//! error (§9.3.1), whatever imports stand between them.

use sv_parser::parse;
use sv_parser::strict_check::strict_diagnostics;

fn strict(src: &str) -> Vec<String> {
    let r = parse(src);
    assert!(r.errors.is_empty(), "{:?}", r.errors);
    strict_diagnostics(&r.source.descriptions)
        .into_iter()
        .map(|d| d.message)
        .collect()
}

const PKG: &str = "package p; typedef struct {int x;} s_t; class plain; endclass parameter int W = 4; endpackage\n";

#[test]
fn declarations_may_follow_a_block_import() {
    for body in [
        "initial begin import p::plain; plain c; c = new; end",
        "initial begin import p::*; s_t s; typedef int t; localparam int K = 1; import p::W; t v; v = K; end",
        "initial begin int a; import p::*; int b; a = b; end",
        "initial fork import p::*; automatic int b = W; join",
        "always_comb begin import p::*; logic [W-1:0] v; v = '0; end",
        "function int f(int k); import p::*; s_t s; s.x = k; return s.x; endfunction",
        "task t(); import p::*; int k; k = W; endtask",
        "class C; function new(); import p::*; int k; k = W; endfunction endclass",
        "initial begin for (int i = 0; i < 2; i++) begin import p::*; int k; k = W; end end",
    ] {
        let msgs = strict(&format!("{PKG}module top; {body} endmodule\n"));
        assert!(msgs.is_empty(), "`{body}`: {msgs:?}");
    }
}

#[test]
fn a_declaration_after_a_statement_is_still_rejected() {
    for body in [
        "initial begin int a; a = 1; import p::*; int b; b = 2; end",
        "initial begin import p::*; $display; begin end int b; end",
        "function void f(); import p::*; $display; begin int ok; end int k; endfunction",
    ] {
        let msgs = strict(&format!("{PKG}module top; {body} endmodule\n"));
        assert!(
            msgs.iter().any(|m| m.contains("follows a statement")),
            "`{body}`: {msgs:?}"
        );
    }
}
