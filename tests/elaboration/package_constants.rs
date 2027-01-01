//! IEEE 1800-2023 §10.9, §26.3: a package's constants have their values before
//! they size a signal or a class property, whichever way a scope reaches the
//! package. A constant read from a typed pattern was 0 there.

use xezim_core::ElaboratedModule;

fn elaborate(src: String) -> ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(&[src], Some("top"), &[], &["top.sv".to_string()], &[])
        .expect("elaborate")
        .1
}

/// Every way to reach `p`: a name and the design units that use its class `C`.
const USES: [(&str, &str); 17] = [
    (
        "child, by name",
        "module b; import p::C; C h; endmodule module top; b i(); endmodule",
    ),
    (
        "child, wildcard",
        "module b; import p::*; C h; endmodule module top; b i(); endmodule",
    ),
    (
        "child, qualified",
        "module b; p::C h; endmodule module top; b i(); endmodule",
    ),
    (
        "child, wildcard then name",
        "module b; import p::*; import p::C; C h; endmodule module top; b i(); endmodule",
    ),
    (
        "child, name then wildcard",
        "module b; import p::C; import p::*; C h; endmodule module top; b i(); endmodule",
    ),
    (
        "child, constant then class",
        "module b; import p::N, p::C; C h; endmodule module top; b i(); endmodule",
    ),
    (
        "child, class then constant",
        "module b; import p::C; import p::N; C h; endmodule module top; b i(); endmodule",
    ),
    (
        "sibling imports all",
        "module a; import p::*; endmodule module b; import p::C; C h; endmodule module top; a x(); b i(); endmodule",
    ),
    ("top, by name", "module top; import p::C; C h; endmodule"),
    ("top, wildcard", "module top; import p::*; C h; endmodule"),
    ("top, qualified", "module top; p::C h; endmodule"),
    (
        "top, both",
        "module top; import p::*; import p::C; C h; endmodule",
    ),
    (
        "top and child",
        "module b; import p::C; C h; endmodule module top; import p::N; import p::C; C h; b i(); endmodule",
    ),
    (
        "header",
        "module b import p::C; (); C h; endmodule module top; b i(); endmodule",
    ),
    (
        "interface",
        "interface b; import p::C; C h; endinterface module top; b i(); endmodule",
    ),
    (
        "generate block",
        "module top; if (1) begin : g import p::C; C h; end endmodule",
    ),
    (
        "unit",
        "import p::C; module b; C h; endmodule module top; b i(); endmodule",
    ),
];

/// `items` of `p` size `data` of the class `C`: 4 bits, whatever the use.
fn check(what: &str, items: &str) {
    let mut wrong = Vec::new();
    for (name, rest) in USES {
        let elab = elaborate(format!(
            "package p; typedef struct packed {{ logic [3:0] n; }} word_t; {items} endpackage {rest}"
        ));
        let n = elab.parameters.get("p::N").and_then(|v| v.to_u64());
        let width = |c: &str| elab.classes.get(c).map(|c| c.properties["data"].width);
        let (qualified, bare) = (width("p::C"), width("C"));
        if n != Some(4) || qualified != Some(4) || bare.is_some_and(|w| w != 4) {
            wrong.push(format!(
                "{name}: p::N {n:?}, p::C {qualified:?}, C {bare:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{what}\n{}", wrong.join("\n"));
}

const CLASS: &str = "class C; logic [N-1:0] data; endclass";

#[test]
fn a_typed_pattern_sizes_a_class_property() {
    check(
        "pattern",
        &format!("localparam int N = $countones(word_t'{{n: 4'hf}}); {CLASS}"),
    );
}

#[test]
fn a_typed_pattern_sizes_a_signal() {
    for (rest, name) in [
        ("module top; import p::*; logic [N-1:0] data; endmodule", "data"),
        ("module top; logic [p::N-1:0] data; endmodule", "data"),
        (
            "module b; import p::*; logic [N-1:0] data; endmodule module top; b i(); endmodule",
            "i.data",
        ),
    ] {
        let elab = elaborate(format!(
            "package p; typedef struct packed {{ logic [3:0] n; }} word_t;
             localparam int N = $countones(word_t'{{n: 4'hf}}); endpackage {rest}"
        ));
        assert_eq!(elab.signals[name].width, 4, "{rest}");
    }
}

#[test]
fn a_constant_function_sizes_a_class_property() {
    check(
        "function",
        &format!(
            "function automatic int f(int a); word_t w; w.n = a; return w.n; endfunction
             localparam int N = f(4); {CLASS}"
        ),
    );
}

#[test]
fn a_type_query_sizes_a_class_property() {
    check(
        "query",
        &format!("localparam int N = $clog2($bits(word_t) * 4); {CLASS}"),
    );
}

#[test]
fn a_typedef_sized_by_such_a_constant_sizes_a_class_property() {
    check(
        "typedef",
        "localparam int N = $countones(word_t'{n: 4'hf}); typedef logic [N-1:0] v_t; class C; v_t data; endclass",
    );
    check(
        "constant of the typedef",
        "localparam int K = $countones(word_t'{n: 4'h7}); typedef struct packed { logic [K-1:0] a; logic b; } w_t;
         localparam int N = $countones(w_t'{a: '1, b: '1}); class C; logic [N-1:0] data; endclass",
    );
}

#[test]
fn a_class_constant_sizes_a_class_property() {
    check(
        "class constant",
        "localparam int N = 4; class C; localparam int L = $countones(word_t'{n: 4'hf}); logic [L-1:0] data; endclass",
    );
}

#[test]
fn a_constant_of_an_imported_package_sizes_a_class_property() {
    let q = "package q; typedef struct packed { logic [3:0] n; } u_t; localparam int M = $countones(u_t'{n: 4'hf}); endpackage";
    for (import, export) in [("q::*", ""), ("q::M", ""), ("q::*", "export q::*;")] {
        let elab = elaborate(format!(
            "{q} package p; import {import}; {export} localparam int N = M; class C; logic [M-1:0] data; endclass endpackage
             module b; import p::C; C h; endmodule module top; b i(); endmodule"
        ));
        for c in ["C", "p::C"] {
            assert_eq!(
                elab.classes[c].properties["data"].width, 4,
                "{import} {export} {c}"
            );
        }
    }
}

/// §26.6: an explicit import may be exported by name to a wildcard importer.
#[test]
fn named_reexport_under_wildcard_import() {
    let m = elaborate("package a; parameter X=6; endpackage
        package b; import a::X; export a::X; endpackage
        module top; import b::*; localparam int Y=X; endmodule".into());
    assert_eq!(m.parameters["Y"].to_u64(), Some(6));
}

/// §10.9, §26.3: preserve every declarator in a packed struct field list.
#[test]
fn imported_packed_constant_value() {
    let m = elaborate("package p; typedef struct packed {logic [3:0] x,y;} st;
        localparam st C='{x:3,y:4}; endpackage
        module top; import p::C; localparam int Y=C; endmodule".into());
    assert_eq!(m.parameters["p::C"].to_u64(), Some(0x34));
    assert_eq!(m.parameters["Y"].to_u64(), Some(0x34));
}

/// §7.4, §13.4.3, §20.6.2: select packed records through typedefs in
/// package scope and keep unpacked elements at their declared width.
#[test]
fn packed_and_unpacked_record_elements() {
    let m = elaborate(r#"
package p;
  typedef struct packed {logic active; logic [7:0] id;} row_t;
  typedef row_t [1:0] rows_t;
  localparam rows_t ROWS = '{'{1'b1,8'd9},'{1'b1,8'd5}};
  localparam row_t TABLE[2] = '{9'h109,9'h105};
  function automatic rows_t make();
    rows_t r = '0;
    r[1].active = 1;
    r[0].id = 5;
    return r;
  endfunction
endpackage
module top;
  localparam int N = p::ROWS[0].id;
  localparam int W = $bits(p::TABLE[1]);
  localparam p::rows_t A = p::make();
  logic [N-1:0] q;
endmodule
"#.into());
    assert_eq!(m.parameters["N"].to_u64(), Some(5));
    assert_eq!(m.parameters["W"].to_u64(), Some(9));
    assert_eq!(m.parameters["A"].to_u64(), Some(0x20005));
    assert_eq!(m.signals.get("q").unwrap().width, 5);
}

/// §6.16, §23.6: string order and local declarations govern elaboration.
#[test]
fn lexical_order_and_enum_shadowing() {
    let m = elaborate(r#"
typedef enum logic {RED, BLUE} color_t;
module child;
  typedef enum logic {flag, other} status_t;
endmodule
module top;
  parameter string A = "b", B = "aa";
  localparam bit GT = A > B;
  logic [7:0] RED, flag;
  child c();
endmodule
"#.into());
    assert_eq!(m.parameters["GT"].to_u64(), Some(1));
    for name in ["RED", "flag"] {
        assert_eq!(m.signals.get(name).unwrap().width, 8);
    }
}
