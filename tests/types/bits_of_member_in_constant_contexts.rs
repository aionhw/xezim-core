//! IEEE 1800-2023 §20.6.2, §7.2, §7.4.5, §7.4.6, §11.5.1, §27.5: `$bits` of
//! a member of a declared variable, or of a select below one
//! (`$bits(rq.aw.id)`), is constant wherever a constant is wanted, not only
//! as the value of a localparam: in the condition of a generate `if` or
//! `case`, the bound of a genvar loop, a dimension and the value that an
//! instance gives a parameter. The operand need not be constant, only its
//! declared type.
//!
//! Every expected value agrees with Verilator 5.046.

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".into()],
        &[],
    )
    .unwrap_or_else(|e| panic!("{e}\n{src}"))
    .1
}

/// Check each `query` in the scope that `src` marks with `@`, everywhere a
/// constant is taken: the width of a vector, a generate `if` and `case`, a
/// genvar loop, a localparam and the parameter of an instance, which a
/// generate block may hold. `scope` is the path of that scope.
fn check(src: &str, scope: &str, queries: &[(&str, i64)]) {
    let mut items = String::new();
    for (i, (q, want)) in queries.iter().enumerate() {
        let other = want + 1;
        items += &format!(
            "  if (({q}) == {want}) begin : t{i} logic hit; end else begin : f{i} logic hit; end\n\
             \x20 case ({q}) {other}: begin : a{i} logic hit; end {want}: begin : b{i} logic hit; end\n\
             \x20   default: begin : d{i} logic hit; end endcase\n\
             \x20 localparam int P{i} = {q};\n\
             \x20 logic [({q})-1:0] v{i};\n\
             \x20 for (genvar gi = 0; gi < ({q}); gi++) begin : l{i} logic hit; end\n\
             \x20 sized #(.W({q})) o{i} ();\n\
             \x20 if (1) begin : g{i} sized #(.W({q})) z (); end\n"
        );
    }
    let src = src.replace('@', &items)
        + "module sized #(parameter int W = 0) (); logic [W-1:0] v; endmodule\n";
    let m = elaborate(&src);
    let has = |n: String| m.signals.contains_key(&format!("{scope}{n}"));
    let mut wrong = Vec::new();
    for (i, (q, want)) in queries.iter().enumerate() {
        let width = |n: String| m.signals.get(&format!("{scope}{n}")).map(|s| s.width);
        let sized = |n: String| width(n) == Some(*want as u32);
        let param = m.parameters.get(&format!("{scope}P{i}"));
        for (what, right) in [
            ("if", has(format!("t{i}.hit")) && !has(format!("f{i}.hit"))),
            ("case", has(format!("b{i}.hit"))),
            ("localparam", param.and_then(|v| v.to_i64()) == Some(*want)),
            ("dimension", sized(format!("v{i}"))),
            ("override", sized(format!("o{i}.v"))),
            ("override in a block", sized(format!("g{i}.z.v"))),
            (
                "loop",
                has(format!("l{i}[{}].hit", want - 1)) && !has(format!("l{i}[{want}].hit")),
            ),
        ] {
            if !right {
                wrong.push(format!("{what} {q}"));
            }
        }
    }
    assert!(wrong.is_empty(), "not {src}\n{wrong:#?}");
}

const PKG: &str = "\
package p;
  localparam int IdW = 7;
  typedef logic [IdW-1:0] id_t;
  typedef enum logic [2:0] {IDLE, BUSY} st_t;
  typedef struct packed { id_t id; logic [2:0] size; st_t st; } ch_t;
  typedef struct packed { ch_t aw; ch_t [1:0] ar; logic [1:0][3:0] user; } req_t;
  typedef struct { id_t u; ch_t c; int x [2:4]; ch_t d [2]; } un_t;
  typedef union packed { logic [12:0] raw; ch_t c; } any_t;
endpackage
";

/// Members and elements of a structure, through packed arrays of them.
#[test]
fn members_of_a_packed_structure() {
    let src = format!(
        "{PKG}module m(input p::req_t rq);\n@endmodule\n\
         module top; p::req_t q; m u(.rq(q)); endmodule\n"
    );
    check(
        &src,
        "u.",
        &[
            ("$bits(rq.aw)", 13),
            ("$bits(rq.aw.id)", 7),
            ("$bits(rq.aw.st)", 3),
            ("$bits(rq.ar)", 26),
            ("$bits(rq.ar[1])", 13),
            ("$bits(rq.ar[1].size)", 3),
            ("$bits(rq.ar[0].id[2])", 1),
            ("$bits(rq.user[1])", 4),
            ("$bits(rq.user[1][2])", 1),
            ("$clog2($bits(rq.aw.id))", 3),
            ("$bits(rq.aw.id) + $bits(rq.aw.size)", 10),
        ],
    );
}

/// §7.4.6, §11.5.1: part-selects, and a structure (§7.2.1), an integer atom
/// type (§6.11.1) or an enumeration selected as a vector.
#[test]
fn parts_of_a_packed_structure() {
    let src = format!(
        "{PKG}module m(input p::req_t rq);\n\
         struct packed {{ int n; logic v; }} at;\n@endmodule\n\
         module top; p::req_t q; m u(.rq(q)); endmodule\n"
    );
    check(
        &src,
        "u.",
        &[
            ("$bits(rq.aw.id[3:0])", 4),
            ("$bits(rq.aw.id[1 +: 5])", 5),
            ("$bits(rq.aw.id[6 -: 2])", 2),
            ("$bits(rq.ar[1:0])", 26),
            ("$bits(rq.ar[0][3:0])", 4),
            ("$bits(rq.ar[0][5])", 1),
            ("$bits(rq.user[1:0])", 8),
            ("$bits(rq.aw.st[1])", 1),
            ("$bits(at.n[31])", 1),
            ("$bits(at.n[7:4])", 4),
        ],
    );
}

/// §7.2, §7.4.2: members of unpacked structures, unpacked arrays, and the
/// elements of an unpacked array of structures, declared before the use.
#[test]
fn unpacked_structures_and_arrays() {
    let src = format!(
        "{PKG}module m(input p::un_t us, input p::req_t pa [3]);\n\
         p::req_t un [2]; p::ch_t [3:0] deep [2][1:3];\n@endmodule\n\
         module top; p::un_t s; p::req_t a [3]; m u(.us(s), .pa(a)); endmodule\n"
    );
    check(
        &src,
        "u.",
        &[
            ("$bits(us.u)", 7),
            ("$bits(us.c.size)", 3),
            ("$bits(un[0].aw.id)", 7),
            ("$bits(un[1].ar[0].size)", 3),
            ("$bits(un[1])", 47),
            ("$bits(pa[2].ar[1].id)", 7),
            ("$bits(deep[1][3][2].id)", 7),
            ("$bits(deep[1][3])", 52),
            ("$bits(deep[1])", 156),
            ("$bits(us.d[1].id)", 7),
            ("$bits(us.d[0])", 13),
        ],
    );
}

/// §23.9: a variable of another module that has the same name and other
/// members of the same names, elaborated before this one or after it.
#[test]
fn a_variable_named_alike_in_another_module() {
    for tops in ["other o(); m u();", "m u(); other o();"] {
        let src = format!(
            "module other;\n\
               typedef struct packed {{ logic [31:0] data; logic [3:0] strb; }} w_t;\n\
               typedef struct packed {{ w_t w; logic valid; }} req_t;\n\
               req_t [1:0] rq; req_t one;\n\
             endmodule\n\
             module m;\n\
               typedef struct packed {{ logic [63:0] data; logic [7:0] strb; }} w_t;\n\
               typedef struct packed {{ w_t w; logic valid; }} req_t;\n\
               req_t rq, one;\n@endmodule\n\
             module top; {tops} endmodule\n"
        );
        check(
            &src,
            "u.",
            &[
                ("$bits(rq.w.data)", 64),
                ("$bits(one.w.data)", 64),
                ("$bits(one.w)", 72),
                ("$bits(rq.w.strb)", 8),
            ],
        );
    }
}

/// §23.9, §13.4: a variable or a formal of a constant function hides the
/// module's variable of the same name; another name is still the module's.
#[test]
fn names_of_a_constant_function_hide_the_modules() {
    let src = "package p;\n\
                 typedef struct packed { logic [3:0] a; logic [1:0] b; } s_t;\n\
                 typedef struct packed { logic [30:0] a; logic [20:0] b; } big_t;\n\
               endpackage\n\
               module m; p::big_t v, w [2], u, x;\n\
                 function automatic int f1(int k); p::s_t v; return $bits(v.a); endfunction\n\
                 function automatic int f2(int k); p::s_t w [2]; return $bits(w[1].b); endfunction\n\
                 function automatic int f3(p::s_t u); return $bits(u.a) + $bits(u); endfunction\n\
                 function automatic int f4(int k); p::s_t v; return $bits(x.a) + $bits(v.b); endfunction\n\
                 localparam int A = f1(1), B = f2(1), C = f3('0), D = f4(1), E = $bits(v.a);\n\
                 logic [f1(2)-1:0] va; logic [f3('1)-1:0] vc;\n\
               endmodule\n\
               module top; m u(); endmodule\n";
    let m = elaborate(src);
    for (name, want) in [("A", 4), ("B", 2), ("C", 10), ("D", 33), ("E", 31)] {
        let value = m.parameters.get(&format!("u.{name}"));
        assert_eq!(value.and_then(|v| v.to_i64()), Some(want), "{name}");
    }
    for (name, want) in [("u.va", 4), ("u.vc", 10)] {
        assert_eq!(m.signals.get(name).map(|s| s.width), Some(want), "{name}");
    }
}

/// §7.3.1: a member of a packed union, and what is below it.
#[test]
fn members_of_a_union() {
    let src = format!("{PKG}module top; p::any_t un; p::any_t [1:0] ua;\n@endmodule\n");
    check(
        &src,
        "",
        &[
            ("$bits(un.raw)", 13),
            ("$bits(un.c.id)", 7),
            ("$bits(ua[1].c.size)", 3),
            ("$bits(ua[1].raw[5:1])", 5),
        ],
    );
}

/// §23.2.2.1: non-ANSI ports, §6.5: nets and variables.
#[test]
fn non_ansi_ports_and_nets() {
    let src = format!(
        "{PKG}module m(rq, o);\n input p::req_t rq; output p::ch_t o;\n\
         wire p::ch_t [1:0] w; p::ch_t loc;\n@endmodule\n\
         module top; p::req_t q; p::ch_t c; m u(.rq(q), .o(c)); endmodule\n"
    );
    check(
        &src,
        "u.",
        &[
            ("$bits(rq.aw.id)", 7),
            ("$bits(o.size)", 3),
            ("$bits(w[1].id)", 7),
            ("$bits(loc.st)", 3),
        ],
    );
}

/// §6.20.3: two instances with different types for a type parameter.
#[test]
fn a_type_parameter_of_the_instance() {
    let src = "package p; typedef struct packed { logic [4:0] id; logic [1:0] sz; } a_t;\n\
               typedef struct packed { logic v; logic [8:0] id; } b_t; endpackage\n\
               module m #(parameter type T = logic, parameter type P = logic)\n\
                 (input T rq, input T [1:0] ra);\n\
                 typedef struct packed { P p; T t; } loc_t;\n\
                 loc_t l;\n\
                 logic [$bits(rq.id)-1:0] v; logic [$bits(ra[1].id)-1:0] w;\n\
                 logic [$bits(l.t.id)-1:0] x; logic [$bits(l.p.id)-1:0] y;\n\
                 if ($bits(rq.id) == 5) begin : g5 logic hit; end\n\
                 if ($bits(rq.id) == 9) begin : g9 logic hit; end\n\
               endmodule\n\
               module top; p::a_t a; p::b_t b; p::a_t [1:0] aa; p::b_t [1:0] ba;\n\
                 m #(.T(p::a_t), .P(p::b_t)) u0(.rq(a), .ra(aa));\n\
                 m #(.T(p::b_t), .P(p::a_t)) u1(.rq(b), .ra(ba));\n\
               endmodule\n";
    let m = elaborate(src);
    let width = |n: &str| m.signals.get(n).map(|s| s.width);
    for (inst, own, other) in [("u0", 5, 9), ("u1", 9, 5)] {
        for (v, want) in [("v", own), ("w", own), ("x", own), ("y", other)] {
            assert_eq!(width(&format!("{inst}.{v}")), Some(want), "{inst}.{v}");
        }
        assert!(
            m.signals.contains_key(&format!("{inst}.g{own}.hit")),
            "{inst}"
        );
        assert!(
            !m.signals.contains_key(&format!("{inst}.g{other}.hit")),
            "{inst}"
        );
    }
}

/// §6.18, §26.3: a structure typedef of the module, whose bounds name its
/// parameters, and a package type of the same name, whose bounds name the
/// package's own parameter while the module has one of the same name.
#[test]
fn types_of_the_module_and_a_package() {
    let src = "package p; localparam int W = 6; typedef struct packed { logic [W-1:0] id; } t; endpackage\n\
               module m #(parameter int W = 3) ();\n\
                 typedef struct packed { logic [W-1:0] id; logic [1:0] k; } t;\n\
                 t a; p::t b;\n@endmodule\n\
               module top; m #(.W(4)) u(); endmodule\n";
    check(
        src,
        "u.",
        &[("$bits(a.id)", 4), ("$bits(a.k)", 2), ("$bits(b.id)", 6)],
    );
}

/// §27.6: a declaration of a generate block hides the module's.
#[test]
fn a_declaration_of_a_generate_block() {
    let src = format!(
        "{PKG}module top;\n p::req_t rq;\n for (genvar g = 0; g < 2; g++) begin : b\n\
         p::ch_t rq; p::ch_t [2:0] loc;\n@ end\nendmodule\n"
    );
    check(
        &src,
        "b[1].",
        &[("$bits(rq.id)", 7), ("$bits(loc[2].size)", 3)],
    );
}

/// `P::T` and `a.b` parse alike: a package, a typedef or a parameter keeps
/// its meaning beside a member of the same name.
#[test]
fn names_shared_with_types_and_packages() {
    let src = "package q; typedef logic [10:0] id; localparam int size = 4; endpackage\n\
               module m;\n\
                 import q::*;\n\
                 typedef struct packed { logic [2:0] id; logic [1:0] q; logic size; } s_t;\n\
                 typedef struct packed { logic [5:0] f; logic g; } par_t;\n\
                 localparam par_t PAR = '{f: 9, g: 1};\n\
                 s_t s;\n@endmodule\n\
               module top; m u(); endmodule\n";
    check(src, "u.", &[("$bits(s.q)", 2), ("$bits(s.size)", 1)]);
    let m = elaborate(&src.replace('@', "localparam int F = $bits(PAR.f);"));
    assert_eq!(m.parameters.get("u.F").and_then(|v| v.to_i64()), Some(6));
}

/// §26.3: `p::t` is what the package `p` declares, and `p.t` a member of the
/// variable `p`.
#[test]
fn a_variable_named_like_a_package() {
    let m = elaborate(
        "package p;\n\
           typedef logic [7:0] t;\n\
           typedef struct packed { logic [4:0] x; } s_t;\n\
         endpackage\n\
         module top;\n\
           typedef struct packed { logic t; logic [2:0] s_t; } v_t;\n\
           v_t p;\n\
           localparam int A = $bits(p::t), B = $bits(p.t), C = $bits(p::s_t), D = $bits(p.s_t);\n\
         endmodule\n",
    );
    let value = |n: &str| m.parameters.get(n).and_then(|v| v.to_i64());
    assert_eq!(["A", "B", "C", "D"].map(value), [8, 1, 5, 3].map(Some));
}

/// §11.4.12: the operands of a concatenation, each by its declared type, in
/// an instance and in a localparam of the top module.
#[test]
fn operands_of_a_concatenation() {
    let queries = [
        ("$bits({rq.user[1 -: 2], rq.aw.id[2]})", 9),
        ("$bits({rq.aw.id[3:1], ra[2].size})", 6),
        ("$bits({ra[1:0], rq.ar[0]})", 39),
    ];
    let vars = "p::req_t rq; p::ch_t [2:0] ra;";
    let src = format!("{PKG}module m; {vars}\n@endmodule\nmodule top; m u(); endmodule\n");
    check(&src, "u.", &queries);
    for (q, want) in queries {
        let m = elaborate(&format!(
            "{PKG}module top; {vars} localparam int P = {q}; endmodule\n"
        ));
        let value = m.parameters.get("P").and_then(|v| v.to_i64());
        assert_eq!(value, Some(want), "{q}");
    }
}

/// §7.4.1: bounds in either direction and with an offset.
#[test]
fn ascending_and_offset_ranges() {
    let src = "module top;\n\
               typedef struct packed { logic [2:5][9:4] a; logic [0:3] b; } s_t;\n\
               s_t [4:6] v; s_t w [5:3];\n@endmodule\n";
    check(
        src,
        "",
        &[
            ("$bits(v[5].a)", 24),
            ("$bits(v[5].a[3])", 6),
            ("$bits(v[6].a[3:4])", 12),
            ("$bits(w[4].b[1:2])", 2),
        ],
    );
}

/// §6.20.3: the actual of a type parameter is a type of the instance that
/// writes it, which is itself an instance: its members' types are declared
/// there, with bounds that its own parameters give.
#[test]
fn a_type_parameter_bound_two_levels_down() {
    for (child_type, child_id) in [("", 0), ("typedef logic [BW:0] int_id_t; int_id_t own;", 6)] {
        let src = format!(
            "package ip; typedef enum logic [2:0] {{P0, P1}} prot_t; endpackage\n\
             module back #(parameter int N = 1, parameter type req_t = logic, parameter int BW = 2)\n\
               (input req_t [N-1:0] req);\n\
               {child_type}\n\
             @endmodule\n\
             module mid #(parameter type req_t = logic, parameter int BW = 9)\n\
               (input req_t [1:0] req);\n\
               typedef struct packed {{ req_t [1:0] rq; logic [BW-1:0] id; }} two_t;\n\
               two_t t;\n\
               back #(.N(2), .req_t(two_t), .BW(5)) deep (.req({{t, t}}));\n\
             endmodule\n\
             module wrap #(parameter int AW = 56, parameter int BW = 2) ();\n\
               typedef logic [BW-1:0] int_id_t;\n\
               typedef logic [AW-1:0] addr_t;\n\
               typedef struct packed {{ ip::prot_t sp; int_id_t axi_id; logic last; }} opt_t;\n\
               typedef struct packed {{ addr_t [1:0] a; opt_t opt; }} req_t;\n\
               req_t [1:0] r;\n\
               back #(.N(2), .req_t(req_t), .BW(BW)) b (.req(r));\n\
               mid #(.req_t(req_t)) m (.req(r));\n\
             endmodule\n\
             module top; wrap #(.AW(40), .BW(5)) u (); endmodule\n"
        );
        let one = [
            ("$bits(req[0].opt.axi_id)", 5),
            ("$bits(req[1].opt)", 9),
            ("$bits(req[0].a[1])", 40),
            ("$bits(req[0].opt.sp)", 3),
        ];
        // `back` is instantiated with two types; ask each instance its own.
        let direct = src.replace(
            "back #(.N(2), .req_t(two_t), .BW(5)) deep (.req({t, t}));",
            "",
        );
        check(&direct, "u.b.", &one);
        let deep = src.replace("back #(.N(2), .req_t(req_t), .BW(BW)) b (.req(r));", "");
        check(
            &deep,
            "u.m.deep.",
            &[
                ("$bits(req[0].rq[1].opt.axi_id)", 5),
                ("$bits(req[1].rq)", 178),
                ("$bits(req[0].id)", 9),
            ],
        );
        if child_id > 0 {
            check(&direct, "u.b.", &[("$bits(own)", child_id)]);
        }
    }
}
