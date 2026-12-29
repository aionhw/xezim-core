use crate::ast::{Description, decl::ModuleItem};
use crate::parse;

/// A.8.2: a parenthesized primary can be a method-call root, with optional
/// call parentheses. The runtime regression `parenthesized_member_select_is_rejected`
/// checks A.8.3's field-select restriction after receiver type resolution.
#[test]
fn parenthesized_method_roots_keep_optional_call_parentheses() {
    let good =
        parse("module top; initial $display((obj).get(), (obj).get, (text).len()); endmodule");
    assert!(good.errors.is_empty(), "{:?}", good.errors);
}

/// §3.12.1: a class static call keeps its explicit compilation-unit root.
#[test]
fn unit_qualified_class_call_retains_its_scope() {
    let result = parse("module top; initial $display($unit::C::get()); endmodule");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    assert!(format!("{:?}", result.source).contains("$unit::C"));
}

/// §10.4.2 / §25.9: calls within an NBA target do not turn `<=` into a
/// relational expression. A comparison inside an argument remains one.
#[test]
fn nonblocking_assignment_through_returned_receiver() {
    for target in [
        "get_v().data",
        "p::get_v().data[0]",
        "h.get_v().data[3:0]",
        "get_v().data[i +: 2]",
        "get_obj().nested.get_v().data",
    ] {
        let result = parse(&format!("module m; initial {target} <= 1; endmodule"));
        assert!(result.errors.is_empty(), "{target}: {:?}", result.errors);
        let ast = format!("{:?}", result.source);
        assert!(ast.contains("NonblockingAssign"), "{target}: {ast}");
        assert!(
            ast.contains("Call(CallData")
                || ast.contains("Call {")
                || ast.contains("Call("),
            "{target}: receiver call missing"
        );
    }
    let result = parse("module m; initial use_value(get_v().data <= 1); endmodule");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let ast = format!("{:?}", result.source);
    assert!(
        !ast.contains("NonblockingAssign") && ast.contains("Leq"),
        "{ast}"
    );
}

/// §25.9 / §26.2: virtual-interface variables are package data declarations,
/// including the optional `interface` keyword, type arguments and modports.
#[test]
fn package_virtual_interface_declarations() {
    for declaration in [
        "virtual bus_if v;",
        "virtual interface bus_if v;",
        "virtual bus_if.mp v;",
        "virtual interface bus_if #(8).mp v;",
        "virtual bus_if v = null;",
        "virtual bus_if v, other;",
        "virtual bus_if v[2];",
        "virtual bus_if v[];",
        "virtual bus_if v[$];",
        "virtual bus_if v[string];",
        "var virtual bus_if v;",
    ] {
        let result = parse(&format!("package p; {declaration} endpackage"));
        assert!(
            result.errors.is_empty(),
            "{declaration}: {:?}",
            result.errors
        );
        let Some(Description::Package(package)) = result.source.descriptions.first() else {
            panic!("missing package for {declaration}");
        };
        let crate::ast::decl::PackageItem::Data(data) = &package.items[0] else {
            panic!("missing data declaration for {declaration}");
        };
        assert!(matches!(
            data.data_type,
            crate::ast::types::DataType::Interface { .. }
        ));
        assert_eq!(data.declarators[0].name.name, "v");
    }
    let result = parse("package p; virtual class base; endclass endpackage");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
}

/// §16.10: assertion-local variable declarations, including typedef and
/// packed local types, are kept with the body as `$sva_local` declarations.
#[test]
fn assertion_local_declarations_are_kept() {
    for kind in ["property", "sequence"] {
        for declaration in [
            "time stamp;",
            "var stamp;",
            "var stamp = 1'b0;",
            "var [3:0] stamp;",
            "int counter;",
            "logic [7:0] sample;",
            "stamp_t stamp;",
            "scope_pkg::stamp_t stamp;",
            "int a, b = 2;",
        ] {
            let source = format!(
                "module m; bit clk; typedef time stamp_t; \
                 {kind} p; {declaration} @(posedge clk) 1'b0; end{kind} \
                 endmodule"
            );
            let result = parse(&source);
            assert!(
                result.errors.is_empty(),
                "{kind} {declaration}: {:?}",
                result.errors
            );
            let Some(Description::Module(m)) = result.source.descriptions.first() else {
                panic!("not a module");
            };
            let body = m
                .items
                .iter()
                .find_map(|i| match i {
                    ModuleItem::PropertyDeclaration(p) => p.body.clone(),
                    ModuleItem::SequenceDeclaration(s) => s.body.clone(),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("{kind} {declaration}: body dropped"));
            let text = format!("{body:?}");
            assert!(
                text.contains("$sva_locals") && text.contains("$sva_local\""),
                "{kind} {declaration}: {text}"
            );
        }
    }
}

/// §16.10 / §16.11: sequence match items parse as `$sva_match`.
#[test]
fn sequence_match_items_parse() {
    let source = r#"
module m;
  bit clk, a, b; int d;
  function void note(); endfunction
  property p; int x; @(posedge clk) (a, x = d, x += 1, x++) ##1 (b, note()) |-> d == x; endproperty
  sequence s(local input int v); (a, v = v + 1) ##1 d == v; endsequence
endmodule
"#;
    let result = parse(source);
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let text = format!("{:?}", result.source.descriptions);
    assert!(text.contains("$sva_match"), "{text}");
    assert!(text.contains("v$lf"), "{text}");
}

/// §16.12.16: a `case` body in a named property or sequence ends at
/// `endcase`, directly before `endproperty` / `endsequence` with no `;`;
/// the declaration keeps its body.
#[test]
fn case_property_body_in_named_declaration_is_kept() {
    let source = r#"
module m;
  bit a;
  logic [1:0] d;
  property p(logic [1:0] dd);
    case (dd)
      2'd0: a;
      default: 1'b0;
    endcase
  endproperty
  sequence s;
    case (d)
      2'd0: a;
      default: 1'b0;
    endcase
  endsequence
endmodule
"#;
    let result = parse(source);
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let text = format!("{:?}", result.source.descriptions);
    assert!(text.contains("CaseEq"), "{text}");
}

#[test]
fn assertion_body_expressions_are_not_local_declarations() {
    let source = r#"
module m;
  bit clk, a, b;
  typedef int sample_t;
  property p; @(posedge clk) a |=> b; endproperty
  property with_input(input bit expected); @(posedge clk) expected |=> b; endproperty
  sequence s; a ##1 b; endsequence
  sequence with_output(input bit expected, local output int stamp); expected ##1 b; endsequence
  sequence typed; sample_t'(a) == 0; endsequence
  sequence builtin; int'(a) == 0; endsequence
endmodule
"#;
    let result = parse(source);
    assert!(result.errors.is_empty(), "{:?}", result.errors);
}

#[test]
fn test_function_ports_implicit_packed() {
    let source = "module m; function void f(input [7:0] a); endfunction endmodule";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
}

#[test]
fn test_top_level_function() {
    let source = "function void f(input [7:0] a); endfunction";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
}

#[test]
fn test_begin_at_module_level() {
    let source = "module m; begin wire a; end endmodule";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
}

#[test]
fn test_assignment_pattern() {
    let source = "module m; initial pair = '{a:4'hA, b:4'h5}; endmodule";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
}

/// `pkg::type_t'{...}` is a typed assignment pattern. Release 0.11.3 only
/// folded a bare typedef name, so `dm::hartinfo_t'{...}` inside a
/// concatenation failed with `expected RBrace`.
#[test]
fn test_scoped_typed_assignment_pattern() {
    let source = "module m; initial p = {dm::hartinfo_t'{8'h0, 4'h2, 3'b0, 1'b1, dm::DataCount, dm::DataAddr}}; endmodule";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
    let ast = format!("{:?}", result.source);
    assert!(
        ast.contains("AssignmentPattern"),
        "scoped type prefix was not folded into an assignment pattern: {ast}"
    );
}

/// §10.9: `T'{...}` and `pkg::T'{...}` keep their type as a `TypedPattern`
/// wrapping the pattern.
#[test]
fn test_typed_assignment_pattern_keeps_type() {
    let source =
        "module m; initial begin p = s_t'{1, 0}; q = pkg::s_t'{a: 1, default: 0}; end endmodule";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
    let ast = format!("{:?}", result.source);
    assert_eq!(ast.matches("TypedPattern").count(), 2, "{ast}");
    assert!(ast.contains("name: \"s_t\""), "{ast}");
    assert!(ast.contains("name: \"pkg\""), "{ast}");
}

#[test]
fn test_associative_arrays() {
    let source = "module m; int aa [string]; int aa2 [*]; endmodule";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
}

#[test]
fn test_queues() {
    let source = "module m; int q [$]; int q2 [$:255]; endmodule";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
}

#[test]
fn test_interfaces_modports() {
    let source = "
        interface req_gnt_if;
          logic req;
          logic gnt;
          modport master (output req, input gnt);
          modport slave  (input req, output gnt);
        endinterface

        module req_master(req_gnt_if.master bus);
          initial bus.req = 1'b1;
        endmodule

        module req_slave(req_gnt_if.slave bus);
          always @(*) bus.gnt = bus.req;
        endmodule
    ";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
}

// IEEE 1800-2023 §25.3 / §25.7: a method prototype ends before the signal item.
#[test]
fn test_modport_method_prototypes() {
    let prefix = "interface bus_if; int value; task put(input int n); endtask function int get(input int a, input int b); return a+b; endfunction ";
    for member in [
        "import task put(input int n)",
        "export task put(input int)",
        "import function int get(input int a, input int b)",
    ] {
        let result = parse(&format!(
            "{prefix} modport user({member}, input value); endinterface"
        ));
        assert!(result.errors.is_empty(), "{member}: {:?}", result.errors);
    }
    for member in [
        "import task (input int n)",
        "import task put(input int n int)",
        "import task put(input int n) input value",
        "import function :final int get()",
    ] {
        let result = parse(&format!("{prefix} modport user({member}); endinterface"));
        assert!(!result.errors.is_empty(), "accepted {member}");
    }
    // An unclosed argument list must diagnose the semicolon, before trailing modules.
    let source = format!(
        "{prefix} modport user(import task put(input int n; endinterface {}",
        "module m; endmodule ".repeat(1000)
    );
    let result = parse(&source);
    assert!(!result.errors.is_empty());
    assert!(
        result.errors[0].span.start as usize <= source.find("n; endinterface").unwrap() + 1,
        "{:?}",
        result.errors[0]
    );
}

#[test]
fn test_module_header_imports() {
    let source = "
        package p;
        endpackage

        module m import p::*; (input logic a);
          initial a = 1'b0;
        endmodule
    ";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);

    let module = result
        .source
        .descriptions
        .iter()
        .find_map(|desc| match desc {
            Description::Module(module) if module.name.name == "m" => Some(module),
            _ => None,
        })
        .expect("module m not found");

    match module.items.first() {
        Some(ModuleItem::ImportDeclaration(import)) => {
            assert_eq!(import.items.len(), 1);
            assert_eq!(import.items[0].package.name, "p");
            assert!(import.items[0].item.is_none());
        }
        other => panic!(
            "expected header import as first module item, got {:?}",
            other
        ),
    }
}

#[test]
fn test_numeric_size_cast_expression() {
    let source = "module m; logic [31:0] x; initial x = 32'(1); endmodule";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
}

#[test]
fn test_scoped_constant_unpacked_dimension() {
    let source = "
        package ibex_pkg;
          localparam int IC_NUM_WAYS = 4;
        endpackage

        module m;
          logic [7:0] a [ibex_pkg::IC_NUM_WAYS-1:0];
        endmodule
    ";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
}

#[test]
fn test_processes_events() {
    let source = "
        module test;
          event ev;
          initial begin
            -> ev;
            ->> ev;
            @ev;
          end
        endmodule
    ";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
}

/// §9.4.2: a bare event control naming a member (`@vif.cb`, `@h.ev`) builds
/// the same one-term event expression as the parenthesized form. A plain name
/// keeps the bare form.
#[test]
fn bare_event_control_on_a_member() {
    for ctrl in ["@vif.cb", "@h.ev", "@cfg.vif.cb"] {
        let source = format!(
            "class E; event ev; endclass
             class D; E h; task t(); {ctrl}; endtask endclass"
        );
        let result = parse(&source);
        assert!(result.errors.is_empty(), "{ctrl}: {:?}", result.errors);
        let ast = format!("{:?}", result.source);
        assert!(ast.contains("EventExpr("), "{ctrl}: {ast}");
        assert!(!ast.contains("HierIdentifier("), "{ctrl}: {ast}");
        assert!(ast.contains("MemberAccess"), "{ctrl}: {ast}");
    }
    let result = parse("module m; event ev; initial @ev; endmodule");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    assert!(format!("{:?}", result.source).contains("HierIdentifier("));
}

/// §8.25, §25.9: a module-scope class variable specialized by a virtual
/// interface type (`holder #(virtual bus_if) h;`) keeps that type argument,
/// spelled as the procedural declaration spells it. It was dropped, so the
/// variable was built as the default specialization.
#[test]
fn module_class_var_keeps_virtual_interface_type_arg() {
    for (decl, arg) in [
        ("holder #(virtual bus_if) h;", "virtual bus_if"),
        (
            "holder #(virtual interface bus_if) h;",
            "virtual interface bus_if",
        ),
        ("holder #(virtual bus_if.mon) h;", "virtual bus_if . mon"),
        ("holder #(virtual bus_if #(4)) h;", "virtual bus_if#(4)"),
    ] {
        for source in [
            format!("module m; {decl} endmodule"),
            format!("module m; initial begin {decl} end endmodule"),
        ] {
            let result = parse(&source);
            assert!(result.errors.is_empty(), "{source}: {:?}", result.errors);
            let ast = format!("{:?}", result.source);
            assert!(ast.contains(&format!("name: {arg:?}")), "{source}: {ast}");
        }
    }
}

#[test]
fn test_semaphores() {
    let source = "
        module test;
          semaphore sem;
          initial begin
            sem = new(1);
            sem.get(1);
            sem.put(1);
          end
        endmodule
    ";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
}

/// §30.4 module path forms: parallel and full connections with polarity,
/// edge-sensitive paths with a data source, `if`/`ifnone`, selects on the
/// terminals, and 1/2/6/12-value delay lists with or without parentheses.
#[test]
fn test_specify_module_paths() {
    let source = "
        module c(input a, b, clk, input [1:0] d, output y, q, output [1:0] z);
          specify
            (a => y) = 5;
            (a, b *> y, q) = (1, 2);
            (a +=> y) = 1, 2;
            (d[0], d[1] -*> z[1:0]) = (1, 2, 3, 4, 5, 6);
            (posedge clk => (q +: b)) = (1:2:3, 4);
            (negedge clk *> (q : 1'b0)) = 1;
            if (a && !b) (a => y) = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12);
            ifnone (a => y) = 7;
            showcancelled y;
          endspecify
        endmodule
    ";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
    let Some(Description::Module(m)) = result.source.descriptions.first() else {
        panic!("module expected");
    };
    let sb = m
        .items
        .iter()
        .find_map(|i| match i {
            ModuleItem::SpecifyBlock(sb) => Some(sb),
            _ => None,
        })
        .expect("specify block");
    let names =
        |ids: &[crate::ast::Identifier]| ids.iter().map(|i| i.name.clone()).collect::<Vec<_>>();
    let p = &sb.paths;
    assert_eq!(p.len(), 8);
    assert_eq!(
        (names(&p[0].srcs), names(&p[0].dsts)),
        (vec!["a".into()], vec!["y".into()])
    );
    assert_eq!(p[0].delays.len(), 1);
    assert_eq!(names(&p[1].srcs), vec!["a", "b"]);
    assert_eq!(names(&p[1].dsts), vec!["y", "q"]);
    assert_eq!(p[1].delays.len(), 2);
    assert_eq!(p[2].delays.len(), 2);
    assert_eq!(names(&p[3].srcs), vec!["d", "d"]);
    assert_eq!(names(&p[3].dsts), vec!["z"]);
    assert_eq!(p[3].delays.len(), 6);
    assert_eq!(
        (names(&p[4].srcs), names(&p[4].dsts)),
        (vec!["clk".into()], vec!["q".into()])
    );
    assert_eq!(p[4].delays.len(), 2);
    assert_eq!(names(&p[5].dsts), vec!["q"]);
    assert!(p[6].cond.is_some() && !p[6].ifnone);
    assert_eq!(p[6].delays.len(), 12);
    assert!(p[7].cond.is_none() && p[7].ifnone);
}

/// §31 timing checks: edge controls (keyword and descriptor list), `&&&`
/// conditions, omitted arguments, and a specify-block `specparam` hoisted
/// to a module-level localparam.
#[test]
fn test_specify_timing_checks() {
    use crate::ast::decl::{TIMING_NEGEDGE, TIMING_POSEDGE, timing_edge_bit};
    let source = "
        module ff(input d, input clk, input en);
          reg n;
          specify
            specparam tSU = 1.5;
            $setuphold(posedge clk &&& en, d, tSU, 1, n, , , dclk, dd);
            $width(negedge clk, 2);
            $setup(d, edge[01, x1] clk, 3);
          endspecify
        endmodule
    ";
    let result = parse(source);
    assert!(result.errors.is_empty(), "Errors: {:?}", result.errors);
    let Some(Description::Module(m)) = result.source.descriptions.first() else {
        panic!("module expected");
    };
    assert!(
        m.items
            .iter()
            .any(|i| matches!(i, ModuleItem::LocalparamDeclaration(_)))
    );
    let sb = m
        .items
        .iter()
        .find_map(|i| match i {
            ModuleItem::SpecifyBlock(sb) => Some(sb),
            _ => None,
        })
        .expect("specify block");
    let tc = &sb.timing_checks;
    assert_eq!(tc.len(), 3);
    assert_eq!(tc[0].name, "$setuphold");
    assert_eq!(tc[0].args.len(), 9);
    let r = tc[0].args[0].as_ref().unwrap();
    assert_eq!(r.edges, Some(TIMING_POSEDGE));
    assert!(r.cond.is_some());
    assert_eq!(r.text, "posedge clk &&& en");
    assert!(tc[0].args[5].is_none() && tc[0].args[6].is_none());
    assert_eq!(sb.delayed_nets.len(), 2);
    assert_eq!(tc[1].args[0].as_ref().unwrap().edges, Some(TIMING_NEGEDGE));
    assert_eq!(
        tc[2].args[1].as_ref().unwrap().edges,
        Some(timing_edge_bit(0, 1) | timing_edge_bit(2, 1))
    );
}

/// §16.10: a match item can assign only a local variable.
#[test]
fn match_item_assignment_needs_a_local() {
    for body in [
        "property p; @(posedge clk) (a, d = 1) |-> b; endproperty",
        "sequence s; int v; (a, d++) ##1 b; endsequence",
        "ap: assert property (@(posedge clk) (a, d = 1) |-> b);",
    ] {
        let source = format!("module m; bit clk, a, b; int d; {body} endmodule");
        let result = parse(&source);
        assert!(
            result.errors.iter().any(|e| e
                .message
                .contains("illegal assignment to 'd' in a match item list")),
            "{body}: {:?}",
            result.errors
        );
    }
}

/// §16.9 Table 16-3: `##` binds looser than the expression operators and
/// tighter than the sequence `and` / `or`.
#[test]
fn cycle_delay_binds_looser_than_expression_operators() {
    let source = r#"
module m;
  bit clk, a, b, c, d;
  ap: assert property (@(posedge clk) a ##1 b == c);
  aq: assert property (@(posedge clk) a && b ##1 c || d);
  ar: assert property (@(posedge clk) a ##1 b and c ##1 d);
endmodule
"#;
    let result = parse(source);
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let text = format!("{:?}", result.source.descriptions);
    // `a ##1 (b == c)`: the equality is the delayed operand.
    let eq = text.find("op: Eq").expect("no equality");
    let hh = text.find("op: HashHash").expect("no delay");
    assert!(hh < eq, "`==` parsed outside the `##` operand: {text}");
    // `(a && b) ##1 (c || d)`: the conjunction is the left operand.
    let and = text.find("op: LogAnd").expect("no &&");
    let or = text.find("op: LogOr").expect("no ||");
    assert!(and < or, "{text}");
}

/// §16.9.3: sampled clock arguments do not change ordinary sequence actual parsing.
#[test]
fn sampled_clock_arguments_preserve_sequence_actuals() {
    let result = parse(
        "module m; bit clk, a; ap: assert property (@(posedge clk) $rose(a, @(posedge clk))); aq: assert property (seq(@(posedge clk) a)); endmodule",
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let Some(Description::Module(module)) = result.source.descriptions.first() else {
        panic!("not a module")
    };
    let assertions: Vec<_> = module
        .items
        .iter()
        .filter_map(|item| {
            if let ModuleItem::AssertionItem(a) = item {
                Some(a)
            } else {
                None
            }
        })
        .collect();
    assert!(format!("{:?}", assertions[0]).contains("$__xz_clocking_arg"));
    let sequence = format!("{:?}", assertions[1]);
    assert!(sequence.contains("name: \"a\""), "{sequence}");
    assert!(!sequence.contains("$__xz_clocking_arg"), "{sequence}");
}

/// §16.8.2, A.2.10: an event_expression actual of a sequence instance, positional or named,
/// parses to the edge marker a checker's event actual uses.
#[test]
fn event_expression_actuals_of_a_sequence_instance() {
    let result = parse(
        "module m; bit c, a; sequence q(event e); @(e) a; endsequence \
         a1: assert property (q(posedge c)); a2: assert property (q(.e(negedge c))); \
         a3: assert property (q(edge c)); endmodule",
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let Some(Description::Module(module)) = result.source.descriptions.first() else {
        panic!("not a module")
    };
    let text: Vec<String> = module
        .items
        .iter()
        .filter_map(|item| match item {
            ModuleItem::AssertionItem(a) => Some(format!("{a:?}")),
            _ => None,
        })
        .collect();
    assert_eq!(text.len(), 3);
    assert!(text[0].contains("\"$__posedge\""), "{}", text[0]);
    assert!(text[1].contains("\"$__negedge\""), "{}", text[1]);
    assert!(text[2].contains("\"$__edge\""), "{}", text[2]);
}

/// §16.12.9 / Table 16-3: a followed-by RHS is a property, associated right.
/// The cover of `src` in its only module, with its outer clock removed.
fn multiclock_cover_body(src: &str) -> crate::ast::expr::Expression {
    use crate::ast::expr::ExprKind;
    let result = parse(src);
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let Some(Description::Module(module)) = result.source.descriptions.first() else {
        panic!("not a module")
    };
    let a = module
        .items
        .iter()
        .find_map(|item| match item {
            ModuleItem::AssertionItem(a) => Some(a),
            _ => None,
        })
        .unwrap();
    let ExprKind::SvaClocked(bx_sva_clocked) = &a.expr.kind else {
        panic!("{:?}", a.expr)
    };
    (*bx_sva_clocked.body).clone()
}

/// The clocked operand right of the `##1` in `a ##1 <operand>`.
fn clocked_after_delay(body: &crate::ast::expr::Expression) -> &crate::ast::expr::Expression {
    use crate::ast::expr::{BinaryOp, ExprKind};
    let ExprKind::Binary {
        op: BinaryOp::SeqAnd,
        right,
        ..
    } = &body.kind
    else {
        panic!("{body:?}")
    };
    let ExprKind::Binary {
        op: BinaryOp::HashHash,
        right,
        ..
    } = &right.kind
    else {
        panic!("{right:?}")
    };
    right
}

#[test]
fn multiclock_sequence_keeps_its_second_clock() {
    use crate::ast::expr::ExprKind;
    use crate::ast::stmt::Edge;
    // §16.13.1: `@(posedge c2)` clocks `b ##1 c`, the rest of the operand.
    let body = multiclock_cover_body(
        "module m; bit c1,c2,a,b,c; cover property (@(posedge c1) a ##1 @(posedge c2) b ##1 c); endmodule",
    );
    let ExprKind::SvaClocked(bx_sva_clocked1) = &clocked_after_delay(&body).kind else {
        panic!("{body:?}")
    };
    assert_eq!(bx_sva_clocked1.events.len(), 1);
    assert_eq!(bx_sva_clocked1.events[0].edge, Some(Edge::Posedge));
    assert!(
        matches!(&bx_sva_clocked1.events[0].expr.kind, ExprKind::Ident(h) if h.path[0].name.name == "c2"),
        "{:?}",
        bx_sva_clocked1.events[0].expr
    );
    assert!(
        matches!(
            &bx_sva_clocked1.body.kind,
            ExprKind::Binary {
                op: crate::ast::expr::BinaryOp::SeqAnd,
                ..
            }
        ),
        "{body:?}"
    );
}

#[test]
fn multiclock_sequence_keeps_a_named_event_clock() {
    use crate::ast::expr::ExprKind;
    // §16.13.1, §9.4.2: `@e` without parentheses names the event `e`.
    let body = multiclock_cover_body(
        "module m; bit c1,a,b; event e; cover property (@(posedge c1) a ##1 @e b); endmodule",
    );
    let ExprKind::SvaClocked(bx_sva_clocked2) = &clocked_after_delay(&body).kind else {
        panic!("{body:?}")
    };
    assert_eq!(bx_sva_clocked2.events.len(), 1);
    assert_eq!(bx_sva_clocked2.events[0].edge, None);
    assert!(
        matches!(&bx_sva_clocked2.events[0].expr.kind, ExprKind::Ident(h) if h.path[0].name.name == "e"),
        "{:?}",
        bx_sva_clocked2.events[0].expr
    );
    assert!(
        matches!(&bx_sva_clocked2.body.kind, ExprKind::Ident(h) if h.path[0].name.name == "b"),
        "{body:?}"
    );
}

#[test]
fn followed_by_keeps_right_associated_property() {
    use crate::ast::expr::{BinaryOp, ExprKind};
    let result = parse(
        "module m; bit clk,a,b,c; ap: assert property (@(posedge clk) a #-# b |-> c); endmodule",
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let Some(Description::Module(module)) = result.source.descriptions.first() else {
        panic!("not a module")
    };
    let a = module
        .items
        .iter()
        .find_map(|item| {
            if let ModuleItem::AssertionItem(a) = item {
                Some(a)
            } else {
                None
            }
        })
        .unwrap();
    let ExprKind::SvaClocked(bx_sva_clocked3) = &a.expr.kind else {
        panic!("{:?}", a.expr)
    };
    let ExprKind::SystemCall(bx_system_call) = &bx_sva_clocked3.body.kind else {
        panic!("{:?}", bx_sva_clocked3.body)
    };
    assert_eq!(bx_system_call.name, "$sva_follow_overlap");
    assert!(
        matches!(
            &bx_system_call.args[1].kind,
            ExprKind::Binary {
                op: BinaryOp::OrMinusArrow,
                ..
            }
        ),
        "{:?}",
        bx_system_call.args[1]
    );
}

/// §6.11 / §8.25: explicit atom signing survives a type argument.
#[test]
fn type_keyword_specialization_keeps_signing() {
    let result = parse(
        "class C #(type T=int); endclass module m; C #(byte unsigned) u; C #(logic signed) s; endmodule",
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let text = format!("{:?}", result.source.descriptions);
    assert!(
        text.contains("TypeLiteral") && text.contains("Unsigned") && text.contains("Signed"),
        "{text}"
    );
}

/// §23.11: selected segments retain constant expressions in either bind form.
#[test]
fn bind_generate_target_selects() {
    for directive in [
        "bind top.bank[1-1].w.m mif mi();",
        "bind mem : top.bank[0].w.m, top.bank[1].w.m mif mi();",
    ] {
        let result = parse(directive);
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        let Some(Description::Bind(bind)) = result.source.descriptions.first() else {
            panic!("missing bind");
        };
        assert_eq!(bind.target_path.len(), 4);
        assert_eq!(bind.target_path[1].selects.len(), 1);
        if !bind.extra_paths.is_empty() {
            assert_eq!(bind.extra_paths[0][1].selects.len(), 1);
        }
    }
}

/// §23.8/§23.11: absolute bind paths start at the root hierarchy scope.
#[test]
fn bind_root_hierarchy_paths() {
    for directive in [
        "bind $root.top.m monitor b();",
        "bind $root.top.bank[2].m monitor b();",
        "bind mem : $root.top.m monitor b();",
        "bind mem : $root.top.m[0], $root.top.m[1] monitor b();",
        "bind $root.top.bank[SEL-1].m monitor b();",
    ] {
        let result = parse(directive);
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        let Some(Description::Bind(bind)) = result.source.descriptions.first() else {
            panic!("missing bind")
        };
        assert_eq!(bind.target_path[0].name.name, "$root");
        assert_eq!(bind.target_path[1].name.name, "top");
        for path in &bind.extra_paths {
            assert_eq!(path[0].name.name, "$root");
        }
    }
}

/// §23.11: a bind instantiation is a module, interface, program or checker
/// instantiation, so it can list several instances; each is bound.
#[test]
fn bind_instance_list() {
    for (directive, names) in [
        ("bind t c #(3) a(), b();", &["a", "b"][..]),
        ("bind t c a(), b[1:0](), d();", &["a", "b", "d"][..]),
        ("bind m : t.u1, t.u2 c #(.A(1)) x(), y();", &["x", "y"][..]),
    ] {
        let result = parse(directive);
        assert!(result.errors.is_empty(), "{directive}: {:?}", result.errors);
        let Some(Description::Bind(bind)) = result.source.descriptions.first() else {
            panic!("missing bind in {directive}");
        };
        let got: Vec<&str> = bind
            .instantiation
            .instances
            .iter()
            .map(|h| h.name.name.as_str())
            .collect();
        assert_eq!(got, names, "{directive}");
    }
    let result = parse("bind t c a(), b[1:0]();");
    let Some(Description::Bind(bind)) = result.source.descriptions.first() else {
        panic!("missing bind");
    };
    assert_eq!(bind.instantiation.instances[1].dimensions.len(), 1);
}

/// §23.11: a bind directive that cannot be read is reported, not dropped.
#[test]
fn unreadable_bind_directive_is_reported() {
    for directive in [
        "bind t c #(3) a() b();",
        "module m; bind t c a(),; endmodule",
    ] {
        let result = parse(directive);
        assert!(
            result.errors.iter().any(|e| e.message.contains("bind")),
            "{directive}: {:?}",
            result.errors
        );
    }
}

/// §25.9: a module-scope `virtual interface` declaration must report a
/// diagnostic instead of hanging. Previously `virtual interface vif;` shipped
/// the still-keyword `virtual` into `parse_identifier_starting_item`, whose
/// `parse_identifier()` returned `<e>` from the keyword WITHOUT bumping, and
/// `parse_module_items`'s progress guard (which only fired on a `None`)
/// never triggered -> the loop pushed a ModuleItem + Diagnostic per iteration
/// until it OOM'd. Now the `interface` spelling routes through
/// `parse_data_declaration` (like the `virtual <type> <name>;` spelling), and
/// the no-progress guard also covers a `Some` that consumed nothing.
#[test]
fn module_virtual_interface_spelling_does_not_loop() {
    // Malformed: `vif` is mistaken for the interface type, leaving no
    // declarator for the `;`.
    let result = parse("module top; virtual interface vif; endmodule");
    assert!(
        !result.errors.is_empty(),
        "expected a diagnostic, not a hang"
    );

    // Valid §25.9 spellings parse clean.
    for src in [
        "module top; virtual bus_if vif; endmodule",
        "module top; virtual req_if #(4).driver rd; endmodule",
        "interface bus_if; logic [3:0] d; modport driver(output d); endinterface \
         module top; virtual bus_if vif; endmodule",
    ] {
        let result = parse(src);
        assert!(result.errors.is_empty(), "{src}: {:?}", result.errors);
    }
}

fn class_constraint_items(result: &crate::ParseResult) -> Vec<crate::ast::decl::ConstraintItem> {
    use crate::ast::decl::ClassItem;
    let Some(Description::Class(class)) = result.source.descriptions.first() else {
        panic!("not a class")
    };
    class
        .items
        .iter()
        .find_map(|item| match item {
            ClassItem::Constraint(c) => Some(c.items.clone()),
            _ => None,
        })
        .expect("no constraint")
}

/// §18.5.2: `constraint_block_item ::= solve ... | constraint_expression`, so a
/// bare `{` at block-item level can only start an expression — here a
/// concatenation, which must not be consumed as a nested block.
#[test]
fn constraint_block_item_lbrace_is_concatenation() {
    use crate::ast::decl::ConstraintItem;
    let result = parse("class c; rand int a,b; constraint k { {a,b} inside {1,2}; } endclass");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let items = class_constraint_items(&result);
    // `inside` is an expression operator (§11.4.13), so the item is an
    // `Expr`, not the dedicated `ConstraintItem::Inside` fast path.
    let expr = match &items[0] {
        ConstraintItem::Expr(e) => e,
        ConstraintItem::Inside { expr, .. } => expr,
        other => panic!("{other:?}"),
    };
    let inner = match &expr.kind {
        crate::ast::expr::ExprKind::Inside(bx_inside) => { let expr = &bx_inside.expr; expr },
        other => panic!("{other:?}"),
    };
    assert!(
        matches!(inner.kind, crate::ast::expr::ExprKind::Concatenation(_)),
        "{inner:?}"
    );
}

/// §18.5.2: after `if (...)` the position is a `constraint_set`, where `{`
/// opens a nested block.
#[test]
fn constraint_set_lbrace_is_block() {
    use crate::ast::decl::ConstraintItem;
    let result =
        parse("class c; rand int a,b; constraint k { if (a) { b == 1; b == 2; } } endclass");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let items = class_constraint_items(&result);
    let ConstraintItem::IfElse { then_item, .. } = &items[0] else {
        panic!("{:?}", items[0])
    };
    let ConstraintItem::Block(inner) = &**then_item else {
        panic!("{then_item:?}")
    };
    assert_eq!(inner.len(), 2);
}

fn implication_constraint_items(
    result: &crate::ParseResult,
) -> Vec<crate::ast::decl::ConstraintItem> {
    use crate::ast::decl::ClassItem;
    let Some(Description::Class(class)) = result.source.descriptions.first() else {
        panic!("not a class")
    };
    class
        .items
        .iter()
        .find_map(|item| match item {
            ClassItem::Constraint(c) => Some(c.items.clone()),
            _ => None,
        })
        .expect("no constraint")
}

/// §18.5.3: `constraint_expression ::= expression [ -> constraint_set ]`. The
/// `->` is the constraint separator, not `LogImplies`, so its right side is a
/// `constraint_set` — here a block with two items.
#[test]
fn constraint_implication_rhs_is_block() {
    use crate::ast::decl::ConstraintItem;
    let result = parse("class c; rand int a,b; constraint k { a -> { b == 1; b == 2; } } endclass");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let items = implication_constraint_items(&result);
    let ConstraintItem::Implication { constraint, .. } = &items[0] else {
        panic!("{:?}", items[0])
    };
    let ConstraintItem::Block(inner) = &**constraint else {
        panic!("{constraint:?}")
    };
    assert_eq!(inner.len(), 2);
}

/// `a -> b;` used to be swallowed by the expression parser as
/// `BinaryOp::LogImplies`, so the solver never saw a constraint implication.
#[test]
fn constraint_implication_is_a_constraint_item() {
    use crate::ast::decl::ConstraintItem;
    use crate::ast::expr::ExprKind;
    let result = parse("class c; rand int a,b; constraint k { a -> b; } endclass");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let items = implication_constraint_items(&result);
    let ConstraintItem::Implication {
        condition,
        constraint,
        ..
    } = &items[0]
    else {
        panic!("{:?}", items[0])
    };
    assert!(
        matches!(condition.kind, ExprKind::Ident(_)),
        "{condition:?}"
    );
    let ConstraintItem::Expr(expr) = &**constraint else {
        panic!("{constraint:?}")
    };
    assert!(matches!(expr.kind, ExprKind::Ident(_)), "{expr:?}");
}

/// `->` is only a separator at the constraint-expression level: inside
/// parentheses it is the ordinary `LogImplies` operator (§11.4.8). The
/// `no_arrow` flag is scoped to one chain, not to the whole constraint.
#[test]
fn constraint_implication_inside_parens_is_logimplies() {
    use crate::ast::decl::ConstraintItem;
    use crate::ast::expr::{BinaryOp, ExprKind};
    let result = parse("class c; rand int a,b; constraint k { (a -> b); } endclass");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let items = implication_constraint_items(&result);
    let ConstraintItem::Expr(expr) = &items[0] else {
        panic!("{:?}", items[0])
    };
    let ExprKind::Paren(inner) = &expr.kind else {
        panic!("{expr:?}")
    };
    let ExprKind::Binary { op, .. } = &inner.kind else {
        panic!("{inner:?}")
    };
    assert_eq!(*op, BinaryOp::LogImplies);
}

/// §A.2.5: `packed_dimension ::= [ constant_range ] | unsized_dimension`, so
/// `bit [8]` is not legal. It is named once and recovered as `[7:0]`, instead
/// of the `expect(Colon)` cascade that also fails on the same `]`.
#[test]
fn packed_dimension_size_is_reported_once_and_recovered() {
    use crate::ast::decl::ModuleItem;
    use crate::ast::expr::{BinaryOp, ExprKind};
    use crate::ast::types::PackedDimension;
    let result = parse("module m; bit [8] x; endmodule");
    assert_eq!(result.errors.len(), 1, "{:?}", result.errors);
    assert!(
        result.errors[0].message.contains("packed dimension"),
        "{:?}",
        result.errors
    );
    let Some(Description::Module(m)) = result.source.descriptions.first() else {
        panic!("not a module")
    };
    let Some(ModuleItem::DataDeclaration(decl)) = m.items.first() else {
        panic!("{:?}", m.items.first())
    };
    let crate::ast::types::DataType::IntegerVector { dimensions, .. } = &decl.data_type else {
        panic!("{:?}", decl.data_type)
    };
    let PackedDimension::Range { left, right, .. } = &dimensions[0] else {
        panic!("{:?}", dimensions[0])
    };
    let ExprKind::Binary {
        op: BinaryOp::Sub, ..
    } = &left.kind
    else {
        panic!("{left:?}")
    };
    assert!(matches!(right.kind, ExprKind::Number(_)), "{right:?}");
}

/// The same bracket is legal as an unpacked dimension (§A.2.5:
/// `unpacked_dimension ::= [ constant_expression ]`), so it stays silent.
#[test]
fn unpacked_dimension_size_is_legal() {
    let result = parse("module m; bit x [8]; endmodule");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
}

/// The first expression statement of the first method in the first class.
fn class_method_expr(result: &crate::ParseResult) -> &crate::ast::expr::Expression {
    use crate::ast::decl::{ClassItem, ClassMethodKind};
    let Some(Description::Class(class)) = result.source.descriptions.first() else {
        panic!("not a class")
    };
    class
        .items
        .iter()
        .find_map(|item| match item {
            ClassItem::Method(m) => match &m.kind {
                ClassMethodKind::Function(f) => f.items.iter().find_map(|s| match &s.kind {
                    crate::ast::stmt::StatementKind::Expr(e) => Some(e),
                    _ => None,
                }),
                _ => None,
            },
            _ => None,
        })
        .expect("no expression statement")
}

/// §18.8 `randomize_call`: the argument parentheses are optional, so
/// `randomize with { ... }` is a complete inline-constraint clause.
#[test]
fn randomize_with_bare_constraint_block() {
    use crate::ast::expr::ExprKind;
    let result = parse(
        "class c; rand int x; \
         function void f(); this.randomize with { x > 0; }; endfunction endclass",
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let ExprKind::RandomizeWith(bx_randomize_with) = &class_method_expr(&result).kind else {
        panic!("{:?}", class_method_expr(&result))
    };
    assert!(
        matches!(&bx_randomize_with.call.kind, ExprKind::MemberAccess(_)),
        "{:?}",
        bx_randomize_with.call
    );
    assert_eq!(bx_randomize_with.constraints.len(), 1);
}

/// §18.8: `[ ( [ identifier_list ] ) ] constraint_block` — the parenthesized
/// identifier list may precede the block. The list names the variables to
/// randomize; the AST keeps only the block, so this pins that it is consumed.
#[test]
fn randomize_with_identifier_list_and_block() {
    use crate::ast::expr::ExprKind;
    let result = parse(
        "class c; rand int x, y; \
         function void f(); this.randomize() with (x, y) { x > y; }; endfunction endclass",
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let text = format!("{:?}", result.source.descriptions);
    assert!(text.contains("RandomizeWith"), "{text}");
    let statement = class_method_expr(&result);
    let ExprKind::RandomizeWith(bx_randomize_with1) = &statement.kind else {
        panic!("{statement:?}")
    };
    assert_eq!(bx_randomize_with1.constraints.len(), 1);
}

/// §18.8 requires the constraint block: the identifier list does not replace
/// it, so `with (x)` alone is a syntax error.
#[test]
fn randomize_with_identifier_list_requires_block() {
    let result = parse(
        "class c; rand int x; \
         function void f(); this.randomize with (x); endfunction endclass",
    );
    assert!(
        !result.errors.is_empty(),
        "{:?}",
        result.source.descriptions
    );
}

/// §18.8 vs. A.8.2: `with ( expression )` is the array-method filter, not a
/// randomize clause, so a non-randomize receiver keeps `WithClause`.
#[test]
fn array_method_with_filter_is_not_randomize() {
    let result = parse(
        "module m; int arr[$]; int y; \
         initial y = arr.sum with (item * 2); endmodule",
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let text = format!("{:?}", result.source.descriptions);
    assert!(text.contains("WithClause"), "{text}");
    assert!(!text.contains("RandomizeWith"), "{text}");
}

/// A compiler directive is not a statement — the A.6 statement grammar has no
/// directive production. A protected envelope inside a nested block ends just
/// before the if-block's `end`; dispatching `` `endprotect `` to
/// `parse_statement` consumed that `end` and desynced the rest of the file
/// (one such envelope produced 15 cascade errors in the corpus).
#[test]
fn protected_envelope_in_block_keeps_the_blocks_end() {
    let result =
        parse("module m; initial begin if (1) begin `protect x = 1; `endprotect end end endmodule");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
}

/// Same desync at a function body's terminator: that loop guards on
/// `endfunction`, not `end`, so the skip must hand the token back untouched.
#[test]
fn protected_envelope_in_function_keeps_the_endfunction() {
    let result =
        parse("module m; function void f(); `protect x = 1; `endprotect endfunction endmodule");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
}

/// And at a fork's `join`, which is the parallel block's terminator.
#[test]
fn protected_envelope_in_fork_keeps_the_join() {
    let result = parse("module m; initial fork `protect x = 1; `endprotect join endmodule");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
}

/// §18.5.3: operator recursion retains the constraint implication separator.
#[test]
fn constraint_operator_boundary_neighbors() {
    for head in [
        "a ? b : d",
        "a && b",
        "a ? (b -> d) : b",
        "(a ? b : d)",
        "a ? b : (d ? a : b)",
    ] {
        let source =
            format!("class c; rand bit a,b,d; constraint k {{ {head} -> {{ d == 1; }} }} endclass");
        let result = parse(&source);
        assert!(result.errors.is_empty(), "{source}: {:?}", result.errors);
        let items = class_constraint_items(&result);
        assert!(
            matches!(
                items[0],
                crate::ast::decl::ConstraintItem::Implication { .. }
            ),
            "{items:?}"
        );
    }
}

/// §18.5.2: a concatenation followed by an operator remains an expression.
#[test]
fn constraint_concatenation_operator_neighbors() {
    for tail in ["<-> a", "== 2'b01", "!= 2'b00", "inside {1,2}", "|| a"] {
        let source =
            format!("class c; rand bit a,b,d; constraint k {{ if (a) {{b,d}} {tail}; }} endclass");
        let result = parse(&source);
        assert!(result.errors.is_empty(), "{source}: {:?}", result.errors);
        let items = class_constraint_items(&result);
        let crate::ast::decl::ConstraintItem::IfElse { then_item, .. } = &items[0] else {
            panic!("{items:?}")
        };
        assert!(
            !matches!(**then_item, crate::ast::decl::ConstraintItem::Block(_)),
            "{then_item:?}"
        );
    }
}

/// §10.3.1: declaration drive strengths survive parsing into elaboration.
#[test]
fn net_declaration_strength_pairs_survive_parsing() {
    for pair in [
        "weak1,weak0",
        "strong1,strong0",
        "pull1,pull0",
        "supply1,supply0",
        "strong1,weak0",
    ] {
        let source = format!("module top; wire ({pair}) w=1'b1; endmodule");
        let result = parse(&source);
        assert!(result.errors.is_empty(), "{source}: {:?}", result.errors);
        let Description::Module(module) = &result.source.descriptions[0] else {
            panic!("module")
        };
        let crate::ast::decl::ModuleItem::NetDeclaration(net) = &module.items[0] else {
            panic!("net")
        };
        assert_eq!(net.strength(), Some(pair));
    }
}

/// aionhw/xezim-core#191: the reference census lives as long as the
/// compilation sessions that fed it. An inner session ending leaves the names
/// of the one still running; the last one releases them.
#[test]
fn reference_census_ends_with_its_last_session() {
    let has = || {
        crate::reference_census()
            .dotted
            .contains("zq_census_probe_191")
    };
    let outer = crate::census_session();
    {
        let _inner = crate::census_session();
        let result = parse("module m; initial top.zq_census_probe_191 = 1; endmodule");
        assert!(result.errors.is_empty(), "{:?}", result.errors);
    }
    assert!(has(), "the outer session still needs the census");
    drop(outer);
    assert!(!has(), "the last session releases the census");
}

/// §23.2.2.3: a later ANSI port that omits its direction, port kind and data
/// type takes all three from the previous port, as that port ended up. One
/// that gives any of them takes only an omitted direction; an omitted kind
/// follows the first-port rules and an omitted data type is `logic`
/// (aionhw/xezim#1078). The LRM's examples `mh16`-`mh21` are among the cases.
#[test]
fn ansi_port_inherits_only_when_it_omits_direction_kind_and_type() {
    use crate::ast::module::{AnsiPort, PortList};
    use crate::ast::types::{DataType, NetType, PortDirection};
    fn ports(header: &str) -> Vec<AnsiPort> {
        let result = parse(&format!("module m{header}; endmodule"));
        assert!(result.errors.is_empty(), "{header}: {:?}", result.errors);
        let Some(Description::Module(m)) = result.source.descriptions.first() else {
            panic!("{header}: no module");
        };
        let PortList::Ansi(ports) = &m.ports else {
            panic!("{header}: not an ANSI list");
        };
        ports.clone()
    }
    let packed = |p: &AnsiPort| match &p.data_type {
        Some(DataType::Implicit { dimensions, .. })
        | Some(DataType::IntegerVector { dimensions, .. }) => dimensions.len(),
        _ => 0,
    };
    // `clk` gives a direction, so it is a scalar `logic`; `rst_n` gives
    // nothing and inherits that from `clk`, not the type of `d`.
    let p = ports("(input logic [7:0] d, input clk, rst_n)");
    assert_eq!(p[1].direction, Some(PortDirection::Input));
    assert!(p[1].data_type.is_none(), "{:?}", p[1].data_type);
    assert_eq!(p[2].direction, Some(PortDirection::Input));
    assert!(p[2].data_type.is_none(), "{:?}", p[2].data_type);
    // mh0: a port kind alone opens an ANSI list; `y` takes `inout wire logic`.
    let p = ports("(wire x, y)");
    assert_eq!(p[1].net_type, Some(NetType::Wire));
    assert!(p[1].data_type.is_none(), "{:?}", p[1].data_type);
    // mh16: an implicit type opens one too, and `wire y` gives a kind, so it
    // is `inout wire logic y`.
    let p = ports("([5:0] x, wire y)");
    assert_eq!(packed(&p[0]), 1);
    assert_eq!(p[1].net_type, Some(NetType::Wire));
    assert!(p[1].data_type.is_none(), "{:?}", p[1].data_type);
    // mh17: `input var integer x, wire y` -> `input wire logic y`.
    let p = ports("(input var integer x, wire y)");
    assert_eq!(p[1].direction, Some(PortDirection::Input));
    assert!(!p[1].var_kw);
    assert!(p[1].data_type.is_none(), "{:?}", p[1].data_type);
    // mh19: `integer y` keeps the direction only.
    let p = ports("(output signed [5:0] x, integer y)");
    assert_eq!(p[1].direction, Some(PortDirection::Output));
    assert!(matches!(p[1].data_type, Some(DataType::IntegerAtom { .. })));
    assert!(p[1].net_type.is_none());
    // mh20: `y` gives nothing and takes `ref var logic [5:0]`.
    let p = ports("(ref [5:0] x, y)");
    assert_eq!(p[1].direction, Some(PortDirection::Ref));
    assert_eq!(packed(&p[1]), 1);
    // `var` and the net kind carry over with everything else.
    let p = ports("(output var logic [3:0] a, b, input wand [1:0] c, e)");
    assert!(p[1].var_kw);
    assert_eq!(packed(&p[1]), 1);
    assert_eq!(p[3].net_type, Some(NetType::Wand));
    assert_eq!(packed(&p[3]), 1);
    // A port that gives only a data type does not take the earlier kind.
    let p = ports("(input wand [1:0] c, logic [2:0] f)");
    assert_eq!(p[1].direction, Some(PortDirection::Input));
    assert!(p[1].net_type.is_none());
}

/// §6.21 with §25.9: a lifetime qualifies a virtual-interface local —
/// `automatic virtual <iface> v = vif;` and `static virtual …`, with the
/// optional `interface` keyword, parameter list and modport — and the
/// lifetime reaches the declaration. `virtual function` stays a
/// qualifier, not a type.
#[test]
fn lifetime_qualified_virtual_interface_locals() {
    for (decl, lifetime) in [
        ("automatic virtual alert_if v = vif;", "Automatic"),
        ("static virtual alert_if v = vif;", "Static"),
        ("automatic virtual interface alert_if v = vif;", "Automatic"),
        ("automatic virtual alert_if #(8).mp v = vif, w = vif;", "Automatic"),
        ("local automatic virtual alert_if v = vif;", "Automatic"),
    ] {
        let src = format!(
            "interface alert_if; logic ping; modport mp(output ping); endinterface \
             class c; virtual alert_if vif; task t(); {decl} endtask endclass"
        );
        let result = parse(&src);
        assert!(result.errors.is_empty(), "{decl}: {:?}", result.errors);
        let ast = format!("{:?}", result.source);
        assert!(
            ast.contains(&format!("lifetime: Some({lifetime})")),
            "{decl}: lifetime lost: {ast}"
        );
        assert!(ast.contains("Interface"), "{decl}: type lost: {ast}");
    }
    // The qualifier forms are untouched.
    let result = parse(
        "virtual class c; pure virtual function void f(); \
         virtual function void g(); endfunction endclass",
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    // `automatic virtual function` is not a declaration of a variable.
    let result = parse("class c; task t(); automatic virtual function void f(); endtask endclass");
    assert!(!result.errors.is_empty(), "automatic virtual function accepted");
}

/// §19.5/§19.6: a covergroup `iff` guard without the LRM's parentheses
/// (`cross ca, cb iff sof === 1;`) parses on a coverpoint, a bin, a cross
/// and a cross bin, and lands in the AST as the guard — not dropped.
#[test]
fn covergroup_iff_guard_unparenthesized() {
    let result = parse(
        "module top; bit sof; bit [1:0] a; bit [1:0] b;\n\
         covergroup cg;\n\
           ca: coverpoint a iff sof === 1 { bins lo = {0} iff sof === 1; }\n\
           cb: coverpoint b;\n\
           cx: cross ca, cb iff sof === 1 {\n\
             bins sel = binsof(ca) iff sof === 1;\n\
           }\n\
         endgroup\n\
         endmodule",
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let ast = format!("{:?}", result.source);
    assert_eq!(ast.matches("iff_guard: Some").count(), 4, "{ast}");
    // Strict mode (the default) warns once per unparenthesized guard.
    assert_eq!(result.warnings.len(), 4, "{:?}", result.warnings);
    assert!(
        result
            .warnings
            .iter()
            .all(|w| w.message.contains("without parentheses")),
        "{:?}",
        result.warnings
    );
}


/// §19.5.1.2/§19.5.1.1: a set_covergroup_expression bin body (`bins g = A;`)
/// and the own-coverpoint form (`bins q[] = cp with (expr);`) retain the
/// expression (and the `with` filter) in the AST — they were gobbled to
/// the terminating `;`, so the bins silently vanished.
#[test]
fn covergroup_set_expression_bins_retained() {
    let result = parse(
        "module top; int A[3]; int v; bit [2:0] y;\n\
         covergroup cg;\n\
           cp: coverpoint v { bins g = A; bins h[] = A iff (v > 0); }\n\
           b: coverpoint y { bins q[] = b with (item > 0); }\n\
         endgroup\n\
         endmodule",
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let bad = parse("module m; int v, A[2]; covergroup cg; cp: coverpoint v { bins b[] = A with (item>0); } endgroup endmodule");
    assert!(!bad.errors.is_empty());
    let ast = format!("{:?}", result.source);
    assert_eq!(ast.matches("set_expr: Some").count(), 3, "{ast}");
    assert_eq!(ast.matches("with_filter: Some").count(), 1, "{ast}");
}

/// §19.5/§19.6: a ternary on either side of a coverpoint `iff` guard, and
/// a cross tuple-list bin's guard, land in the AST as guards — the
/// expression parser's low-precedence `iff` op must not swallow them.
#[test]
fn covergroup_iff_guard_ternary_and_tuple() {
    let result = parse(
        "module top; bit sof; bit [1:0] a; bit [1:0] b;\n\
         covergroup cg;\n\
           ca: coverpoint a iff sof ? 1'b1 : 1'b0;\n\
           cb: coverpoint sof ? b : 2'd0 iff (sof === 1'b1);\n\
           cc: coverpoint sof ? b : 2'd0 iff sof === 1'b1;\n\
           cx: cross ca, cb { bins one = '{'{1,2}} iff sof === 1'b1; }\n\
         endgroup\n\
         endmodule",
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let ast = format!("{:?}", result.source);
    assert_eq!(ast.matches("iff_guard: Some").count(), 4, "{ast}");
}

/// §19.5/§19.6: the parenthesized guard is the LRM spelling and warns
/// about nothing; `iff (g) === 1` is not parenthesized as a whole and
/// does warn.
#[test]
fn covergroup_iff_guard_parenthesized_no_warning() {
    let result = parse(
        "module top; bit sof; bit [1:0] a;\
         covergroup cg;\
           ca: coverpoint a iff (sof === 1) { bins lo = {0} iff (sof === 1); }\
           cb: coverpoint a iff (sof) === 1;\
         endgroup \
         endmodule",
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    assert_eq!(result.warnings.len(), 1, "{:?}", result.warnings);
}

/// §19.5: every coverpoint bin kind routes its guard through the same
/// parse — transition, `wildcard`, `ignore_bins`, `illegal_bins` and
/// `default` bins included — and cross ignore/illegal bins too.
#[test]
fn covergroup_iff_guard_all_bin_kinds() {
    let result = parse(
        "module top; bit sof; bit [1:0] a; bit [1:0] b;\
         covergroup cg;\
           ca: coverpoint a {\
             bins tr = (0 => 1) iff sof === 1;\
             wildcard bins wc = {2'b0?} iff sof === 1;\
             ignore_bins ig = {2} iff sof === 1;\
             illegal_bins il = {3} iff sof === 1;\
             bins other = default iff sof === 1;\
           }\
           cb: coverpoint b;\
           cx: cross ca, cb {\
             ignore_bins xig = binsof(ca) iff sof === 1;\
             illegal_bins xil = binsof(cb) iff sof === 1;\
           }\
         endgroup \
         endmodule",
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let ast = format!("{:?}", result.source);
    assert_eq!(ast.matches("iff_guard: Some").count(), 7, "{ast}");
}

/// §19.5: a guard built from the loosest expression operators lands in
/// the guard whole — `->` and `<->` (Table 11-2), `||`, and an `inside`
/// set before the bins body — and the coverpoint expression survives.
#[test]
fn covergroup_iff_guard_low_precedence_operators() {
    let result = parse(
        "module top; bit sof; bit [1:0] a; bit [1:0] b;\
         covergroup cg;\
           ca: coverpoint a iff sof -> a == 0 { bins lo = {0}; }\
           cb: coverpoint b iff sof <-> a == 0;\
           cc: coverpoint a iff sof || b === 1;\
           cd: coverpoint b iff a inside {1, 2} { bins lo = {0}; }\
         endgroup \
         endmodule",
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let ast = format!("{:?}", result.source);
    assert_eq!(ast.matches("iff_guard: Some").count(), 4, "{ast}");
    assert!(ast.contains("LogImplies"), "arrow guard lost: {ast}");
    assert!(ast.contains("LogEquiv"), "equivalence guard lost: {ast}");
    assert!(ast.contains("LogOr"), "or guard lost: {ast}");
    assert!(ast.contains("Inside"), "inside guard lost: {ast}");
}

/// §22.14: the file name picks the keyword set — a `.v` file is
/// Verilog-2005, so `int` is a port name there and a type in a `.sv`
/// file, while `uwire` (the net type 1364-2005 added) stays reserved.
#[test]
fn language_mode_by_extension() {
    use crate::lexer::scanner::{LanguageMode, language_mode_for_file};
    assert_eq!(
        language_mode_for_file(Some("dut.v")),
        LanguageMode::Verilog2005
    );
    assert_eq!(
        language_mode_for_file(Some("dir/dut.vh")),
        LanguageMode::Verilog2005
    );
    assert_eq!(
        language_mode_for_file(Some("dut.sv")),
        LanguageMode::SystemVerilog
    );
    assert_eq!(
        language_mode_for_file(Some("dut.svh")),
        LanguageMode::SystemVerilog
    );
    assert_eq!(language_mode_for_file(None), LanguageMode::SystemVerilog);

    let src = "module m(input wire int, output wire o); assign o = int; endmodule";
    let v = crate::parse_for_file(src, Some(std::path::Path::new("m.v")));
    assert!(v.errors.is_empty(), "{:?}", v.errors);
    let sv = crate::parse_for_file(src, Some(std::path::Path::new("m.sv")));
    assert!(!sv.errors.is_empty(), "int port must fail as SystemVerilog");

    let uwire = "module m(output wire o); uwire w; assign w = 1'b1; assign o = w; endmodule";
    let v = crate::parse_for_file(uwire, Some(std::path::Path::new("m.v")));
    assert!(v.errors.is_empty(), "uwire net in a .v file: {:?}", v.errors);
}





/// §22.14/§23.3.2/§23.6: after a `.`, only a word a Verilog-1364 set
/// frees (plus the array methods `and`/`or`/`xor`) is a name. A word
/// every set reserves is still the "expected identifier" error, so
/// `u.end` and `.end(i)` cannot eat the enclosing construct.
#[test]
fn binding_name_only_legacy_keywords() {
    for src in [
        "module top; reg a; initial a = u.int; endmodule",
        "module top; reg i; dut u(.int(i)); endmodule",
        "module top; initial $display(arr.and); endmodule",
        "module top; initial $display(arr.unique); endmodule",
    ] {
        let result = parse(src);
        assert!(result.errors.is_empty(), "{src}: {:?}", result.errors);
    }
    for src in [
        "module top; reg a; initial begin a = u.end; end endmodule",
        "module top; reg i; dut u(.end(i)); endmodule",
        "module top; reg a; initial a = u.begin; endmodule",
        "module top; reg a; initial a = u.module; endmodule",
    ] {
        let result = parse(src);
        assert!(
            result
                .errors
                .iter()
                .any(|e| e.message.contains("expected identifier")),
            "{src}: {:?}",
            result.errors
        );
    }
}

/// §22.14, Table 22-2: the full partition of the lexer's keyword table
/// against the 1364-2005 set a `.v` file is read with. Every word a
/// later standard reserved lexes as an identifier in a `.v` file (the
/// spot checks: `unsigned` is 1364-2001 and stays reserved; `timeunit`,
/// `binsof`, `wildcard`, `clocking`, `package` are SystemVerilog and
/// are freed), and every 1364-2005 keyword stays reserved there. All
/// of them are keywords in a `.sv` file. `wreal` is the one
/// Verilog-AMS word in the table, freed with the SystemVerilog set.
#[test]
fn keyword_table_partition_against_verilog_2005() {
    use crate::lexer::{Lexer, TokenKind};
    const FREED: &[&str] = &[
        "accept_on", "alias", "always_comb", "always_ff", "always_latch", "assert",
        "assume", "before", "bind", "bins", "binsof", "bit",
        "break", "byte", "chandle", "checker", "class", "clocking",
        "const", "constraint", "context", "continue", "cover", "covergroup",
        "coverpoint", "cross", "dist", "do", "endchecker", "endclass",
        "endclocking", "endgroup", "endinterface", "endpackage", "endprogram", "endproperty",
        "endsequence", "enum", "eventually", "expect", "export", "extends",
        "extern", "final", "first_match", "foreach", "forkjoin", "global",
        "iff", "ignore_bins", "illegal_bins", "implements", "implies", "import",
        "inside", "int", "interconnect", "interface", "intersect", "join_any",
        "join_none", "let", "local", "logic", "longint", "matches",
        "modport", "nettype", "new", "nexttime", "null", "package",
        "packed", "priority", "program", "property", "protected", "pure",
        "rand", "randc", "randcase", "randsequence", "ref", "reject_on",
        "restrict", "return", "s_always", "s_eventually", "s_nexttime", "s_until",
        "s_until_with", "sequence", "shortint", "shortreal", "soft", "solve",
        "static", "string", "strong", "struct", "super", "sync_accept_on",
        "sync_reject_on", "tagged", "this", "throughout", "timeprecision", "timeunit",
        "type", "typedef", "union", "unique", "unique0", "until",
        "until_with", "untyped", "var", "virtual", "void", "wait_order",
        "weak", "wildcard", "with", "within", "wreal",
    ];
    const RESERVED: &[&str] = &[
        "always", "and", "assign", "automatic", "begin", "buf",
        "bufif0", "bufif1", "case", "casex", "casez", "cell",
        "cmos", "config", "deassign", "default", "defparam", "design",
        "disable", "edge", "else", "end", "endcase", "endconfig",
        "endfunction", "endgenerate", "endmodule", "endprimitive", "endspecify", "endtable",
        "endtask", "event", "for", "force", "forever", "fork",
        "function", "generate", "genvar", "highz0", "highz1", "if",
        "ifnone", "incdir", "include", "initial", "inout", "input",
        "instance", "integer", "join", "large", "liblist", "library",
        "localparam", "macromodule", "medium", "module", "nand", "negedge",
        "nmos", "nor", "noshowcancelled", "not", "notif0", "notif1",
        "or", "output", "parameter", "pmos", "posedge", "primitive",
        "pull0", "pull1", "pulldown", "pullup", "pulsestyle_ondetect", "pulsestyle_onevent",
        "rcmos", "real", "realtime", "reg", "release", "repeat",
        "rnmos", "rpmos", "rtran", "rtranif0", "rtranif1", "scalared",
        "showcancelled", "signed", "small", "specify", "specparam", "strong0",
        "strong1", "supply0", "supply1", "table", "task", "time",
        "tran", "tranif0", "tranif1", "tri", "tri0", "tri1",
        "triand", "trior", "trireg", "unsigned", "use", "uwire",
        "vectored", "wait", "wand", "weak0", "weak1", "while",
        "wire", "wor", "xnor", "xor",
    ];
    let kind = |word: &str, file: &str| Lexer::new_for_file(word, Some(file)).tokenize()[0].kind;
    // §22.14. The token-dump API must follow the file language too.
    assert_eq!(crate::tokenize_for_file("int", Some("dut.v"))[0].kind, TokenKind::Identifier);
    assert_eq!(crate::tokenize_for_file("int", Some("dut.sv"))[0].kind, TokenKind::KwInt);
    for word in FREED {
        assert_eq!(
            kind(word, "dut.v"),
            TokenKind::Identifier,
            "{word} must be a name in a .v file"
        );
        assert_ne!(
            kind(word, "dut.sv"),
            TokenKind::Identifier,
            "{word} must stay a keyword in a .sv file"
        );
    }
    for word in RESERVED {
        assert_ne!(
            kind(word, "dut.v"),
            TokenKind::Identifier,
            "{word} must stay reserved in a .v file"
        );
        assert_ne!(
            kind(word, "dut.sv"),
            TokenKind::Identifier,
            "{word} must stay a keyword in a .sv file"
        );
    }
}
/// §5.2 lists only ASCII white space, but a no-break space pasted from a
/// document is invisible in an editor: it is read as white space between
/// tokens (and ends an escaped identifier, §5.6.1), while staying exact
/// inside a string literal. A byte-order mark at the head of the file is
/// an encoding signature, read the same way.
#[test]
fn no_break_space_and_bom_are_white_space() {
    let nbsp = parse(
        "module m;\n\u{a0} initial begin\n\u{a0}\u{a0} $display(\"hi\");\n\u{a0} end\nendmodule\n",
    );
    assert!(nbsp.errors.is_empty(), "{:?}", nbsp.errors);
    let escaped = parse("module m; logic \\foo\u{a0}; initial \\foo\u{a0}= 1; endmodule");
    assert!(escaped.errors.is_empty(), "{:?}", escaped.errors);
    let in_string = parse("module m; initial $display(\"a\u{a0}b\"); endmodule");
    assert!(in_string.errors.is_empty(), "{:?}", in_string.errors);
    // A string is a byte string (§5.9): the NBSP's two source bytes are
    // kept as the two Latin-1 chars of the internal byte form, not
    // collapsed to a space or one char.
    assert!(
        format!("{:?}", in_string.source).contains(&format!("a{}\\u{{a0}}b", '\u{c2}')),
        "string bytes changed: {:?}",
        in_string.source
    );
    let bom = parse("\u{feff}module m; endmodule");
    assert!(bom.errors.is_empty(), "{:?}", bom.errors);
    // A BOM before a directive is the same signature, not text.
    let bom_directive = parse("\u{feff}`define W 8\nmodule m; logic [`W-1:0] x; endmodule");
    assert!(bom_directive.errors.is_empty(), "{:?}", bom_directive.errors);
    // Mid-file, a BOM is stray non-ASCII text and errors like any other.
    let mid = parse("module m;\u{feff} endmodule");
    assert!(!mid.errors.is_empty(), "mid-file BOM accepted");
    // The BOM is stripped, not blanked: line-1 columns count from the
    // first real character, so the smart quote below is in column 36,
    // exactly where it sits without a BOM.
    let bom_col = parse("\u{feff}module m; initial begin int x; x = \u{201c}hi\u{201d}; end endmodule");
    assert!(!bom_col.errors.is_empty(), "smart quotes accepted");
    let rendered = crate::diagnostics::render_diagnostic(
        &bom_col.errors[0],
        &bom_col.source_text,
        bom_col.line_map.as_ref(),
        "top.sv",
    );
    assert!(rendered.contains(":1:36:"), "{rendered}");
}

/// An unclosed block comment is comment text to end of input, even when
/// it ends inside the bytes of a multi-byte character (`/* é`): neither
/// the preprocessor's comment blanking nor the lexer may resume scanning
/// one byte short of the end and slice the source mid-character.
#[test]
fn unclosed_block_comment_ending_in_utf8_does_not_panic() {
    for src in [
        "module m; endmodule\n/* \u{e9}",
        "module m; /* \u{e9}",
        "/* \u{201c}",
        "module m; endmodule /*",
        "module m; endmodule /*\n",
    ] {
        let result = parse(src);
        let _ = crate::lexer::Lexer::new(src).tokenize();
        for diag in &result.errors {
            let rendered = crate::diagnostics::render_diagnostic(
                diag,
                &result.source_text,
                result.line_map.as_ref(),
                "top.sv",
            );
            assert!(rendered.contains("error:"), "{src:?}: {rendered}");
        }
    }
}

/// Stray non-ASCII text in code (smart quotes pasted from a document) is
/// a clean parse error pointing at the character — one Unknown token per
/// character, and diagnostic rendering that never panics on a char
/// boundary, even for a synthetic span landing inside a character.
#[test]
fn stray_non_ascii_is_a_clean_parse_error() {
    let result = parse("module m; initial begin int x; x = \u{201c}hi\u{201d}; end endmodule");
    assert!(!result.errors.is_empty(), "smart quotes accepted");
    for diag in &result.errors {
        let mapped = crate::diagnostics::render_diagnostic(
            diag,
            &result.source_text,
            result.line_map.as_ref(),
            "top.sv",
        );
        assert!(mapped.contains("error:"), "{mapped}");
        let plain =
            crate::diagnostics::render_diagnostic(diag, &result.source_text, None, "top.sv");
        assert!(plain.contains("error:"), "{plain}");
    }
    // A span starting and ending inside multi-byte characters renders at
    // those characters (floored start, ceiled end), in both locate paths.
    let text = "ab \u{201c}cd\u{201d} ef\n";
    let open = text.find('\u{201c}').unwrap();
    let close = text.find('\u{201d}').unwrap();
    let span = crate::ast::Span::from_usize(open + 1, close + 2);
    let loc = crate::diagnostics::locate(text, None, "top.sv", span);
    assert_eq!((loc.line, loc.col, loc.len), (1, 4, 4), "{loc:?}");
    let rendered = crate::diagnostics::render(
        "error",
        "probe",
        &crate::diagnostics::locate(text, result.line_map.as_ref(), "top.sv", span),
    );
    assert!(rendered.contains("error: probe"), "{rendered}");
}

/// §8.25 with §12.7.3: a `foreach` array may be named through a
/// parameterized class scope. The array expression takes the same
/// `MemberAccess(Specialization(…), member)` shape an ordinary
/// `cls#(params)::member` reference carries; an unparameterized array
/// keeps its flat hierarchical-identifier shape.
#[test]
fn foreach_over_parameterized_class_scope() {
    for (header, shape) in [
        ("p::lib#(W)::seqs[i]", "Specialization"),
        ("lib#(W)::seqs[i]", "Specialization"),
        ("p::outer#(1)::inner#(2)::seqs[i]", "Specialization"),
        ("p::lib#(.W(W))::seqs[i, j]", "Specialization"),
        ("p::lib#(other::cls#(int))::seqs[i]", "Specialization"),
        ("p::lib#(W)::a[k][i]", "Index"),
        ("p::lib#(W)::o[k].arr[i]", "MemberAccess"),
        ("p::lib::seqs[i]", "Ident"),
        ("u.sub[0].arr[i]", "Ident"),
    ] {
        let src = format!(
            "module m; initial begin int k; foreach ({header}) $display(\"%0d\", k); end endmodule"
        );
        let result = parse(&src);
        assert!(result.errors.is_empty(), "{header}: {:?}", result.errors);
        let ast = format!("{:?}", result.source);
        assert!(ast.contains("Foreach"), "{header}: {ast}");
        assert!(ast.contains(shape), "{header}: no {shape} in {ast}");
    }
    // A parameterized scope with no member names no array.
    let result = parse("module m; initial foreach (p::lib#(8)[i]) $display(i); endmodule");
    assert!(
        result
            .errors
            .iter()
            .any(|e| e.message.contains("parameterized class scope")),
        "{:?}",
        result.errors
    );
}

/// §14.3: one edge of a named signal clocks the block itself. Any other
/// clocking event changes a hidden variable, whose process holds the event,
/// and an edge skew keeps the signal it names.
#[test]
fn clocking_event_forms() {
    let block = |event: &str| {
        let src =
            format!("module m; clocking cb @{event}; output negedge o; endclocking endmodule");
        let result = parse(&src);
        assert!(result.errors.is_empty(), "{event}: {:?}", result.errors);
        let Some(Description::Module(module)) = result.source.descriptions.first() else {
            panic!("not a module")
        };
        let cb = module.items.iter().find_map(|item| match item {
            ModuleItem::ClockingDeclaration(c) => Some(c.clone()),
            _ => None,
        });
        let events = module.items.iter().find_map(|item| match item {
            ModuleItem::AlwaysConstruct(a) => Some(format!("{:?}", a.stmt)),
            _ => None,
        });
        (cb.expect("the block"), events)
    };
    for event in ["(posedge clk)", "(negedge i.clk)", "(edge clk)"] {
        let (cb, events) = block(event);
        assert!(cb.clock_signal.unwrap().name.ends_with("clk"), "{event}");
        assert!(
            cb.clock_edge.is_some() && cb.skew_clock.is_none() && events.is_none(),
            "{event}"
        );
    }
    for (event, skew_clock) in [
        ("(posedge clk iff en)", "clk"),
        ("(posedge clk or negedge en)", "clk"),
        ("(posedge i.clk iff en)", "i.clk"),
        ("(clk)", "clk"),
        ("clk", "clk"),
        ("(posedge v[1])", "__xz_clocking_event_cb$clock"),
        ("(posedge (clk & en))", "__xz_clocking_event_cb$clock"),
    ] {
        let (cb, events) = block(event);
        assert_eq!(
            cb.clock_signal.unwrap().name,
            "__xz_clocking_event_cb",
            "{event}"
        );
        assert!(cb.clock_edge.is_none(), "{event}");
        assert_eq!(cb.skew_clock.unwrap().name, skew_clock, "{event}");
        assert_eq!(
            events.unwrap().contains("iff: Some"),
            event.contains("iff"),
            "{event}"
        );
    }
}

/// §16.9.3: the clocking argument keeps a guard and every event of a list.
#[test]
fn sampled_clock_argument_forms() {
    for (event, args) in [
        ("@(posedge clk)", 2),
        ("@clk", 2),
        ("@(posedge v[1])", 2),
        ("@(posedge clk iff en)", 3),
        ("@(posedge clk or negedge en)", 6),
        ("@(clk, posedge en iff a, v)", 9),
    ] {
        let src = format!("module m; initial r = $past(a, 1, , {event}); endmodule");
        let result = parse(&src);
        assert!(result.errors.is_empty(), "{event}: {:?}", result.errors);
        let Some(Description::Module(module)) = result.source.descriptions.first() else {
            panic!("not a module")
        };
        let Some(ModuleItem::InitialConstruct(initial)) = module.items.first() else {
            panic!("not an initial procedure")
        };
        let crate::ast::stmt::StatementKind::BlockingAssign { rvalue, .. } = &initial.stmt.kind
        else {
            panic!("not an assignment")
        };
        let crate::ast::expr::ExprKind::SystemCall(past) = &rvalue.kind else {
            panic!("not a call")
        };
        let crate::ast::expr::ExprKind::SystemCall(clock) = &past.args[3].kind else {
            panic!("no clocking argument")
        };
        assert_eq!(
            (clock.name.as_str(), clock.args.len()),
            ("$__xz_clocking_arg", args),
            "{event}"
        );
    }
}
