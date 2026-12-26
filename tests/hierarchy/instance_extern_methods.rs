//! IEEE 1800-2023 §8.24 with §8.3 and §23.6: every instance of a module,
//! interface or program has its own copy of the classes declared there, and
//! an out-of-block method body belongs to each copy.

use xezim_core::{
    ElaboratedModule,
    ast::decl::{ClassMethodKind, ClassQualifier},
};

fn try_elaborate(source: &str) -> Result<ElaboratedModule, String> {
    xezim_core::parse_and_elaborate_multi(
        &[source.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .map(|r| r.1)
}

fn elaborate(source: &str) -> ElaboratedModule {
    try_elaborate(source).expect("elaborate")
}

/// The statements of `class::method`, which must have a body.
fn body(elab: &ElaboratedModule, class: &str, method: &str) -> String {
    let class_def = elab.classes.get(class).unwrap_or_else(|| {
        panic!(
            "no class {class} among {:?}",
            elab.classes.keys().collect::<Vec<_>>()
        )
    });
    match &class_def.methods[method].kind {
        ClassMethodKind::Function(f) => format!("{:?}", f.items),
        ClassMethodKind::Task(t) if !t.items.is_empty() => format!("{:?}", t.items),
        other => panic!("{class}::{method} has no body: {other:?}"),
    }
}

fn rejected(source: &str, needle: &str) {
    match try_elaborate(source) {
        Err(e) => assert!(e.contains(needle), "expected `{needle}` in: {e}"),
        Ok(_) => panic!("must be rejected: {needle}"),
    }
}

/// A prototype and its body name the same module class, whatever the
/// instance's copy of it is called; each instance's copy has the bodies.
#[test]
fn every_instance_has_the_bodies() {
    let elab = elaborate(
        "module child;\n\
           class model; int v; endclass\n\
           class proc; int got;\n\
             extern function void init(input model m);\n\
             extern function model make(int v);\n\
             extern task add(input model m, output int sum);\n\
           endclass\n\
           function void proc::init(input model m); got = m.v; endfunction\n\
           function model proc::make(int v); model m = new; m.v = v; return m; endfunction\n\
           task proc::add(input model m, output int sum); sum = m.v; endtask\n\
         endmodule\n\
         module top; child a(); child b(); endmodule",
    );
    for inst in ["a", "b"] {
        for method in ["init", "make", "add"] {
            body(&elab, &format!("{inst}.proc"), method);
        }
        // The body's types are the instance's, as its header's are.
        let make = body(&elab, &format!("{inst}.proc"), "make");
        assert!(make.contains(&format!("{inst}.model")), "{make}");
    }
}

/// §8.24: the prototype's qualifiers and default arguments stay with the
/// method; constructors and nested classes' methods (§8.23) are bodies too.
#[test]
fn qualifiers_defaults_and_nested_classes() {
    let elab = elaborate(
        "module child;\n\
           class outer;\n\
             class inner; int v; extern function new(int v = 5); extern function int get(); endclass\n\
             extern static function int twice(int x = 2);\n\
             extern virtual function int who();\n\
             function int inner::get(); return v; endfunction\n\
           endclass\n\
           function outer::inner::new(int v); this.v = v; endfunction\n\
           function int outer::twice(int x); return 2 * x; endfunction\n\
           function int outer::who(); return 1; endfunction\n\
         endmodule\n\
         module top; child a(); child b(); endmodule",
    );
    for inst in ["a", "b"] {
        let outer = &elab.classes[&format!("{inst}.outer")];
        let twice = &outer.methods["twice"];
        assert!(twice.qualifiers.contains(&ClassQualifier::Static));
        let ClassMethodKind::Function(f) = &twice.kind else {
            panic!("twice has no body");
        };
        assert!(
            f.ports[0].default.is_some(),
            "the prototype's default is kept"
        );
        assert!(
            outer.methods["who"]
                .qualifiers
                .contains(&ClassQualifier::Virtual)
        );
        assert!(
            !outer.methods.contains_key("get"),
            "`inner::get` is the nested class's"
        );
        let inner = format!("{inst}.outer::inner");
        body(&elab, &inner, "new");
        body(&elab, &inner, "get");
    }
}

/// §8.24: `C::f` declares no `f` in the module, so `new` stays the constructor
/// call it is and an imported `f` stays visible.
#[test]
fn methods_hide_no_name_of_the_module() {
    let elab = elaborate(
        "package p; function int f(); return 100; endfunction endpackage\n\
         module child; import p::*;\n\
           class C; extern function new(int v); extern function int f(); endclass\n\
           function C::new(int v); endfunction\n\
           function int C::f(); return 1; endfunction\n\
           C c; int a;\n\
           initial begin c = new(4); a = f(); end\n\
         endmodule\n\
         module top; child u(); endmodule",
    );
    let initial = format!("{:?}", elab.initial_blocks);
    assert!(!initial.contains("\"u.new\""), "{initial}");
    assert!(!initial.contains("\"u.f\""), "{initial}");
}

/// §27: a class of a generate block, in an instance and in the top module.
#[test]
fn generate_block_classes() {
    let block = |class: &str| {
        format!(
            "if (1) begin : gb\n\
               class {class}; extern function int f(); extern task t(output int r); endclass\n\
               function int {class}::f(); return 1; endfunction\n\
               task {class}::t(output int r); r = 1; endtask\n\
             end"
        )
    };
    let elab = elaborate(&format!(
        "module child; {} endmodule\n\
         module top; child a(); child b(); {} endmodule",
        block("C"),
        block("D"),
    ));
    for class in ["D", "a.C", "b.C"] {
        body(&elab, class, "f");
        body(&elab, class, "t");
    }
}

/// An interface and a program instance.
#[test]
fn interface_and_program_classes() {
    let elab = elaborate(
        "interface bus; class drv; extern task put(int v); endclass\n\
           int seen; task drv::put(int v); seen = v; endtask endinterface\n\
         program pgm; class P; extern function int f(); endclass\n\
           function int P::f(); return 1; endfunction endprogram\n\
         module top; bus b0(); bus b1(); pgm p(); endmodule",
    );
    body(&elab, "b0.drv", "put");
    body(&elab, "b1.drv", "put");
    body(&elab, "p.P", "f");
}

/// §23.9: one class name in the top, two children and an uninstantiated
/// module is four classes (keyed by their module); a body completes its own
/// module's only.
#[test]
fn same_class_name_in_several_modules() {
    let module = |name: &str, header: &str, items: &str| {
        format!(
            "module {name}; class C; extern function {header}; endclass\n\
             function {}; return 1; endfunction {items} endmodule\n",
            header.replacen("f(", "C::f(", 1)
        )
    };
    let source = [
        module("child", "int f()", ""),
        module("other", "bit f(int x, int y)", ""),
        module("unused", "real f(int z)", ""),
        module("top", "byte f(int w)", "child a(); other b();"),
    ]
    .concat();
    let elab = elaborate(&source);
    for (class, ports) in [("top::C", 1), ("a.child::C", 0), ("b.other::C", 2)] {
        let ClassMethodKind::Function(f) = &elab.classes[class].methods["f"].kind else {
            panic!("{class}::f has no body");
        };
        assert_eq!(f.ports.len(), ports, "{class}");
    }
}

/// §8.24: `C::f` is the class's method, never the module's subroutine `f`.
#[test]
fn method_does_not_replace_the_module_subroutine() {
    let elab = elaborate(
        "module child;\n\
           function int f(int x); return x; endfunction\n\
           task t(int x); endtask\n\
           class C; extern function int f(); extern task t(); extern function int g(); endclass\n\
           function int C::f(); return 1; endfunction\n\
           task C::t(); $display; endtask\n\
           function int C::g(); return 1; endfunction\n\
         endmodule\n\
         module top; child a(); endmodule",
    );
    assert_eq!(elab.functions["a.f"].ports.len(), 1);
    assert_eq!(elab.tasks["a.t"].ports.len(), 1);
    assert!(!elab.functions.contains_key("a.g"));
}

/// §6.18, §8.24: the two headers may spell one type differently, through the
/// module's typedefs, the class's, or the class scope.
#[test]
fn typedef_spellings_match() {
    let elab = elaborate(
        "module child;\n\
           typedef int T; typedef T U; typedef bit [7:0] byte_t;\n\
           class C #(type P = int);\n\
             typedef int unsigned key_t;\n\
             extern function T f(U x, byte_t b);\n\
             extern function key_t k(int unsigned x);\n\
             extern function P p(P x);\n\
           endclass\n\
           function int C::f(T x, bit [7:0] b); return x; endfunction\n\
           function C::key_t C::k(key_t x); return x; endfunction\n\
           function C::P C::p(P x); return x; endfunction\n\
         endmodule\n\
         module top; child a(); child b(); endmodule",
    );
    for class in ["a.C", "b.C"] {
        for method in ["f", "k", "p"] {
            body(&elab, class, method);
        }
    }
}

/// §8.24: a header names the class's own return type `C::byte_t`; the method
/// returns what its prototype says, in the top module as in an instance.
#[test]
fn return_type_is_the_prototypes() {
    let class = "class C;\n\
                   typedef logic [7:0] byte_t;\n\
                   extern function byte_t f(byte_t x);\n\
                   function byte_t in_class(byte_t x); return x + 1; endfunction\n\
                 endclass\n\
                 function C::byte_t C::f(byte_t x); return x + 1; endfunction";
    let elab = elaborate(&format!(
        "module child; {} endmodule\n\
         module top; {class} child a(); child b(); endmodule",
        class.replace("C", "K"),
    ));
    for class in ["C", "a.K", "b.K"] {
        let returns = |method: &str| match &elab.classes[class].methods[method].kind {
            ClassMethodKind::Function(f) => format!("{:?}", f.return_type),
            other => panic!("{class}::{method}: {other:?}"),
        };
        // Spans aside, both name the type one way.
        assert!(!returns("f").contains("TypeScope"), "{}", returns("f"));
        assert_eq!(
            returns("f").contains("byte_t"),
            returns("in_class").contains("byte_t")
        );
    }
}

/// §8.24: an instance's bodies are held to their prototypes as any other's.
#[test]
fn mismatches_are_rejected() {
    let child = |items: &str| {
        format!("module child; {items} endmodule\nmodule top; child a(); child b(); endmodule")
    };
    let model = "class model; endclass class other; endclass";
    rejected(
        &child(&format!(
            "{model} class C; extern function void f(model m); endclass\n\
             function void C::f(other m); endfunction"
        )),
        "Type of argument 'm' for extern method 'C::f' does not match",
    );
    // §6.18: a forward typedef names no type of its own.
    rejected(
        &child(&format!(
            "typedef class model; typedef class other; {model}\n\
             class C; extern function void f(model m); endclass\n\
             function void C::f(other m); endfunction"
        )),
        "Type of argument 'm' for extern method 'C::f' does not match",
    );
    rejected(
        &child(
            "class C; class I; endclass endclass\n\
             function int C::J::f(); return 1; endfunction",
        ),
        "Class 'C::J' does not declare a prototype for out-of-block method 'f'",
    );
    rejected(
        &child(
            "typedef int T; class C; extern function T f(); endclass\n\
             function bit C::f(); return 1; endfunction",
        ),
        "Return type of extern method 'C::f' does not match",
    );
    rejected(
        &child(
            "class C; class I; extern task t(); endclass endclass\n\
             task C::I::t(int x); endtask",
        ),
        "'C::I::t' declares argument 'x' not in its prototype",
    );
    rejected(
        &child(
            "class C; extern function int f(); endclass\n\
             function int C::f(); return 1; endfunction\n\
             function int C::f(); return 2; endfunction",
        ),
        "would re-define a method that already has a body",
    );
    rejected(
        &child("class C; endclass function int C::f(); return 1; endfunction"),
        "does not declare a prototype for out-of-block method 'f'",
    );
}

/// Several tops: each keeps its own class, and the bare name has its bodies.
#[test]
fn several_tops() {
    let top = |name: &str| {
        format!(
            "module {name}; class C_{name}; extern function int f(); endclass\n\
             function int C_{name}::f(); return 1; endfunction endmodule\n"
        )
    };
    let elab = xezim_core::parse_and_elaborate_multi(
        &[top("t1") + &top("t2")],
        None,
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1;
    for class in ["t1.C_t1", "t2.C_t2", "C_t1", "C_t2"] {
        body(&elab, class, "f");
    }
}

/// §8.23: classes that nest a class of one name, in bodies written outside
/// and inside the enclosing class.
#[test]
fn nested_classes_of_one_name() {
    let elab = elaborate(
        "module child;\n\
           class A; class node; extern function int f(); endclass endclass\n\
           class B; class node; extern function int f(); endclass\n\
             function int B::node::f(); return 2; endfunction\n\
           endclass\n\
           function int A::node::f(); return 1; endfunction\n\
         endmodule\n\
         module top; child a(); child b(); endmodule",
    );
    for inst in ["a", "b"] {
        // A nested class whose name another class also nests carries both.
        for class in ["A::A::node", "B::B::node"] {
            body(&elab, &format!("{inst}.{class}"), "f");
        }
    }
}

/// §8.13: `D::key_t` is the type `D` inherits, also when another class
/// declares a `key_t`.
#[test]
fn inherited_return_types() {
    let items = "class B; typedef int key_t; endclass class E; typedef byte key_t; endclass\n\
                 class D extends B; extern function key_t f(); endclass\n\
                 function D::key_t D::f(); return 1; endfunction";
    let elab = elaborate(&format!("module top; {items} endmodule"));
    body(&elab, "D", "f");
    let elab = elaborate(&format!(
        "module child; {items} endmodule module top; child a(); child b(); endmodule"
    ));
    for class in ["a.D", "b.D"] {
        body(&elab, class, "f");
    }
}

/// §8.24: a return type named through a nested class whose name another class
/// also nests, and one inherited from a base that takes arguments (§8.25).
#[test]
fn return_types_named_through_their_class() {
    let elab = elaborate(
        "module child;\n\
           class A; class node; int x; endclass endclass\n\
           class B;\n\
             class node; typedef int key_t; extern function key_t f(); endclass\n\
           endclass\n\
           function B::node::key_t B::node::f(); return 5; endfunction\n\
           class G #(type T = int); typedef T arg_t; endclass\n\
           class E; typedef bit arg_t; endclass\n\
           class D extends G #(byte); extern function arg_t g(); endclass\n\
           function D::arg_t D::g(); return 1; endfunction\n\
         endmodule\n\
         module top; child a(); child b(); endmodule",
    );
    for inst in ["a", "b"] {
        body(&elab, &format!("{inst}.B::B::node"), "f");
        body(&elab, &format!("{inst}.D"), "g");
    }
}

/// §8.24, §23.9: the scope of a return type is the class it names, not one of
/// the same name elsewhere, and a class's type parameter comes before a
/// package's type.
#[test]
fn return_types_of_same_named_scopes() {
    let elab = elaborate(
        "package pkg; class C; typedef int key_t; endclass endpackage\n\
         module child;\n\
           class C; extern function int f(); endclass\n\
           function pkg::C::key_t C::f(); return 1; endfunction\n\
         endmodule\n\
         module top; child a(); child b(); endmodule",
    );
    for class in ["a.C", "b.C"] {
        body(&elab, class, "f");
    }
    let elab = elaborate(
        "package p; typedef byte T; endpackage\n\
         package q; typedef int T;\n\
           class C #(type T = int); extern function T f(); endclass\n\
           function C::T C::f(); return 1; endfunction\n\
         endpackage\n\
         module child; q::C #(byte) c; endmodule\n\
         module top; child a(); endmodule",
    );
    body(&elab, "C", "f");
}

/// §8.15, §18.6.2: `super.m` stays a member of `super` in an instance's copy.
/// Folded into one path, a hook no base declares was called through `this`,
/// without end.
#[test]
fn super_calls_stay_on_super() {
    let elab = elaborate(
        "module child;\n\
           class B; endclass\n\
           class D extends B;\n\
             extern function void pre_randomize();\n\
             function void post_randomize(); super.post_randomize(); endfunction\n\
           endclass\n\
           function void D::pre_randomize(); super.pre_randomize(); endfunction\n\
         endmodule\n\
         module top; child a(); child b(); endmodule",
    );
    for class in ["a.D", "b.D"] {
        for method in ["pre_randomize", "post_randomize"] {
            let body = body(&elab, class, method);
            assert!(body.contains("MemberAccess"), "{class}::{method}: {body}");
        }
    }
}

/// §8.24, §26.3: an interface instance imports the package class, including
/// its out-of-block bodies, under both the bare and qualified names.
#[test]
fn interface_import_keeps_package_method() {
    let design = |item: &str, definition: &str| {
        format!(
            "package p; class C; extern function void f(); endclass\n\
               {definition}\n\
             endpackage\n\
             interface i; import p::{item}; C c;\n\
               initial begin c = new; c.f(); end\n\
             endinterface\n\
             module top; i u(); endmodule"
        )
    };
    let definition = r#"function void C::f(); $display("called"); endfunction"#;
    for item in ["C", "*"] {
        let elab = elaborate(&design(item, definition));
        for name in ["C", "p::C"] {
            assert!(body(&elab, name, "f").contains("called"), "{name}::f");
        }
    }
    rejected(&design("C", ""), "C::f' has no out-of-block definition");
}
