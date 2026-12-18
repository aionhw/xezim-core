//! IEEE 1800-2017 §8.27, §6.18: a class name is a type identifier that must
//! be declared before it is used. A class used as a property type, base
//! class or method type before its declaration needs a forward typedef
//! (`typedef class X;`). The strict pass accepted the use, and the
//! elaborator then bound the later declaration silently.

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

#[test]
fn class_used_before_its_declaration_is_rejected() {
    for (src, used, user) in [
        ("class Y; X x; endclass\nclass X; int i; endclass\n", "X", "Y"),
        ("class Y extends X; endclass\nclass X; endclass\n", "X", "Y"),
        ("class Y; function X get(); return null; endfunction endclass\nclass X; endclass\n", "X", "Y"),
        ("package p; class Y; X x; endclass class X; endclass endpackage\n", "X", "Y"),
        // The base class is known and does not declare the name.
        ("class B; typedef int T; endclass\nclass Y extends B; X x; T t; endclass\nclass X; endclass\n", "X", "Y"),
        // Before the local typedef that hides the class.
        ("class Y; function void f(); X x; endfunction function void g(); typedef int X; X v; endfunction endclass\nclass X; endclass\n", "X", "Y"),
    ] {
        let msgs = strict(src);
        let want = format!("class '{used}' is used in class '{user}' before it is declared");
        assert!(msgs.iter().any(|m| m.contains(&want)), "`{src}`: {msgs:?}");
    }
}

#[test]
fn forward_typedef_or_shadowing_name_is_accepted() {
    for src in [
        // A forward typedef declares the name first.
        "typedef class X;\nclass Y; X x; function X get(); return x; endfunction endclass\nclass X; Y y; endclass\n",
        // A type parameter of the same name shadows the later class.
        "class P #(type X = int); X v; endclass\nclass X; endclass\n",
        // Declared first.
        "class X; endclass\nclass Y extends X; X x; endclass\n",
        // A class typedef inside the class shadows it too.
        "class Y; typedef int X; X v; endclass\nclass X; endclass\n",
    ] {
        let msgs = strict(src);
        assert!(
            !msgs.iter().any(|m| m.contains("before it is declared")),
            "`{src}`: {msgs:?}"
        );
    }
}

/// §8.13, §8.23: a class inherits its base class's type names, and a name
/// found in the class or its bases hides one of the enclosing scope (§23.9),
/// whatever class of that name comes later.
#[test]
fn an_inherited_or_local_type_name_is_not_the_later_class() {
    for src in [
        // A typedef, a nested class and a type parameter of the base.
        "class B; typedef int C; class I; endclass endclass\nclass U extends B; C c; I i; endclass\nclass C; endclass\nclass I; endclass\n",
        "class B #(type C = int); endclass\nclass U extends B #(byte); C c; endclass\nclass C; endclass\n",
        "class B; localparam type C = int; endclass\nclass U extends B; C c; endclass\nclass C; endclass\n",
        // Two levels up, as a return type, a port and a local.
        "class A; typedef int C; endclass\nclass B extends A; endclass\nclass U extends B; function C f(C a); C l; return l; endfunction task t(C a); C l; endtask endclass\nclass C; endclass\n",
        // In a package.
        "package p; class B; typedef int C; endclass class U extends B; C c; endclass class C; endclass endpackage\n",
        // The base is not known here: an import, a typedef, a scoped name
        // or a type parameter may supply the name.
        "package q; class B; typedef int C; endclass endpackage\npackage p; import q::B; class U extends B; C c; endclass class C; endclass endpackage\n",
        "package q; class B; typedef int C; endclass endpackage\nclass U extends q::B; C c; endclass\nclass C; endclass\n",
        "class B #(type T = int); typedef T C; endclass\ntypedef B #(byte) bb;\nclass U extends bb; C c; endclass\nclass C; endclass\n",
        "class B; typedef int C; endclass\nclass U #(type T = B) extends T; C c; endclass\nclass C; endclass\n",
        // A method body's own typedef, and an import in the body.
        "class U; function void f(); typedef int C; C c; endfunction endclass\nclass C; endclass\n",
        "package q; typedef int C; endpackage\nclass U; function void f(); import q::C; C c; endfunction endclass\nclass C; endclass\n",
    ] {
        let msgs = strict(src);
        assert!(msgs.is_empty(), "`{src}`: {msgs:?}");
    }
}
