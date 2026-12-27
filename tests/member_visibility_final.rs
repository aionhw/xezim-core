//! IEEE 1800-2017 §8.18: a `local` class member is visible only inside its
//! class, and a `protected` one only inside the class and its subclasses.
//! §8.19: a `const` property is not assigned outside its class. A `final`
//! block (§9.2.3) is outside every class too, but the visibility pass did not
//! look at it.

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

const BASE: &str = "class base; int pub; local int i; protected int p; const int k = 10;\n\
     function int get(); return i; endfunction endclass\n";

fn rejected(design: &str, want: &str) {
    match elaborate(&format!("{BASE}{design}")) {
        Err(e) => assert!(e.contains(want), "expected `{want}`, got: {e}"),
        Ok(_) => panic!("must be rejected (`{want}`):\n{design}"),
    }
}

#[test]
fn a_final_block_cannot_name_hidden_members() {
    let module = |stmt: &str| format!("module top; base b = new(); final {stmt} endmodule\n");
    rejected(&module("$display(b.i);"), "Illegal access to local member 'i'");
    rejected(&module("$display(b.p);"), "Illegal access to protected member 'p'");
    rejected(&module("b.k = 55;"), "Cannot assign to const property 'base::k'");
    // A final block of a program, and of an instantiated module.
    rejected(
        "program top; base b; initial b = new(); final begin b.i = 1; end endprogram\n",
        "Illegal access to local member 'i'",
    );
    rejected(
        "module sub; base b = new(); final $display(b.i); endmodule\nmodule top; sub s(); endmodule\n",
        "Illegal access to local member 'i'",
    );
}

#[test]
fn public_members_are_visible_in_a_final_block() {
    elaborate(&format!(
        "{BASE}program top; base b; initial begin b = new(); b.pub = 1; end\n\
         final $display(b.pub, b.get(), b.k); endprogram\n"
    ))
    .expect("public members and methods are visible");
}

#[test]
fn package_indexed_writes_use_lexical_storage() {
    let design = |prefix: &str, declaration: &str, local: &str| {
        format!(
            r#"
        {prefix}
        package p;
          {declaration}
          class consumer;
            function void init();
              {local}
              for (int i=0; i<2; ++i) inbox[i][0] = new(0);
            endfunction
          endclass
        endpackage
        module top; initial begin p::consumer c = new; c.init(); end endmodule
    "#
        )
    };
    let storage = "mailbox #(int) inbox[2][3];";
    let other = format!("package other; {storage} endpackage");
    for prefix in ["", "module unrelated; int inbox; endmodule", &other] {
        let result = elaborate(&design(prefix, "", ""));
        assert!(
            result
                .err()
                .is_some_and(|e| e.contains("Undeclared identifier 'inbox'")),
            "{prefix}"
        );
    }
    for (declaration, local) in [
        (storage, ""),
        ("import other::inbox;", ""),
        ("import other::*;", ""),
        ("", storage),
        ("", "import other::*;"),
    ] {
        elaborate(&design(&other, declaration, local))
            .unwrap_or_else(|e| panic!("{declaration} {local} {e}"));
    }
    elaborate(&design("", "", "").replace(
        "class consumer;",
        &format!("class parent; {storage} endclass class consumer extends parent;"),
    ))
    .unwrap();
}
