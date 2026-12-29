//! §8.13, §8.25, §18.3: a class may extend a type parameter or a typedef name.
//! Its constraints may read members of that base, which are not known when the
//! class is declared.

fn elaborate(decls: &str) -> Result<(), String> {
    let source = format!(
        "package p; class base; rand bit r_w; endclass {decls} endpackage\n\
         module top; import p::*; endmodule"
    );
    xezim_core::parse_and_elaborate_multi(&[source], Some("top"), &[], &[], &[]).map(|_| ())
}

#[test]
fn a_constraint_reads_members_of_a_base_that_is_not_resolved_yet() {
    for decls in [
        "class e #(type T) extends T; constraint c {r_w == 1;} endclass",
        "class e #(type T = base) extends T; constraint c {r_w == 1;} endclass",
        "class m #(type T) extends T; endclass \
         class e #(type T) extends m #(T); constraint c {r_w == 1;} endclass",
        "class m #(type T) extends T; endclass \
         class e extends m #(base); constraint c {r_w == 1;} endclass",
        "typedef base bt; class e extends bt; constraint c {r_w == 1;} endclass",
        // The type parameter hides the class of the same name.
        "class T; endclass class e #(type T) extends T; constraint c {r_w == 1;} endclass",
    ] {
        if let Err(err) = elaborate(decls) {
            panic!("{decls}: {err}");
        }
    }
}

#[test]
fn a_name_no_known_base_declares_is_still_undeclared() {
    for decls in [
        "class e extends base; constraint c {nope == 1;} endclass",
        "class e #(type T) extends base; constraint c {nope == 1;} endclass",
    ] {
        let err = elaborate(decls).expect_err("accepted an undeclared name");
        assert!(err.contains("Undeclared identifier 'nope'"), "{err}");
    }
}
