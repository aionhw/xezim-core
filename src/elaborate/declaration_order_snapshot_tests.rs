//! IEEE 1800-2023 §23.11.1: declaration-order snapshots share storage while
//! procedural shadows and generated declarations retain lexical scope for
//! the let forward-reference check. References to later-declared module
//! data are not forward references: they bind to that declaration.

use super::*;

fn let_fwd(source: &str) -> Vec<String> {
    let parsed = crate::parse(source);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let crate::ast::Description::Module(module) = &parsed.source.descriptions[0] else {
        panic!("module expected");
    };
    check_let_forward_references(&Definition::Module(module), None, &[], false)
}

#[test]
fn sequential_procedural_snapshots_share_the_module_set() {
    let mut declared = DeclaredModuleNames::default();
    for i in 0..1024 {
        declared.insert(format!("module_{i}"));
    }
    let allocation = Rc::as_ptr(&declared.0);
    for _ in 0..128 {
        let frame = declared.clone();
        assert!(Rc::ptr_eq(&declared.0, &frame.0));
        assert!(frame.contains("module_1023"));
    }
    // After a procedural check returns, the next module declaration must
    // update the unique allocation rather than clone the large snapshot.
    declared.insert("later".into());
    assert_eq!(Rc::as_ptr(&declared.0), allocation);
}

#[test]
fn inserting_a_declaration_keeps_an_earlier_snapshot_unchanged() {
    let mut outer = DeclaredModuleNames::default();
    outer.insert("earlier".into());
    let mut generated = outer.clone();
    generated.insert("inside".into());
    assert!(!Rc::ptr_eq(&outer.0, &generated.0));
    assert!(generated.contains("earlier") && generated.contains("inside"));
    assert!(outer.contains("earlier") && !outer.contains("inside"));
    outer.insert("later".into());
    assert!(!generated.contains("later"));
}

#[test]
fn later_declared_module_data_is_not_a_forward_reference() {
    assert!(
        let_fwd(
            r#"
        module top;
          initial begin err_count = err_count + 1; end
          function automatic int f(); return later; endfunction
          int err_count;
          int later;
        endmodule
    "#
        )
        .is_empty()
    );
}

#[test]
fn function_formals_and_locals_shadow_a_later_let() {
    assert!(
        let_fwd(
            r#"
        module top;
          int earlier;
          function automatic int f(input int myl);
            int shadow;
            shadow = myl;
            return shadow + earlier;
          endfunction
          let myl = 1;
          int shadow;
        endmodule
    "#
        )
        .is_empty()
    );
}

#[test]
fn each_function_observes_its_declaration_order_snapshot() {
    assert_eq!(
        let_fwd(
            r#"
        module top;
          function automatic int before_decl(); return myl; endfunction
          let myl = 1;
          function automatic int after_decl(); return myl; endfunction
        endmodule
    "#
        ),
        ["myl"]
    );
    assert!(
        let_fwd(
            r#"
        module top;
          int earlier;
          function automatic int f(input bit enabled);
            return enabled && earlier;
          endfunction
        endmodule
    "#
        )
        .is_empty()
    );
}

#[test]
fn a_nested_block_shadow_does_not_escape_its_scope() {
    assert_eq!(
        let_fwd(
            r#"
        module top;
          function automatic int f();
            begin : inner
              int myl;
              myl = 1;
            end
            return myl;
          endfunction
          let myl = 1;
        endmodule
    "#
        ),
        ["myl"]
    );
}

#[test]
fn a_generated_declaration_does_not_leak_into_the_module_snapshot() {
    assert_eq!(
        let_fwd(
            r#"
        module top;
          int earlier;
          if (1) begin : generated
            int myl;
            initial myl = earlier;
          end
          initial myl = 1;
          let myl = 1;
        endmodule
    "#
        ),
        ["myl"]
    );
}
