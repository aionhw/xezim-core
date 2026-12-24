//! §24.3: the initial blocks of a program nested in a module take the same
//! checks as the module's own, although they run in the reactive region.

fn elaborate(program: &str) -> Result<xezim_core::ElaboratedModule, String> {
    let source = format!(
        "class c; local int hidden; endclass
         virtual class v; endclass
         module top; localparam K = 3; int x; c o; always_comb x = K; v a;
         program p; {program} endprogram endmodule"
    );
    xezim_core::parse_and_elaborate_multi(&[source], Some("top"), &[], &["t.sv".into()], &[])
        .map(|r| r.1)
}

#[test]
fn illegal_statements_of_a_nested_program_are_reported() {
    for (what, program) in [
        ("undeclared name", "initial $display(undeclared);"),
        ("write to a constant", "initial K = 4;"),
        ("second writer of an always_comb variable", "initial x = 4;"),
        ("local class member", "initial o.hidden = 1;"),
        ("abstract class object", "initial a = new;"),
    ] {
        assert!(elaborate(program).is_err(), "{what} is accepted");
    }
}

#[test]
fn legal_statements_of_a_nested_program_elaborate() {
    let m = elaborate("int y; initial begin : b int z; z = K; y = top.x + z; end").unwrap();
    assert_eq!(m.program_initial_blocks.len(), 1);
}
