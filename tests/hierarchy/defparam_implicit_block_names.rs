//! §27.6: an unnamed generate block has no name that can be used in a
//! hierarchical name, so a `defparam` headed with the implicit `genblk<n>`
//! name of one is an error — whether it is written at the scope that owns
//! the block or inside a sibling instance whose head resolves in an
//! ancestor. A block the source explicitly labels `genblk1` keeps the name
//! usable, and a `defparam` written inside an unnamed block still reaches
//! the block's own instances. A `defparam` into a program instance is
//! rejected outright (issue #635).

fn elaborate(sources: &[&str]) -> Result<xezim_core::ElaboratedModule, String> {
    let names: Vec<String> = (0..sources.len()).map(|i| format!("f{i}.sv")).collect();
    let sources: Vec<String> = sources.iter().map(|s| s.to_string()).collect();
    xezim_core::parse_and_elaborate_multi(&sources, Some("t"), &[], &names, &[]).map(|r| r.1)
}

const CHILD: &str = "module c #(parameter int A = 0) (output int y); assign y = A; endmodule\n";

fn param(m: &xezim_core::ElaboratedModule, key: &str) -> Option<i64> {
    m.parameters.get(key).and_then(|v| v.to_i64())
}

#[test]
fn defparam_headed_with_an_implicit_block_name() {
    // At the scope that owns the unnamed block.
    let t = "module t; int y; if (1) begin c u (y); end defparam genblk1.u.A = 9; endmodule\n";
    let e = elaborate(&[CHILD, t]).err().expect("must be rejected");
    assert!(e.contains("implicit name of an unnamed generate block"), "{e}");
    // Inside a sibling instance: the head resolves in the ancestor.
    let d = "module d; defparam genblk1.u.A = 9; endmodule\n";
    let t2 = "module t; int y; if (1) begin c u (y); end d s (); endmodule\n";
    let e = elaborate(&[CHILD, d, t2]).err().expect("must be rejected");
    assert!(e.contains("implicit name of an unnamed generate block"), "{e}");
}

#[test]
fn defparam_headed_with_an_explicit_genblk1_label() {
    let t = "module t; int y; if (1) begin : genblk1 c u (y); end \
             defparam genblk1.u.A = 9; endmodule\n";
    let m = elaborate(&[CHILD, t]).expect("must elaborate");
    assert_eq!(param(&m, "genblk1.u.A"), Some(9));
}

#[test]
fn defparam_inside_an_unnamed_block_reaches_its_instance() {
    let t = "module t; int y; if (1) begin c u (y); defparam u.A = 9; end endmodule\n";
    let m = elaborate(&[CHILD, t]).expect("must elaborate");
    assert_eq!(param(&m, "genblk1.u.A"), Some(9));
}

#[test]
fn defparam_in_a_sibling_instance_headed_with_the_parents_block_label() {
    let d = "module d; defparam g.u.A = 9; endmodule\n";
    let t = "module t; int y; if (1) begin : g c u (y); end d s (); endmodule\n";
    let m = elaborate(&[CHILD, d, t]).expect("must elaborate");
    assert_eq!(param(&m, "g.u.A"), Some(9));
}

#[test]
fn defparam_into_a_program_instance() {
    let pr = "program pr #(parameter int P = 1) (input int x); \
              initial $display(\"%0d\", P); endprogram\n";
    let t = "module t; int y; pr u (y); defparam u.P = 5; endmodule\n";
    let e = elaborate(&[pr, t]).err().expect("must be rejected");
    assert!(e.contains("parameter of a program instance"), "{e}");
}

/// §23.10.1, §7.2: a field of a structure parameter of the declaring module
/// is a constant of that module, not a hierarchical name.
#[test]
fn defparam_set_from_a_field_of_a_structure_parameter() {
    const CFG: &str = "typedef struct packed { int w; struct packed { int d; } n; } cfg_t;\n";
    let body = "c u (); c v (); defparam u.A = C.w + 1; defparam v.A = C.n.d; endmodule\n";
    let own = format!("module t; localparam cfg_t C = '{{w: 7, n: '{{d: 3}}}}; {body}");
    let m = elaborate(&[CFG, CHILD, &own]).expect("must elaborate");
    assert_eq!((param(&m, "u.A"), param(&m, "v.A")), (Some(8), Some(3)));
    let port = format!(
        "module m #(cfg_t C = '0) (); {body}\
         module t; m #(.C('{{w: 7, n: '{{d: 3}}}})) x (); endmodule\n"
    );
    let m = elaborate(&[CFG, CHILD, &port]).expect("must elaborate");
    assert_eq!((param(&m, "x.u.A"), param(&m, "x.v.A")), (Some(8), Some(3)));
    // A parameter of an instance is still named hierarchically.
    let hier = "module t; c u (); c v (); defparam u.A = v.A; endmodule\n";
    let e = elaborate(&[CHILD, hier]).err().expect("must be rejected");
    assert!(e.contains("a hierarchical name is not allowed"), "{e}");
}
