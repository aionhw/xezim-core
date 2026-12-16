//! §9.2.2.2, §9.3.2: a delayed NBA does not suspend always_comb, and a fork
//! may refer to its own locally declared variables even when a formal shares the name.

fn elaborate(source: &str) -> Result<(), String> {
    xezim_core::parse_and_elaborate_multi(
        &[source.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .map(|_| ())
}

#[test]
fn delayed_nba_in_comb_does_not_suspend_the_process() {
    elaborate("module top(input logic a, output logic y); always_comb y <= #2 a; endmodule")
        .expect("delayed nonblocking assignment");
}

#[test]
fn a_fork_local_hides_the_formal() {
    elaborate(
        "class worker; task run(ref int value);
            fork begin int value; value = 5; end join_none
            wait fork;
         endtask endclass
         module top; worker w = new; int value; initial w.run(value); endmodule",
    )
    .expect("fork-local variable");
}

#[test]
fn a_fork_cannot_write_through_a_ref_formal() {
    let error = elaborate(
        "class worker; task run(ref int value);
            fork begin value = 5; end join_none
            wait fork;
         endtask endclass
         module top; worker w = new; int value; initial w.run(value); endmodule",
    )
    .expect_err("detached child accesses the formal");
    assert!(error.contains("ref formal 'value'"), "{error}");
}
