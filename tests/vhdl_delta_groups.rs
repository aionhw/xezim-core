//! IEEE 1076-2008 §14.7.5.3. A sparse chain must not scan every
//! assignment, but timed drivers must still be tested on every update.
use xezim_core::vhdl;

fn lower(src: &str) -> String {
    vhdl::lower_design(&[("work", "groups.vhd", src.as_bytes())])
        .unwrap_or_else(|errors| panic!("{}", errors.join("\n")))
}

#[test]
fn sparse_chain_gates_updates_and_resumptions() {
    let mut declarations = String::new();
    let mut assignments = String::new();
    for n in 1..=64 {
        declarations.push_str(&format!("signal x{n}: bit;\n"));
        assignments.push_str(&format!("x{n} <= not x{};\n", n - 1));
    }
    let sv = lower(&format!(
        "entity t is end; architecture a of t is signal x0: bit;
        {declarations} begin x0 <= '1' after 1 ns; {assignments} end;"
    ));
    // Clear old flags, apply transactions and update signals and resume listeners.
    assert!(sv.matches("if (vh_live0) begin").count() >= 3);
    assert!(sv.contains("vh_live0 = vh_dirty0; vh_dirty0 = 0;"));
    assert!(sv.contains("vh_qn0_0 > 0"));
    assert_eq!(sv.matches("vh_dirty0 = 1;").count(), 16);
}

#[test]
fn uncertain_integer_bounds_retain_overflow_checks() {
    let sv = lower(
        "entity t is end; architecture a of t is begin
         process variable x : integer; begin
           for i in 0 to 31 loop x := 256 + i * 4; end loop;
           for i in 0 to 31 loop x := 2147483640 + i; end loop;
           wait;
         end process; end;",
    );
    let body = sv.split("function automatic longint vh_ovf").last().unwrap();
    assert!(!body.lines().any(|l| l.contains("vh_ovf(") && l.contains("sd256")));
    assert!(body.lines().any(|l| l.contains("vh_ovf(") && l.contains("sd2147483640")));
}

/// IEEE 1076-2008 §14.7.5.3. Each element still has its own event test
/// within the whole-vector guard. A timed driver cannot use a dirty flag.
#[test]
fn element_listeners_and_pending_slots_skip_idle_groups() {
    let sv = lower(
        "entity t is end; architecture a of t is
           signal src : bit_vector(0 to 33);
           signal q : bit_vector(0 to 34);
         begin
           lanes : for i in 0 to 33 generate
             process(src(i)) begin q(i) <= src(i); end process;
           end generate;
           q(34) <= '1' after 3 ns;
         end;",
    );
    assert!(sv.contains("if (vh_s0_ev) begin"));
    assert!(sv.contains("vh_s0_ev && !"));
    assert!(sv.contains("if (vh_live0) begin"));
    assert!(sv.contains("vh_dirty2 = 1;"));
    assert!(sv.contains("vh_sqn1_34_"));
}
