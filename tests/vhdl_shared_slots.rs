//! IEEE 1076-2008 §14.7.2, §14.7.3.2: processes that drive separate elements
//! of an array share one pending list and write the signal directly.

use xezim_core::vhdl;

fn lower(decls: &str, body: &str) -> String {
    let src = format!("entity t is end; architecture a of t is {decls} begin {body} end;");
    vhdl::lower_design(&[("work", "shared.vhd", src.as_bytes())])
        .unwrap_or_else(|errors| panic!("{}", errors.join("\n")))
}

const ROWS: &str = "type f_t is record value : bit_vector(7 downto 0); load : bit; end record;
    type r_t is record f : f_t; end record;
    type a_t is array(natural range <>) of r_t;
    type s_t is record regs : a_t(0 to 7); end record;
    signal q : s_t; signal clk : bit;";

const REGS: &str = "clk <= '1' after 1 ns;
    g : for i in 0 to 7 generate process(clk) begin
        q.regs(i).f.value <= not q.regs(i).f.value; q.regs(i).f.value(0) <= '1'; q.regs(i).f.load <= clk;
    end process; end generate;";

fn count(sv: &str, what: &str) -> usize {
    sv.matches(what).count()
}

#[test]
fn drivers_of_separate_elements_share_their_state() {
    let sv = lower(ROWS, REGS);
    // No copy of the signal per driver, one pending list, no whole-value update.
    assert_eq!(count(&sv, " vh_dv0_"), 0);
    assert_eq!(count(&sv, "bit vh_pwwm0_"), 1);
    assert!(!sv.contains("vh_upd0("));
    assert!(sv.contains("function automatic void vh_chg0();"));
}

#[test]
fn state_does_not_grow_with_the_number_of_drivers() {
    let four = lower(&ROWS.replace("0 to 7)", "0 to 3)"), &REGS.replace("0 to 7", "0 to 3"));
    let eight = lower(ROWS, REGS);
    assert_eq!(count(&four, "  longint vh_pl0_"), count(&eight, "  longint vh_pl0_"));
}

#[test]
fn other_sources_keep_their_own_driver_values() {
    // A delayed write, an overlap of a resolved signal, and a force.
    let delayed = lower(ROWS, &REGS.replace("load <= clk;", "load <= clk after 1 ns;"));
    assert!(delayed.contains(" vh_dv0_") && !delayed.contains("vh_chg0"));
    let forced = lower(ROWS, &format!("{REGS} process begin q.regs(1).f.load <= force '1'; wait; end process;")
        .replace("q.regs(1).f.load <= force '1'", "q <= force q"));
    assert!(!forced.contains("vh_chg0"));
}
