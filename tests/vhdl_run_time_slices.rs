//! §8.5: a slice of a packed vector whose length is only known at run time
//! (`x(i*8 + 7 downto i)`) becomes a dynamic array of its own elements. It
//! used to unpack every element of the vector first, however short the
//! slice was.

use xezim_core::vhdl;

fn lowered(decls: &str, body: &str) -> String {
    let src = format!(
        r#"
library ieee;
use ieee.std_logic_1164.all;
entity t is end;
architecture a of t is
  signal clk : std_logic := '0';
  signal d : std_logic_vector(1023 downto 0) := (others => '0');
  signal up : std_logic_vector(5 to 260) := (others => '0');
  signal lo, hi : integer := 7;
  signal n : integer := 0;
  {decls}
begin
  process (clk)
  begin
    if rising_edge(clk) then
      {body}
    end if;
  end process;
end architecture;
"#
    );
    vhdl::lower_design(&[("work", "t.vhd", src.as_bytes())])
        .unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

const ONES: &str = "function ones(x : std_logic_vector) return integer is
    variable k : integer := 0;
  begin
    for i in x'range loop
      if x(i) = '1' then k := k + 1; end if;
    end loop;
    return k;
  end function;";

#[test]
fn only_the_elements_of_the_slice_leave_the_vector() {
    for (body, helper) in [
        ("n <= ones(d(hi downto lo));", "vh_a_u8_spk4_1024("),
        ("n <= ones(up(lo to hi));", "vh_a_u8_spk4_256("),
    ] {
        let sv = lowered(ONES, body);
        assert!(sv.contains(helper), "`{body}` does not call `{helper}`:\n{sv}");
        for whole in ["vh_a_u8_pk4_1024(", "vh_a_u8_pk4_256("] {
            assert!(!sv.contains(whole), "`{body}` unpacks the whole vector (`{whole}`)");
        }
    }
}

/// Both ends and the direction of the slice are checked before it is read.
#[test]
fn the_slice_is_still_checked() {
    let sv = lowered(ONES, "n <= ones(d(hi downto lo));");
    let at = sv.find(" vh_a_u8_spk4_1024(").expect("the helper");
    let end = at + sv[at..].find("endfunction").expect("its end");
    let f = &sv[at..end];
    let checks = f.find("slice direction mismatch").zip(f.find("vh_ixs(left, right"));
    let read = f.find("vh_v[").expect("the read");
    assert!(checks.is_some_and(|(a, b)| a < read && b < read), "{f}");
}
