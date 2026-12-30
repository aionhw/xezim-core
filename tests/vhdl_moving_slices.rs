//! §8.5: a slice whose bounds move together (`x(i*8 + 7 downto i*8)`) has a
//! constant length. Its value is packed and placed in one step; it used to
//! go through dynamic arrays, element by element, on every evaluation.

use xezim_core::vhdl;

fn lowered(body: &str) -> String {
    let src = format!(
        r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity t is end;
architecture a of t is
  signal clk : std_logic := '0';
  signal s : std_logic_vector(3 downto 0) := "0101";
  signal d, q : std_logic_vector(31 downto 0) := x"12345678";
  signal n : integer := 7;
begin
  process (clk)
    variable v : std_logic_vector(31 downto 0) := (others => '0');
    variable u : unsigned(7 downto 0);
    variable w : integer := 0;
  begin
    if rising_edge(clk) then
      for i in s'range loop
        {body}
      end loop;
      q <= v;
    end if;
  end process;
end architecture;
"#
    );
    vhdl::lower_design(&[("work", "t.vhd", src.as_bytes())])
        .unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

/// The lowered process, from its first loop.
fn process(sv: &str) -> &str {
    let at = sv.find("function automatic void vh_run").expect("a process function");
    let end = sv[at..].find("endfunction").expect("its end");
    &sv[at..at + end]
}

fn assert_packed(body: &str) {
    let sv = lowered(body);
    let p = process(&sv);
    for bad in ["vh_a_u8", "new[", "[]", "vh_len("] {
        assert!(!p.contains(bad), "`{body}` uses a dynamic array (`{bad}`):\n{p}");
    }
    assert!(p.contains("vh_ixs("), "`{body}` does not check both ends of the slice:\n{p}");
}

#[test]
fn a_slice_of_constant_length_is_packed() {
    for body in [
        "q(i*8 + 7 downto i*8) <= (others => s(i));",
        "q(i*8 + 7 downto i*8) <= d(i*8 + 7 downto i*8);",
        "q(8*(i + 1) - 1 downto 8*i) <= x\"5a\";",
        "v(i*8 + 7 downto i*8) := (others => s(i));",
        "v(i*8 + 7 downto i*8) := d(31 - i*8 downto 24 - i*8);",
        "u := unsigned(d(i*8 + 7 downto i*8)); v(7 downto 0) := std_logic_vector(u);",
        "w := i*8; v(w + 7 downto w) := d(w + 7 downto w);",
    ] {
        assert_packed(body);
    }
}

/// Bounds that may overflow (`n` has no known range, unlike a loop
/// parameter) keep their overflow checks, the offset is computed once for a
/// signal target.
#[test]
fn the_bounds_are_still_checked() {
    let sv = lowered("q(n*8 + 7 downto n*8) <= (others => s(i));");
    let p = process(&sv);
    assert!(p.contains("vh_ovf("), "{p}");
    assert_eq!(p.matches("vh_ixs(").count(), 1, "{p}");
}

/// Lengths that are not constant keep the run-time path.
#[test]
fn a_slice_of_varying_length_is_not_packed() {
    for body in [
        "v(i*8 + 7 downto i) := d(i*8 + 7 downto i);",
        "v(n + i downto i) := d(n + i downto i);",
        "v(i downto i + 1) := d(i downto i + 1);",
    ] {
        let sv = lowered(body);
        assert!(!process(&sv).contains("vh_ixs("), "`{body}`:\n{}", process(&sv));
    }
}
