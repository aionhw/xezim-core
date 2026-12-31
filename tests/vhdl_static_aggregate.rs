//! Static evaluation of an array aggregate with positional elements and an
//! `others` choice (§9.3.3.3): the positional elements keep their place.

use xezim_core::vhdl;

fn lowered(table: &str) -> String {
    let src = format!(
        r#"
entity leaf is generic (n : integer := 0); end;
architecture a of leaf is
begin
  process begin report "n is " & integer'image(n); wait; end process;
end;
entity t is end;
architecture a of t is
  {table}
  constant c : integer := tab(3);
begin
  u : entity work.leaf generic map (c);
end;
"#
    );
    vhdl::lower_design(&[("work", "t.vhd", src.as_bytes())])
        .unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

/// The value `c` is folded to.
fn folded(table: &str) -> String {
    let sv = lowered(table);
    sv.lines()
        .find(|l| l.contains("localparam") && l.contains("_c = "))
        .and_then(|l| l.split(" = ").nth(1))
        .unwrap_or_else(|| panic!("c is not folded:\n{sv}"))
        .to_string()
}

#[test]
fn positional_elements_before_others_keep_their_values() {
    let types = "type arr is array (integer range <>) of integer;";
    for (tab, value) in [
        ("arr(0 to 9) := (0, 1, 2, 33, others => 11)", "64'sd33;"),
        ("arr(0 to 9) := (0, 1, others => 11)", "64'sd11;"),
        ("arr(9 downto 0) := (0, 1, 2, 3, 4, 5, 66, others => 11)", "64'sd66;"),
    ] {
        assert_eq!(folded(&format!("{types} constant tab : {tab};")), value, "{tab}");
    }
}
