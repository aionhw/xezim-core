//! A function declared to return an unconstrained array (§4.2.1) whose
//! formals are all constrained is lowered as a packed copy when every
//! `return` yields one static shape (`return x(3 downto 0)` of an
//! `unsigned(6 downto 0)` formal). Its result is then a packed vector, so
//! `numeric_std."="` on it takes the packed wrapper instead of the IEEE
//! body on a struct of dynamic arrays.

use xezim_core::vhdl;

fn lowered(src: &str) -> String {
    vhdl::lower_design(&[("work", "t.vhd", src.as_bytes())])
        .unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

const SRC: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity t is end;
architecture a of t is
  function lo(x : unsigned(6 downto 0)) return unsigned is
  begin
    return x(3 downto 0);
  end function;
  function two(x : unsigned(6 downto 0); w : boolean) return unsigned is
  begin
    if w then return x; end if;
    return x(3 downto 0);
  end function;
  signal u : unsigned(6 downto 0);
  signal w : boolean;
  signal hit, hit2 : boolean;
begin
  hit <= lo(u) = 4;
  hit2 <= two(u, w) = 4;
end architecture;
"#;

/// The line of `sv` that contains `needle`.
fn line_with<'a>(sv: &'a str, needle: &str) -> &'a str {
    sv.lines()
        .find(|l| l.contains(needle))
        .unwrap_or_else(|| panic!("no line with {needle:?} in:\n{sv}"))
}

#[test]
fn one_static_return_shape_gives_a_packed_result() {
    let sv = lowered(SRC);
    let decl = line_with(&sv, "_lo_s");
    assert!(
        decl.contains("function automatic bit [15:0] vh_f"),
        "the copy of lo does not return four packed elements: {decl}"
    );
    let name = decl
        .split_whitespace()
        .find(|w| w.starts_with("vh_f") && w.contains("_lo_s"))
        .and_then(|w| w.split('(').next())
        .expect("copy name");
    let call = line_with(&sv, &format!("{name}(vh_s"));
    assert!(
        call.contains("vh_in_s"),
        "= on lo's result does not take the packed wrapper: {call}"
    );
    assert!(
        !sv.lines()
            .any(|l| l.contains("function automatic vh_a_u8 vh_f") && l.contains("_lo(")),
        "lo is still lowered with a struct-of-dynamic-arrays result"
    );
}

#[test]
fn two_return_shapes_keep_the_unconstrained_result() {
    let sv = lowered(SRC);
    assert!(
        !sv.contains("_two_s"),
        "two, whose returns differ in shape, was specialised"
    );
    let decl = line_with(&sv, "_two(");
    assert!(
        decl.contains("function automatic vh_a_u8 vh_f"),
        "two's result is no longer a struct of dynamic arrays: {decl}"
    );
}

#[test]
fn equal_length_slices_with_different_bounds_keep_their_range() {
    let src = SRC.replace(
        "if w then return x; end if;",
        "if w then return x(6 downto 3); end if;",
    );
    assert!(!lowered(&src).contains("_two_s"));
}
