//! The operand of a type conversion has no type from its context (IEEE
//! 1076-2008 §9.3.6). Where it is ambiguous, xezim takes the only type that
//! is closely related to the target, which is more lenient than the
//! standard: other tools accept `unsigned("000" & v)` too.

use xezim_core::vhdl;

/// Analyse the statement `stmt`. `&` of two NIBBLEs is a vector, a WORDS or
/// a MORE of two elements; a PAIR is closely related to the last two.
fn check(uses: &str, stmt: &str) -> String {
    let src = format!(
        "library ieee;\nuse ieee.std_logic_1164.all;\n\
         package p is\n\
         subtype nibble is std_ulogic_vector(3 downto 0);\n\
         type words is array (natural range <>) of nibble;\n\
         type more is array (integer range <>) of nibble;\n\
         type pair is array (0 to 1) of nibble;\nend package;\n\
         library ieee;\nuse ieee.std_logic_1164.all;\nuse ieee.numeric_std.all;\n{uses}\n\
         entity e is end entity;\narchitecture a of e is\n\
         signal v : std_ulogic_vector(3 downto 0);\nsignal n : integer;\n\
         signal u : unsigned(7 downto 0);\nsignal t : work.p.pair;\nbegin\n\
         {stmt}\nend architecture;\n"
    );
    vhdl::check_design(&[("work", "t.vhd", src.as_bytes())]).join("\n")
}

const AMBIGUOUS: &str = "ambiguous call of \"&\"";

#[test]
fn only_closely_related_type_is_taken() {
    for stmt in [
        "u <= unsigned(\"0000\" & v);",
        "u <= unsigned(v & v) + 1;",
        "n <= to_integer(unsigned((v & v)));",
    ] {
        assert_eq!(check("use work.p.all;", stmt), "", "{stmt}");
    }
    // Here it is the array of vectors.
    assert_eq!(check("use work.p.words;", "t <= work.p.pair(v & v);"), "");
}

#[test]
fn several_closely_related_types_are_ambiguous() {
    let e = check("use work.p.all;", "t <= pair(v & v);");
    assert!(e.contains(AMBIGUOUS), "{e}");
}

#[test]
fn no_closely_related_type_is_ambiguous() {
    let e = check("use work.p.all;", "n <= integer(v & v);");
    assert!(e.contains(AMBIGUOUS), "{e}");
}

/// Only for a type conversion.
#[test]
fn other_operands_without_context_stay_ambiguous() {
    let case = "process (v) begin case v & v is when others => null; end case; end process;";
    let e = check("use work.p.all;", case);
    assert!(e.contains(AMBIGUOUS), "{e}");
}
