//! Predefined operators take part in overload resolution only where they
//! are visible (IEEE 1076-2008 §12.3, §12.4, §12.5). Each type declaration
//! implicitly declares them (§5.3), so an array type of a package that
//! only another design unit uses adds no candidate.

use xezim_core::vhdl;

/// `words` has STD_ULOGIC_VECTOR elements, so where its `&` is visible the
/// concatenation of two vectors can also be a WORDS of two elements.
const WORDS: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
package other is
  constant k : natural := 3;
  type words is array (natural range <>) of std_ulogic_vector(3 downto 0);
  type text4 is array (natural range <>) of character;
end package;
"#;

/// Analyse an architecture `a` of `dut` with the given use clause,
/// declarations and statements. The top level uses all of package `other`.
fn check(uses: &str, decls: &str, stmts: &str) -> String {
    let dut = format!(
        "library ieee;\nuse ieee.std_logic_1164.all;\nuse ieee.numeric_std.all;\n{uses}\n\
         entity dut is end entity;\narchitecture a of dut is\n\
         signal v : std_ulogic_vector(7 downto 0) := x\"A5\";\nsignal n : natural;\n\
         {decls}\nbegin\n{stmts}\nend architecture;\n"
    );
    let top = "library ieee;\nuse ieee.std_logic_1164.all;\nuse work.other.all;\n\
               entity top is end entity;\narchitecture a of top is\n\
               signal w : words(0 to 1);\nbegin\nu : entity work.dut;\nend architecture;\n";
    vhdl::check_design(&[
        ("work", "other.vhd", WORDS.as_bytes()),
        ("work", "dut.vhd", dut.as_bytes()),
        ("work", "top.vhd", top.as_bytes()),
    ])
    .join("\n")
}

/// The operand of a type conversion has no type from its context (§9.3.6).
const CONVERSION: &str = "n <= to_integer(unsigned(v(7 downto 6) & v(1 downto 0)));";

/// The type of a case expression does not come from its context (§10.9).
const CASE: &str = "process (v) begin case v(1 downto 0) & \"00\" is\n\
                    when \"0100\" => n <= 1; when others => n <= 0; end case; end process;";

#[test]
fn operator_of_an_unused_package_is_no_candidate() {
    let literal =
        "n <= to_integer(unsigned(\"0\" & v(1 downto 1)) + unsigned(\"0\" & v(2 downto 2)));";
    // STRING, not TEXT4, whose elements are CHARACTERs too.
    let string = "process variable c : character := 'q'; begin\n\
                  assert \"ab\" & c = \"abq\"; wait; end process;";
    for s in [CONVERSION, CASE, literal, string] {
        assert_eq!(check("", "", s), "", "{s}");
    }
}

#[test]
fn use_clauses_make_the_operator_visible() {
    for uses in [
        "use work.other.all;",
        "use work.other.words;",
        "use work.other.\"&\";",
    ] {
        let e = check(uses, "", CASE);
        assert!(e.contains("ambiguous call of \"&\""), "{uses}\n{e}");
    }
    // Another declaration of the package, or the package's name.
    for uses in ["use work.other.k;", "use work.other;"] {
        for s in [CONVERSION, CASE] {
            assert_eq!(check(uses, "", s), "", "{uses} {s}");
        }
    }
}

/// A selected name reaches the type, not its operators.
#[test]
fn type_by_selected_name_brings_no_operator() {
    let decl = "signal w : work.other.words(0 to 1);";
    assert_eq!(check("", decl, CONVERSION), "");
}

/// An alias of a type also declares aliases of its operations (§6.6).
#[test]
fn type_alias_declares_the_operator() {
    let e = check("", "alias w is work.other.words;", CASE);
    assert!(e.contains("ambiguous call of \"&\""), "{e}");
}

#[test]
fn enclosing_regions_and_not_siblings() {
    let ty = "type mine is array (0 to 1) of std_ulogic_vector(1 downto 0);";
    let e = check("", ty, CASE);
    assert!(e.contains("ambiguous call of \"&\""), "{e}");
    let sibling = format!("b : block {ty} begin end block;\nc : block begin {CASE} end block;");
    assert_eq!(check("", "", &sibling), "");
}

/// The body of a generic protected type (VHDL-2019 §5.6.4), analysed for
/// an instance, sees the operators of its package body's types.
#[test]
fn generic_protected_body_sees_operators_of_its_package_body() {
    let src = "package p is\n\
               type nib is ('0', '1', 'x');\n\
               type pt is protected\ngeneric (n : natural);\n\
               impure function get(a, b : nib) return natural;\nend protected;\n\
               type p3 is new pt generic map (n => 3);\nend package;\n\
               package body p is\n\
               type nibs is array (natural range <>) of nib;\n\
               type pt is protected body\n\
               impure function get(a, b : nib) return natural is\nbegin\n\
               case a & b is when \"01\" => return n; when others => return 0; end case;\n\
               end function;\nend protected body;\nend package body;\n\
               use work.p.all;\nentity e is end entity;\narchitecture a of e is\n\
               shared variable v : p3;\nbegin\nend architecture;\n";
    let e = vhdl::check_design_std(&[("work", "t.vhd", src.as_bytes())], vhdl::VhdlStd::V2019);
    assert_eq!(e.join("\n"), "");
}
