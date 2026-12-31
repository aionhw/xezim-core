//! Reading a bit or a slice of an array element, or of a function's result,
//! goes through a temporary. A condition's temporaries are assigned each
//! time just before it is tested, and only when it is reached: conditions of
//! `if`/`elsif` (IEEE 1076 §10.8) and `case` (§10.9), of `while` (§10.10)
//! and `wait until` (§10.2), the right operand of a short-circuit operator
//! (§9.2.2) and the message of an assertion (§10.3).

use xezim_core::vhdl;

/// The lowered process that runs `body`, without its indentation.
fn process(body: &str) -> String {
    let src = format!(
        r#"
library ieee;
use ieee.std_logic_1164.all;
entity t is end;
architecture a of t is
  type mem_t is array (0 to 3) of std_ulogic_vector(3 downto 0);
  signal m : mem_t;
begin
  process
    variable i : integer := 0;
  begin
    {body}
    wait;
  end process;
end;
"#
    );
    let sv = vhdl::lower_design(&[("work", "t.vhd", src.as_bytes())])
        .unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let from = sv.find("begin : vh_p").expect("the process");
    let lines: Vec<&str> = sv[from..].lines().map(str::trim).collect();
    let end = lines
        .iter()
        .position(|l| l.starts_with("always @(vh_tick)"))
        .unwrap_or(lines.len());
    lines[..end].join("\n")
}

/// `parts` occur in `text` in this order. `~` in a part stands for the name
/// of a temporary.
fn in_order(text: &str, parts: &[&str]) {
    let mut names = text.to_string();
    // vh_e12, vh_l3: numbered as the lowering reaches them.
    for p in ["vh_e", "vh_l"] {
        let mut out = String::new();
        let mut rest = names.as_str();
        while let Some(k) = rest.find(p) {
            let tail = &rest[k + p.len()..];
            let n = tail.bytes().take_while(u8::is_ascii_digit).count();
            out.push_str(&rest[..k]);
            out.push_str(if n > 0 { "~" } else { p });
            rest = &tail[n..];
        }
        out.push_str(rest);
        names = out;
    }
    let mut at = 0;
    for p in parts {
        match names[at..].find(p) {
            Some(k) => at += k + p.len(),
            None => panic!("no {p:?} after byte {at} of\n{names}"),
        }
    }
}

#[test]
fn if_reads_the_element_before_the_test() {
    let sv = process("if m(1)(3) = '1' then i := 1; end if;");
    in_order(
        &sv,
        &[
            "~ = ",
            ".d[1];\n",
            "if ((~[15:12] == 3)) begin",
            "vh_chk(64'sd1,",
        ],
    );
}

/// An `elsif` reads its element only once the conditions before it are false.
#[test]
fn elsif_reads_its_element_when_reached() {
    let sv = process(
        "if i > 3 then i := 1; elsif m(i)(3) = '1' then i := 2; elsif i = 0 then i := 3; else i := 4; end if;",
    );
    in_order(
        &sv,
        &[
            " > (64'sd3))) begin",
            "vh_chk(64'sd1,",
            "\nend else begin\n~ = ",
            "if ((~[15:12] == 3)) begin",
            "vh_chk(64'sd2,",
            "\nend else if (",
            "vh_chk(64'sd3,",
            "\nend else begin",
            "vh_chk(64'sd4,",
            "\nend\nend\n",
        ],
    );
}

#[test]
fn case_reads_the_element_before_the_choices() {
    let sv = process("case m(1)(3) is when '1' => i := 1; when others => i := 2; end case;");
    in_order(
        &sv,
        &[
            "~ = ",
            ".d[1];\n",
            "case (~[15:12]) inside",
            "vh_chk(64'sd1,",
        ],
    );
    let sv =
        process("case m(1)(3 downto 2) is when \"10\" => i := 1; when others => i := 2; end case;");
    in_order(
        &sv,
        &["~ = ", ".d[1];\n", "if ((", ") begin", "vh_chk(64'sd1,"],
    );
}

/// Every turn of the loop reads the element again.
#[test]
fn while_reads_the_element_each_turn() {
    let sv = process("while m(i)(0) = '0' loop i := i + 1; end loop;");
    in_order(
        &sv,
        &["forever begin\n~ = ", "if (!((~[3:0] == 2))) break;", " + "],
    );
}

#[test]
fn wait_until_reads_the_element_at_each_event() {
    let sv = process("wait until m(1)(0) = '1';");
    in_order(
        &sv,
        &[
            "wait (vh_go[",
            "if (vh_tmoh[",
            "]) break;\n~ = ",
            "if ((~[3:0] == 3)) break;",
        ],
    );
}

/// The left operand decides whether the right one's element is read.
#[test]
fn short_circuit_guards_the_right_element() {
    let sv = process("if i < 4 and m(i)(0) = '1' then i := 1; end if;");
    in_order(
        &sv,
        &[
            "~ = (",
            ") != 0;\nif (~) begin\n~ = ",
            "end\nif (((~) && ((~[3:0] == 3)))) begin",
        ],
    );
    let sv = process("if i > 3 or m(i)(0) = '1' then i := 1; end if;");
    in_order(
        &sv,
        &[
            "~ = (",
            ") != 0;\nif (!~) begin\n~ = ",
            "end\nif (((~) || ((~[3:0] == 3)))) begin",
        ],
    );
}

/// A message that reads an element does so only when the assertion fails.
#[test]
fn assertion_message_is_evaluated_on_failure() {
    let sv = process("assert i < 4 report std_ulogic'image(m(i)(0)) severity note;");
    in_order(&sv, &["if (!(", ") begin\n~ = ", "vh_report(", "end"]);
}

/// Conditions that need no temporary keep their form.
#[test]
fn plain_conditions_are_unchanged() {
    let sv = process(
        "if i = 1 then i := 2; elsif i = 2 and m(0) = \"0000\" then i := 3; end if; while i < 9 loop i := i + 1; end loop;",
    );
    in_order(&sv, &["end else if (", "while ("]);
    assert!(!sv.contains("vh_l"), "{sv}");
}
