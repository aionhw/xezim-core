//! STD_LOGIC_1164's READ, OREAD and HREAD of a vector (IEEE 1076-2008
//! §16.4) read plain digits in one step when the vector is packed; the IEEE
//! body, one character and one slice at a time, stays for anything else.

use xezim_core::vhdl;

fn lowered(body: &str) -> String {
    let src = format!(
        "library ieee; use ieee.std_logic_1164.all; use std.textio.all;\n\
         entity t is end;\narchitecture a of t is begin\n  process\n\
         variable l : line; variable g : boolean;\n\
         variable v : std_logic_vector(5 downto 0); variable b : bit_vector(3 downto 0);\n\
         begin\n{body}\n wait;\n end process;\nend architecture;\n"
    );
    vhdl::lower_design(&[("work", "t.vhd", src.as_bytes())])
        .unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

/// The text of the generated function whose name contains `name`.
fn function<'a>(sv: &'a str, name: &str) -> &'a str {
    let start = sv
        .match_indices("  function automatic")
        .map(|(i, _)| i)
        .find(|i| sv[*i..].lines().next().is_some_and(|l| l.contains(name)))
        .unwrap_or_else(|| panic!("no function {name} in:\n{sv}"));
    let len = sv[start..].find("endfunction").expect("end of function");
    &sv[start..start + len]
}

#[test]
fn a_vector_read_tries_all_its_digits_first() {
    for (call, name, digits) in [
        ("hread(l, v, g);", "vh_tio_rh_6", 2),
        ("oread(l, v, g);", "vh_tio_ro_6", 2),
        ("read(l, v, g);", "vh_tio_rb_6", 6),
    ] {
        let sv = lowered(call);
        let read = function(&sv, name);
        assert!(
            read.contains(&format!("s.substr(p, p + {digits} - 1)")),
            "{read}"
        );
        let body = function(&sv, &format!("_{}_s", call.split('(').next().unwrap()));
        let fast = body.find(&format!("if ({name}(")).expect("the call");
        assert!(body[fast..].contains("= 1; return; end"), "{body}");
        // The IEEE body follows, for everything else.
        assert!(body[fast..].contains("while ("), "{body}");
    }
}

#[test]
fn a_value_that_does_not_fit_is_left_to_the_ieee_body() {
    // Two hexadecimal digits are eight bits, two more than the vector.
    let sv = lowered("hread(l, v);");
    assert!(function(&sv, "vh_tio_rh_6").contains("if (x[7:6] != 0) return 0;"));
    // Six octal bits fill it.
    let sv = lowered("oread(l, v);");
    assert!(!function(&sv, "vh_tio_ro_6").contains("!= 0) return 0;"));
}

#[test]
fn a_value_without_elements_is_read() {
    let sv = lowered("read(l, b, g);");
    assert!(sv.contains(".d.size() == 0;"), "{sv}");
}
