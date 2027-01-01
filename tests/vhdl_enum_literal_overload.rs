//! An enumeration literal is overloaded as a function without parameters
//! is (IEEE 1076-2008 §5.2): a subprogram of the same name is an
//! alternative only if a call without arguments fits it (§12.5).

use xezim_core::vhdl;

/// Two packages, each with a declaration named `ra_or_zero`: the literal
/// and `sub`.
fn check(sub: &str, body: &str, stmts: &str) -> String {
    let src = format!(
        "package p1 is type t is (none, ra, ra_or_zero); end package;\n\
         package p2 is {sub}; end package;\n\
         package body p2 is {sub} is begin {body} end; end package body;\n\
         use work.p1.all; use work.p2.all;\n\
         entity e is end entity;\narchitecture a of e is\n\
         function f(x : t) return boolean is begin return x = ra_or_zero; end;\n\
         signal s : t;\nsignal n : integer;\nbegin\n\
         process begin\n{stmts}\nwait; end process;\nend architecture;\n"
    );
    vhdl::check_design(&[("work", "t.vhd", src.as_bytes())]).join("\n")
}

const LITERAL: &str = "assert f(ra_or_zero) and s /= ra_or_zero;\ns <= ra_or_zero;\n\
                       case s is when ra_or_zero => null; when others => null; end case;";

#[test]
fn function_that_needs_arguments() {
    let sub = "function ra_or_zero(a, b : integer) return integer";
    let e = check(
        sub,
        "return a + b;",
        &format!("{LITERAL}\nn <= ra_or_zero(2, 3);"),
    );
    assert_eq!(e, "");
}

#[test]
fn function_of_the_same_result_type_that_needs_arguments() {
    let sub = "function ra_or_zero(a : integer) return work.p1.t";
    let e = check(
        sub,
        "return work.p1.ra;",
        &format!("{LITERAL}\ns <= ra_or_zero(2);"),
    );
    assert_eq!(e, "");
}

#[test]
fn procedure_of_the_same_name() {
    let e = check(
        "procedure ra_or_zero",
        "null;",
        &format!("{LITERAL}\nra_or_zero;"),
    );
    assert_eq!(e, "");
}

/// The context's type decides between two that fit without arguments.
#[test]
fn function_called_without_arguments() {
    for sub in [
        "function ra_or_zero return integer",
        "function ra_or_zero(a : integer := 4) return integer",
    ] {
        let e = check(sub, "return 7;", &format!("{LITERAL}\nn <= ra_or_zero;"));
        assert_eq!(e, "", "{sub}");
    }
}

#[test]
fn neither_fits() {
    let sub = "function ra_or_zero(a, b : integer) return integer";
    let e = check(sub, "return a + b;", "n <= ra_or_zero;");
    assert!(
        e.contains("no enumeration literal ra_or_zero of the expected type"),
        "{e}"
    );
}

const P: &str = "use work.p.all;";
const Q: &str = "use work.q.all;";
const LOCAL: &str = "function ready return work.p.t is begin return work.p.idle; end;";
const LITERAL_ALIAS: &str = "alias ready is work.p.ready[return work.p.t];";
/// A function with these parameters is no homograph of a literal, and a call
/// without arguments fits it.
const DEFAULT: &str = "(x : integer := 0)";

/// Lower a process with the declarations `inner` and `stmt`, in an
/// architecture with the declarations `decls`. Package `p` has the literal
/// `ready` of type `t`, `q` a function `ready` with `params` that returns
/// `ret`. Gives whether a function `ready` is called.
fn lower(
    uses: &str,
    (params, ret): (&str, &str),
    decls: &str,
    inner: &str,
    stmt: &str,
) -> Result<bool, String> {
    let src = format!(
        "package p is type t is (idle, ready); end package;\n\
         package q is function ready{params} return {ret}; end package;\n\
         package body q is function ready{params} return {ret} is\n\
         begin return {ret}'left; end; end package body;\n\
         {uses}\nentity e is end entity;\narchitecture a of e is\n\
         signal s : work.p.t;\n{decls}\nbegin\n\
         process\n{inner}\nbegin\n{stmt}\nwait; end process;\nend architecture;\n"
    );
    vhdl::lower_design(&[("work", "t.vhd", src.as_bytes())])
        .map(|sv| sv.contains("_ready("))
        .map_err(|e| e.join("\n"))
}

fn assert_ambiguous(uses: &str, params: &str, decls: &str, inner: &str) {
    let e = lower(uses, (params, "work.p.t"), decls, inner, "s <= ready;").unwrap_err();
    assert!(
        e.contains("ambiguous call of ready"),
        "{uses} {params} {decls} {inner}: {e}"
    );
}

/// Neither the order of the use clauses nor the kind of declaration decides
/// between a literal and a function of its type.
#[test]
fn used_literal_and_function_of_its_type_are_ambiguous() {
    for uses in [format!("{P} {Q}"), format!("{Q} {P}")] {
        for params in ["", DEFAULT] {
            assert_ambiguous(&uses, params, "", "");
        }
    }
}

/// Homographs hide each other (§12.3, §12.4), other declarations do not.
#[test]
fn local_function_and_used_literal() {
    let called = lower(P, ("", "work.p.t"), LOCAL, "", "s <= ready;");
    assert_eq!(called, Ok(true));
    let other = LOCAL.replace("ready", &format!("ready{DEFAULT}"));
    assert_ambiguous(P, "", &other, "");
}

#[test]
fn inner_literal_and_outer_function() {
    for (uses, decls) in [(Q, ""), ("", LOCAL)] {
        let called = lower(uses, ("", "work.p.t"), decls, LITERAL_ALIAS, "s <= ready;");
        assert_eq!(called, Ok(false), "{uses}{decls}");
    }
    assert_ambiguous(Q, DEFAULT, "", LITERAL_ALIAS);
}

/// The parameter of 'VAL is of any integer type, which only the function is.
#[test]
fn function_as_the_parameter_of_val() {
    let uses = format!("{P} {Q}");
    let stmt = "s <= work.p.t'val(ready);";
    let called = lower(&uses, ("", "integer"), "", "", stmt);
    assert_eq!(called, Ok(true));
}
