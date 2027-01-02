//! §A.1.3, §6.20.3: in a parameter port list, a parameter of a user-defined
//! type can follow a type parameter or a value parameter without the
//! `parameter` keyword. `#(type T = int, T V = 0)` was a parse error.

use sv_parser::{
    ast::{
        Description,
        decl::{ParameterDeclaration, ParameterKind},
    },
    parse,
};

/// The names each declaration of the port list `ports` of a class declares.
fn names(ports: &str) -> Vec<Vec<String>> {
    let result = parse(&format!("class c #({ports}); endclass"));
    assert!(result.errors.is_empty(), "{ports}: {:?}", result.errors);
    let Description::Class(class) = &result.source.descriptions[0] else {
        panic!("expected a class");
    };
    let one = |p: &ParameterDeclaration| match &p.kind {
        ParameterKind::Type { assignments } => {
            assignments.iter().map(|a| a.name.name.clone()).collect()
        }
        ParameterKind::Data { assignments, .. } => {
            assignments.iter().map(|a| a.name.name.clone()).collect()
        }
    };
    class.params.iter().map(one).collect()
}

#[test]
fn a_user_type_starts_the_next_parameter() {
    for second in [
        "T V = 0",
        "u_t V = 0",
        "p::u_t V = 0",
        "d#(int) V = null",
        "d#(T)::u_t V = 0",
        "T [1:0] V = 0",
        "u_t [1:0][3:0] V = 0",
        "T V[2] = '{1, 2}",
    ] {
        for first in ["type T = int", "type T", "int T = 1"] {
            let ports = format!("{first}, {second}");
            assert_eq!(names(&ports), [["T"], ["V"]], "{ports}");
        }
    }
}

#[test]
fn a_bare_name_continues_the_declaration() {
    for ports in [
        "type A = int, B",
        "type A = int, B = u_t",
        "int A = 1, B = 2",
        "int A = 1, B [2] = '{1, 2}",
    ] {
        assert_eq!(names(ports), [["A", "B"]], "{ports}");
    }
}
