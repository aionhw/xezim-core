//! IEEE 1800-2023 §26.3, §13.4.3, §23.9: a constant of a package that calls a
//! function by its plain name calls the package's own function, whichever
//! other package (or `$unit`) has one of that name. It called the function
//! of the package that comes first by name.
//!
//! Every expected value agrees with Verilator 5.046.

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".into()],
        &[],
    )
    .unwrap_or_else(|e| panic!("{e}\n{src}"))
    .1
}

/// Check localparams of the top module, each set from an expression.
fn check(design: &str, wants: &[(&str, u64)]) -> xezim_core::ElaboratedModule {
    let mut top = String::from("module top;\n");
    for (i, (e, _)) in wants.iter().enumerate() {
        top += &format!("  localparam longint unsigned P{i} = {e};\n");
    }
    let src = format!("{design}{top}endmodule\n");
    let m = elaborate(&src);
    let wrong: Vec<_> = wants
        .iter()
        .enumerate()
        .map(|(i, (e, want))| (e, want, m.parameters.get(&format!("P{i}"))))
        .filter(|(_, want, got)| got.and_then(|v| v.to_u64()) != Some(**want))
        .collect();
    assert!(wrong.is_empty(), "{src}\n{wrong:#?}");
    m
}

/// The package `name`, whose functions add `k` and return `w` bits.
fn package(name: &str, k: u32, w: u32) -> String {
    format!(
        "package {name};
  typedef struct packed {{ logic v; logic [7:0] a; }} r_t;
  typedef r_t [2:0] map_t;
  function automatic int k(); return {k}; endfunction
  function automatic int f(int x); return x + k(); endfunction
  function automatic logic [{w}-1:0] g(int x); return x; endfunction
  localparam int S = f(1);
  localparam r_t R = '{{v: 1, a: f(2)}};
  localparam map_t M = '{{0: '{{1, f(3)}}, default: '0}};
  localparam int U [2] = '{{f(1), f(2)}};
  localparam G = g(3);
  localparam logic [15:0] C = {{g(3), g(2)}};
  localparam int L = other::f(1);
  localparam int B [2] = '{{$bits(g(3)), $bits({{g(3), g(2)}})}};
  typedef logic [f(1)-1:0] d_t;
  typedef struct packed {{ logic [f(2)-1:0] m; logic n; }} s_t;
  typedef enum int {{ E = f(6) }} e_t;
  function automatic logic [f(2)-1:0] h(int x);
    logic [f(3)-1:0] t;
    return $bits(t) + x;
  endfunction
endpackage
"
    )
}

/// Two packages with the same functions, in both orders.
#[test]
fn functions_of_two_packages() {
    let other = "package other; function automatic int f(int x); return x + 100; endfunction\n\
                 endpackage\n";
    for (first, second) in [("pa", "pb"), ("pb", "pa")] {
        let design = format!("{other}{}{}", package(first, 5, 4), package(second, 9, 7));
        for (p, k, w) in [(first, 5, 4), (second, 9, 7)] {
            let wants = [
                ("S", k + 1),
                ("R", 0x100 | (k + 2)),
                ("U[1]", k + 2),
                ("C", 3 << w | 2),
                ("L", 101),
                ("B[0]", w),
                ("B[1]", 2 * w),
                ("E", k + 6),
                ("h(1)", k + 4),
            ];
            let wants = wants.map(|(e, want)| (format!("{p}::{e}"), want));
            let widths = [("d_t", k + 1), ("s_t", k + 3)];
            let widths = widths.map(|(e, want)| (format!("$bits({p}::{e})"), want));
            let all: Vec<_> = wants.iter().chain(&widths).collect();
            let all: Vec<_> = all.iter().map(|(e, want)| (e.as_str(), *want)).collect();
            let m = check(&design, &all);
            let own = |n: &str| m.parameters.get(&format!("{p}::{n}")).cloned();
            let map = own("M").and_then(|v| v.to_u64());
            assert_eq!(map, Some(0x100 | (k + 3)), "{p}::M");
            assert_eq!(own("G").map(|v| u64::from(v.width)), Some(w), "{p}::G");
        }
    }
}

/// §26.3: a function that a package imports, by name or by a wildcard, and
/// one that it names with its package.
#[test]
fn imported_functions() {
    let design = "\
package pa;
  function automatic int f(int x); return x + 1; endfunction
  function automatic int g(int x); return x + 2; endfunction
endpackage
package pc;
  function automatic int f(int x); return x + 100; endfunction
  function automatic int g(int x); return f(x) + 1; endfunction
endpackage
package wild; import pc::*; localparam int A = f(1), B = g(1), C = pa::f(1); endpackage
package named; import pc::f; import pa::*; localparam int A = f(1), B = g(1); endpackage
package own;
  import pc::*;
  function automatic int f(int x); return x + 10; endfunction
  localparam int A = f(1), B = g(1);
endpackage
";
    check(
        design,
        &[
            ("wild::A", 101),
            ("wild::B", 102),
            ("wild::C", 2),
            ("named::A", 101),
            ("named::B", 3),
            ("own::A", 11),
            ("own::B", 102),
        ],
    );
}

/// §3.12.1, §23.9: a function of `$unit` or of a module that a package's
/// function shares its name with.
#[test]
fn functions_outside_the_package() {
    let design = "\
function automatic int f(int x); return x + 500; endfunction
function automatic int g(int x); return f(x) + 1; endfunction
package p;
  function automatic int f(int x); return x + 1; endfunction
  localparam int A = f(1), B = g(1);
endpackage
package q; localparam int A = f(1); endpackage
";
    let m = check(design, &[("p::A", 2), ("f(1)", 501), ("p::f(1)", 2)]);
    let value = |n: &str| m.parameters.get(n).and_then(|v| v.to_u64());
    assert_eq!(value("p::A"), Some(2));
    assert_eq!((value("p::B"), value("q::A")), (Some(502), Some(501)));
    let design = "\
package p;
  function automatic int f(int x); return x + 1; endfunction
  localparam int A = f(1);
endpackage
module kid;
  function automatic int f(int x); return x + 700; endfunction
  localparam int A = f(1), B = p::A;
endmodule
module top; kid u(); endmodule
";
    let m = elaborate(design);
    let value = |n: &str| m.parameters.get(n).and_then(|v| v.to_u64());
    assert_eq!((value("u.A"), value("u.B")), (Some(701), Some(2)));
}
