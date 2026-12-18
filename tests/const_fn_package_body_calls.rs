//! §26.3: a bare call inside a package function's body names that package's
//! function, even when the instance folding the constant declares a function
//! of the same name.

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(&[src.to_string()], Some("top"), &[], &["top.sv".into()], &[])
        .unwrap_or_else(|e| panic!("{e}\n{src}"))
        .1
}

const PKG: &str = "\
package p;
    function automatic int helper(); return 1; endfunction
    function automatic int outer(); return helper() + 10; endfunction
endpackage
";

fn param(m: &xezim_core::ElaboratedModule, name: &str) -> Option<u64> {
    m.parameters.get(name).and_then(|v| v.to_u64())
}

#[test]
fn scoped_package_call_uses_the_packages_helper() {
    let src = format!(
        "{PKG}
module child;
    function automatic int helper(); return 100; endfunction
    localparam int W = p::outer();
endmodule
module top;
    function automatic int helper(); return 100; endfunction
    localparam int W = p::outer();
    child c();
endmodule
"
    );
    let m = elaborate(&src);
    assert_eq!(param(&m, "W"), Some(11), "top W: {src}");
    assert_eq!(param(&m, "c.W"), Some(11), "c.W: {src}");
}

#[test]
fn imported_package_call_uses_the_packages_helper() {
    let src = format!(
        "{PKG}
module child;
    import p::*;
    function automatic int helper(); return 100; endfunction
    localparam int W = outer();
endmodule
module top;
    child c();
endmodule
"
    );
    let m = elaborate(&src);
    assert_eq!(param(&m, "c.W"), Some(11), "c.W: {src}");
}
