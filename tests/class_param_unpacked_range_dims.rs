//! §8.25, §7.4.1: an unpacked range of a class property that names a value
//! parameter of the class header (`int r[N-1:0]`) is sized per
//! specialization, also when an enclosing module declares a parameter of the
//! same name and for the outer dimensions of an array of queues
//! (`int q[N-1:0][$]`).

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1
}

fn sized(m: &xezim_core::ElaboratedModule, class: &str, prop: &str) -> bool {
    m.classes
        .get(class)
        .unwrap_or_else(|| panic!("no class {class}"))
        .param_sized_props
        .contains_key(prop)
}

#[test]
fn header_parameter_ranges_are_parameter_sized() {
    let m = elaborate(
        r#"
class c #(int N = 2);
  int r[N-1:0];
  int s[N];
  int q[N-1:0][$];
endclass
module top;
  c #(4) o = new;
endmodule
"#,
    );
    for p in ["r", "s", "q"] {
        assert!(sized(&m, "c", p), "{p} is not sized per specialization");
    }
}

#[test]
fn same_named_module_parameter_does_not_fix_the_size() {
    let m = elaborate(
        r#"
class c #(int N = 2);
  int r[N-1:0];
  int q[N-1:0][$];
endclass
module top #(parameter int N = 8);
  c #(4) o = new;
endmodule
"#,
    );
    for p in ["r", "q"] {
        assert!(sized(&m, "c", p), "{p} took the module's N");
    }
}
