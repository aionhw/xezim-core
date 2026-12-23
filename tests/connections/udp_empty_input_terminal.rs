//! §29.7, §23.3.2.2: an empty input terminal of a UDP instance
//! (`lat u (q, d, g, , p, gnd)`) is unconnected and reads z, as an
//! unconnected module input does. The instance was skipped with a port
//! mismatch warning, so its output net had no driver: every sky130 flop and
//! latch model leaves its notifier terminal empty. Run-time values are pinned
//! in xezim's tests.
use xezim_core::ast::expr::{ExprKind, NumberLiteral};

const SRC: &str = r#"
primitive lat (q, d, g, n);
  output q; input d, g, n; reg q;
  table
     ?  0  ? : ? : - ;
     0  1  ? : ? : 0 ;
     1  1  ? : ? : 1 ;
  endtable
endprimitive
module top;
  reg d, g, n;
  wire q1, q2;
  lat u1 (q1, d, g, n);
  lat u2 (q2, d, g, );
endmodule
"#;

fn elaborate() -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(&[SRC.to_string()], Some("top"), &[], &["t.v".to_string()], &[])
        .expect("elaborate")
        .1
}

#[test]
fn empty_input_terminal_keeps_the_instance() {
    let m = elaborate();
    let u2 = m
        .udp_instances
        .iter()
        .find(|u| u.inst_path.ends_with("u2"))
        .expect("u2 must not be skipped");
    assert_eq!(u2.inputs.len(), 3);
    assert!(
        matches!(&u2.inputs[2].kind, ExprKind::Number(__z) if matches!(&**__z, NumberLiteral::UnbasedUnsized('z'))),
        "empty terminal reads z: {:?}",
        u2.inputs[2].kind
    );
    assert!(m.udp_instances.iter().any(|u| u.inst_path.ends_with("u1")));
}

#[test]
fn empty_output_terminal_still_skips_the_instance() {
    let src = SRC.replace("lat u2 (q2, d, g, );", "lat u2 ( , d, g, n);");
    let m = xezim_core::parse_and_elaborate_multi(&[src], Some("top"), &[], &["t.v".to_string()], &[])
        .expect("elaborate")
        .1;
    assert!(!m.udp_instances.iter().any(|u| u.inst_path.ends_with("u2")));
}
