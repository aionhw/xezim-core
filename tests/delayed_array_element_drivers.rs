//! §7.4.2, §10.3.3: an element of an array of nets has no signal of its own,
//! but the stage of a delayed driver of one is a signal of the element's
//! width, so the resolver that reads the stage follows it.

#[test]
fn delayed_drivers_of_an_array_element_take_declared_stages() {
    let (_, m) = xezim_core::parse_and_elaborate_multi(
        &[r#"
module top;
  reg a, b, c;
  wire w[0:3];
  wire [3:0] v[0:1][2:0];
  wire g[0:1];
  assign #1 w[1] = a;
  assign w[1] = b;
  assign #3 v[1][2] = {4{a}};
  assign #2 v[1][2] = {4{b}};
  bufif1 #1 (g[0], a, c);
  bufif1 (g[0], b, c);
endmodule
"#
        .to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate");
    let mut stages: Vec<(&str, u32)> = m
        .signals
        .iter()
        .filter(|(k, _)| k.contains("$drv"))
        .map(|(k, s)| (k.as_ref(), s.width))
        .collect();
    stages.sort();
    assert_eq!(
        stages,
        [
            ("g[0]$drv0", 1),
            ("v[1][2]$drv0", 4),
            ("v[1][2]$drv1", 4),
            ("w[1]$drv0", 1),
        ]
    );
}
