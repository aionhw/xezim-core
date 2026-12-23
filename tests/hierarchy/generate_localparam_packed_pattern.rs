//! §27.5, §6.20.2, §10.9.1: a localparam declared in a generate block packs
//! an assignment pattern by its declared packed type, as one in the module
//! body does. A packed array, packed vector, packed struct or array of
//! packed structs given a pattern elaborated to 0 there.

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

/// The value of the generate-scope parameter whose name ends in `.leaf`.
fn param(m: &xezim_core::ElaboratedModule, leaf: &str) -> Option<u64> {
    let suffix = format!(".{leaf}");
    let mut keys: Vec<&String> = m
        .parameters
        .keys()
        .filter(|k| k.ends_with(&suffix))
        .collect();
    keys.sort();
    let key = keys.first().unwrap_or_else(|| {
        panic!(
            "no parameter *{suffix}: {:?}",
            m.parameters.keys().collect::<Vec<_>>()
        )
    });
    m.parameters.get(*key).and_then(|v| v.to_u64())
}

#[test]
fn generate_localparam_packs_assignment_patterns() {
    let src = "\
module top;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } s_t;
  if (1) begin : gi
    localparam logic [3:0][2:0] D = '{3'd3, 3'd2, 3'd1, 3'd0};
    localparam logic [7:0] F = '{1,1,1,1,0,0,0,0};
    localparam s_t S = '{a:4'h3, b:4'h4};
    localparam s_t [1:0] SA = '{'{a:4'h5, b:4'h6}, '{a:4'h7, b:4'h8}};
  end
  for (genvar k = 5; k <= 5; k++) begin : gf
    localparam int Dw = $clog2(k);
    localparam logic [3:0][Dw-1:0] A = '{Dw'(32'd3), Dw'(32'd2), Dw'(32'd1), Dw'(32'd0)};
    localparam logic [3:0][Dw-1:0] DF = '{default: 3'd5};
  end
endmodule
";
    let m = elaborate(src);
    for (leaf, want) in [
        ("D", 0x688),
        ("F", 0xf0),
        ("S", 0x34),
        ("SA", 0x5678),
        ("A", 0x688),
        ("DF", 0xb6d),
    ] {
        assert_eq!(param(&m, leaf), Some(want), "{leaf}");
    }
}
