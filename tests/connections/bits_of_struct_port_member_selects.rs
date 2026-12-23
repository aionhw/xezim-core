//! IEEE 1800-2023 §20.6.2, §11.4.12, §7.2, §7.4.5, §7.4.6: in a submodule's
//! localparam, `$bits` of a concatenation of members of a struct-typed port
//! (`$bits({r_i.fips, r_i.bus})`) is the width of those bits together, and
//! `$bits` of an element or part-select of a packed member (`k_i.key[0]`,
//! `r_i.bus[7:0]`) or of a member of an array element (`r_a[1].bus`) is the
//! width the selects leave. The declared-type sizing
//! (`bits_from_declared_types`) had no arm for any of them and the
//! localparam was 0 (shapes reduced from OpenTitan).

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

const SRC: &str = "\
package p;
  parameter int WideW = 16;
  typedef logic [7:0] byte_t;
  typedef struct packed { logic a; logic [2:0] b; } sub_t;
  typedef struct packed { logic ack; logic fips; logic [31:0] bus; sub_t sub; byte_t [1:0] bytes; } rsp_t;
  typedef struct packed { logic valid; logic [1:0][WideW-1:0] key; logic [3:0][1:0][2:0] cube; } wide_t;
endpackage
module m #(parameter int P = 5) (input p::rsp_t r_i, input p::wide_t k_i,
                                 input p::rsp_t r_a [2], input p::rsp_t [1:0] r_p);
  logic [6:0] loc;
  localparam int W1 = $bits({r_i.fips, r_i.bus});
  localparam int W2 = $bits({r_i.fips, r_i.bus, 3'b0});
  localparam int W3 = $bits({2{r_i.bus}});
  localparam int W4 = $bits({r_i.ack, {r_i.fips, r_i.bus}});
  localparam int W5 = $bits({r_i.sub.b, r_i.ack, loc, P[2:0]});
  localparam int K0 = $bits(k_i.key[0]);
  localparam int KS = $bits(k_i.key[1:0]);
  localparam int C0 = $bits(k_i.cube[2]);
  localparam int C1 = $bits(k_i.cube[2][1]);
  localparam int B0 = $bits(r_i.bus[3]);
  localparam int B8 = $bits(r_i.bus[7:0]);
  localparam int B5 = $bits(r_i.bus[0 +: 5]);
  localparam int T1 = $bits(r_i.bytes[1]);
  localparam int T2 = $bits(r_i.bytes[1][3]);
  localparam int A9 = $bits(r_a[1].bus);
  localparam int AP = $bits({r_a[1].fips, r_p[0].bus});
  logic [W1-1:0] d;
endmodule
module top;
  p::rsp_t r; p::wide_t k; p::rsp_t ra [2]; p::rsp_t [1:0] rp;
  m u(.r_i(r), .k_i(k), .r_a(ra), .r_p(rp));
endmodule
";

#[test]
fn bits_of_struct_port_member_selects() {
    let m = elaborate(SRC);
    for (k, want) in [
        ("u.W1", 33),
        ("u.W2", 36),
        ("u.W3", 64),
        ("u.W4", 34),
        ("u.W5", 14),
        ("u.K0", 16),
        ("u.KS", 32),
        ("u.C0", 6),
        ("u.C1", 3),
        ("u.B0", 1),
        ("u.B8", 8),
        ("u.B5", 5),
        ("u.T1", 8),
        ("u.T2", 1),
        ("u.A9", 32),
        ("u.AP", 33),
    ] {
        assert_eq!(
            m.parameters.get(k).and_then(|v| v.to_u64()),
            Some(want),
            "{k}"
        );
    }
    assert_eq!(m.signals.get("u.d").map(|s| s.width), Some(33));
}
