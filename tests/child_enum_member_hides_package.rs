//! IEEE 1800-2023 §6.19, §26.3: an enum member that a child module declares
//! is the constant its own parameter overrides and packed ranges read, ahead
//! of a package's or `$unit`'s member of the same name.

const LEAF: &str = "
module leaf #(parameter logic [7:0] R = 0)(output logic [7:0] o);
  assign o = R;
endmodule
";

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    let src = format!("{LEAF}{src}");
    let (_, d) =
        xezim_core::parse_and_elaborate_multi(&[src], Some("t"), &[], &["t.sv".into()], &[])
            .expect("elaborate");
    d
}

fn int(d: &xezim_core::ElaboratedModule, name: &str) -> Option<i64> {
    d.parameters.get(name).and_then(|v| v.to_i64())
}

const PACKAGE: &str = "
package p;
  typedef enum logic [15:0] {ResetSt = 16'hf6bc, OtherSt = 16'h0123} other_e;
endpackage
";

#[test]
fn override_reads_the_childs_member() {
    for import in ["", "import p::*;"] {
        let d = elaborate(&format!(
            "{PACKAGE}
module m(output logic [7:0] o);
  {import}
  typedef enum logic [7:0] {{ResetSt = 8'h9c, NextSt = 8'h63}} state_e;
  leaf #(.R(ResetSt)) l(.o);
endmodule
module t; wire [7:0] o; m u(.o); endmodule
"
        ));
        assert_eq!(int(&d, "u.l.R"), Some(0x9c), "import: {import:?}");
        assert_eq!(int(&d, "p::ResetSt"), Some(0xf6bc));
    }
}

#[test]
fn each_child_reads_its_own_member() {
    let d = elaborate(&format!(
        "{PACKAGE}
module a(output logic [7:0] o);
  typedef enum logic [7:0] {{ResetSt = 8'h11}} state_e;
  leaf #(.R(ResetSt)) l(.o);
endmodule
module b(output logic [7:0] o);
  typedef enum logic [7:0] {{ResetSt = 8'h22}} state_e;
  leaf #(.R(ResetSt)) l(.o);
endmodule
module c(output logic [7:0] o);
  import p::*;
  leaf #(.R(ResetSt)) l(.o);
endmodule
module t; wire [7:0] x, y, z; a ua(.o(x)); b ub(.o(y)); c uc(.o(z)); endmodule
"
    ));
    assert_eq!(int(&d, "ua.l.R"), Some(0x11));
    assert_eq!(int(&d, "ub.l.R"), Some(0x22));
    // A child that declares none still reads the imported member.
    assert_eq!(int(&d, "uc.l.R"), Some(0xbc));
}

#[test]
fn packed_range_reads_the_childs_member() {
    let d = elaborate(
        "
package p; typedef enum int {W = 5} w_e; endpackage
module m;
  typedef enum int {W = 12} size_e;
  logic [W-1:0] v;
endmodule
module t; m u(); endmodule
",
    );
    assert_eq!(d.signals["u.v"].width, 12);
}

#[test]
fn unit_member_gives_way_to_the_childs() {
    let d = elaborate(
        "
typedef enum logic [15:0] {ResetSt = 16'hf6bc} other_e;
module m(output logic [7:0] o);
  typedef enum logic [7:0] {ResetSt = 8'h9c} state_e;
  leaf #(.R(ResetSt)) l(.o);
endmodule
module t; wire [7:0] o; m u(.o); endmodule
",
    );
    assert_eq!(int(&d, "u.l.R"), Some(0x9c));
}

#[test]
fn anonymous_and_ranged_members_hide_a_packages_too() {
    let d = elaborate(
        "
package p; typedef enum logic [7:0] {A = 8'h40, S0, S1} other_e; endpackage
module m(output logic [7:0] o, q);
  enum logic [7:0] {A = 8'h07} st;
  typedef enum logic [7:0] {S[2] = 8'h20} ranged_e;
  leaf #(.R(A)) l(.o);
  leaf #(.R(S1)) k(.o(q));
endmodule
module t; wire [7:0] o, q; m u(.o, .q); endmodule
",
    );
    assert_eq!(int(&d, "u.l.R"), Some(0x07));
    assert_eq!(int(&d, "u.k.R"), Some(0x21));
}

/// A body whose only declaration is the variable: no parameter, no typedef.
#[test]
fn anonymous_enum_alone_hides_a_packages_member() {
    let d = elaborate(&format!(
        "{PACKAGE}
module m(output logic [7:0] o);
  enum logic [7:0] {{ResetSt = 8'h9c, NextSt = 8'h63}} st;
  leaf #(.R(ResetSt)) l(.o);
endmodule
module t; wire [7:0] o; m u(.o); endmodule
"
    ));
    assert_eq!(int(&d, "u.l.R"), Some(0x9c));
}

/// Same low bits, different width: `$bits` of the member is the child's.
#[test]
fn equal_value_keeps_the_childs_width() {
    let d = elaborate(
        "
package p; typedef enum logic [15:0] {E = 16'h0007} other_e; endpackage
module m;
  typedef enum logic [3:0] {E = 4'h7} e_t;
  localparam int B = $bits({E, E});
endmodule
module t; m u(); endmodule
",
    );
    assert_eq!(int(&d, "u.B"), Some(8));
}

/// A member keeps its sign, its bits above 64 and its x and z bits (§6.19).
#[test]
fn override_keeps_the_members_whole_value() {
    let members = [
        ("int", "-3"),
        ("logic [99:0]", "100'hA_0000_0000_0000_0000_0000_0001"),
        ("logic [3:0]", "4'b1x0z"),
    ];
    for typedef in [true, false] {
        let decls: String = members
            .iter()
            .enumerate()
            .map(|(i, (base, value))| {
                let (head, name) = if typedef {
                    ("typedef ", "_t")
                } else {
                    ("", "_v")
                };
                format!("  {head}enum {base} {{M{i} = {value}}} e{i}{name};\n")
            })
            .collect();
        let d = elaborate(&format!(
            "module any #(parameter P = 0, Q = 0, R = 0)(); endmodule
module m;
{decls}
  any #(.P(M0), .Q(M1), .R(M2)) l();
  if (M0 < 0) begin : neg any n(); end
endmodule
module t; m u(); endmodule
"
        ));
        assert_eq!(int(&d, "u.l.P"), Some(-3), "typedef: {typedef}");
        let bits = |name: &str| d.parameters[name].to_bin();
        let wide = format!("1010{}1", "0".repeat(95));
        assert_eq!(bits("u.l.Q"), wide, "typedef: {typedef}");
        assert_eq!(bits("u.l.R").to_lowercase(), "1x0z", "typedef: {typedef}");
        assert!(d.parameters.contains_key("u.neg.n.P"), "typedef: {typedef}");
    }
}

/// A generate region adds no scope (§27.3), and an enum inside a struct
/// declares its members around the struct (§6.19). A generate block is a
/// scope, so its enum leaves the module's constants alone.
#[test]
fn nested_module_scope_enums_hide_a_packages_member() {
    const ENUM: &str = "enum logic [7:0] {ResetSt = 8'h9c}";
    for (decl, want) in [
        (format!("generate {ENUM} st; endgenerate"), 0x9c),
        (format!("struct packed {{{ENUM} e; logic x;}} s;"), 0x9c),
        (format!("typedef struct packed {{{ENUM} e;}} s_t;"), 0x9c),
        (
            format!("generate struct packed {{struct packed {{{ENUM} e;}} i;}} s; endgenerate"),
            0x9c,
        ),
        (format!("if (1) begin : g {ENUM} st; end"), 0xbc),
    ] {
        let d = elaborate(&format!(
            "{PACKAGE}
module m(output logic [7:0] o);
  import p::*;
  {decl}
  leaf #(.R(ResetSt)) l(.o);
endmodule
module t; wire [7:0] o; m u(.o); endmodule
"
        ));
        assert_eq!(int(&d, "u.l.R"), Some(want), "{decl}");
    }
}
