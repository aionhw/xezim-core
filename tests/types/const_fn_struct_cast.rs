//! §6.24.1 + §7.2.1 + §11.5.1: a constant function that casts to a packed-struct
//! typedef in its body must still fold at elaboration, and a select applied to a
//! call result must fold too.
//!
//! Both gaps left the parameter a deferred zero: `$display` of the parameter
//! itself looked right (the run-time path re-evaluated the deferred init), while
//! every elaboration-time dependent — a part-select, a member-select, a shift
//! sized by it — folded against 0.

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(&[src.to_string()], Some("top"), &[], &["top.sv".into()], &[])
        .unwrap_or_else(|e| panic!("{e}\n{src}"))
        .1
}

const PKG: &str = "\
package p;
  typedef struct packed { logic [2:0] node_id; logic [3:0] sub_node_id; } xpt_dest_t;
endpackage
";

/// A cast to a packed-struct typedef in the body defeated folding of the whole
/// function; the plain-literal and per-member assignment forms already worked.
#[test]
fn struct_cast_in_body_still_folds() {
    for body in [
        "f = xpt_dest_t'(0); f = {3'b000, 4'd11};",
        "f = {3'b000, 4'd11}; f = xpt_dest_t'(f);",
        "f = 7'b0; f = {3'b000, 4'd11};",
        "f.node_id = 3'b000; f.sub_node_id = 4'd11;",
    ] {
        let src = format!(
            "{PKG}\nmodule top; import p::*;\n\
             function automatic xpt_dest_t f(); {body} endfunction\n\
             localparam logic [6:0] W = f();\n\
             localparam logic [3:0] S = W[3:0];\nendmodule\n"
        );
        let m = elaborate(&src);
        assert_eq!(m.parameters.get("W").and_then(|v| v.to_u64()), Some(0b0001011), "W: {body}");
        assert_eq!(m.parameters.get("S").and_then(|v| v.to_u64()), Some(0b1011), "S: {body}");
    }
}

/// A part-select of a call result was not recognised as containing a call, so
/// the constant-function substitution never ran. (A MEMBER-select of a call
/// result, `f().field`, is a separate gap: folding the call to a plain literal
/// discards the struct layout the member needs.)
#[test]
fn part_select_of_call_result_folds() {
    let src = format!(
        "{PKG}\nmodule top; import p::*;\n\
         function automatic xpt_dest_t f(); f = {{3'b000, 4'd11}}; endfunction\n\
         localparam logic [3:0] Q = f()[3:0];\nendmodule\n"
    );
    let m = elaborate(&src);
    assert_eq!(m.parameters.get("Q").and_then(|v| v.to_u64()), Some(0b1011), "Q");
}

/// The Neoverse N2 shape: a struct localparam from a call, a part-select of it,
/// and a mask shifted by that select. The zero produced 1 instead of 1<<11,
/// which tied off a response slot and stopped the cluster from powering up.
#[test]
fn struct_localparam_select_sizes_a_shift() {
    let src = format!(
        "{PKG}\nmodule top; import p::*;\n\
         function automatic xpt_dest_t f(); f = xpt_dest_t'(0); f = {{3'b000, 4'd11}}; endfunction\n\
         localparam xpt_dest_t MN_DEST = f();\n\
         localparam logic [3:0] MN_SUBID_DEST = MN_DEST[3:0];\n\
         localparam logic [15:0] MASK = 16'b1 << MN_SUBID_DEST;\nendmodule\n"
    );
    let m = elaborate(&src);
    assert_eq!(m.parameters.get("MN_SUBID_DEST").and_then(|v| v.to_u64()), Some(11), "MN_SUBID_DEST");
    assert_eq!(m.parameters.get("MASK").and_then(|v| v.to_u64()), Some(1 << 11), "MASK");
}
