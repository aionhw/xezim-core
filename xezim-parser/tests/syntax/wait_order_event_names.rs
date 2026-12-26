//! IEEE 1800-2023 §15.5.4: `wait_order ( hierarchical_identifier { , ... } )`.

#[test]
fn hierarchical_event_names_parse() {
    for list in ["a, b", "u.a, b", "u.a, v[1].b, g[0].i.c", "$root.top.a, b"] {
        let src = format!("module top; initial wait_order ({list}) ; else ; endmodule\n");
        let parsed = sv_parser::parse(&src);
        assert!(parsed.errors.is_empty(), "{list}: {:?}", parsed.errors);
    }
}
