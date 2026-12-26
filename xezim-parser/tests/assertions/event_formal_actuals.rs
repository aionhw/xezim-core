//! IEEE 1800-2023 §16.8, §17.2, A.2.10: the actual and the default of an event
//! formal is an event expression, with `or` and `iff`.

fn parses(src: &str) {
    let parsed = sv_parser::parse(src);
    assert!(parsed.errors.is_empty(), "{src}: {:?}", parsed.errors);
}

#[test]
fn actuals_and_defaults_are_event_expressions() {
    for item in [
        "c: cover property (q(posedge clk or negedge clk2));",
        "c: cover property (q(posedge clk iff en));",
        "c: cover property (q(.e((posedge clk) or clk2)));",
        "sequence d(event e = posedge clk or posedge clk2); @(e) en; endsequence",
        "property d(event e = negedge clk iff en); @(e) en; endproperty",
    ] {
        parses(&format!(
            "module m(input logic clk, clk2, en);\n  sequence q(event e); @(e) en; endsequence\n  {item}\nendmodule\n"
        ));
    }
    parses(
        "checker k(event e = posedge clk iff en, logic a = 1); endchecker\nmodule m; endmodule\n",
    );
}
