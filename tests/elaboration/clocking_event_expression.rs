//! §14.3: the parser must retain the complete clocking event list for a
//! clocking block, including selects and multi-term event lists.

use xezim_core::{
    ast::{Description, stmt::Edge},
    elaborate::{Definition, elaborate_module},
    hasher::HashMap,
};

#[test]
fn selected_bit_event_is_retained() {
    let parsed = xezim_core::parse_str(
        r#"
module top;
  logic [1:0] v;
  clocking cb @(posedge v[1]);
  endclocking
endmodule
"#,
    )
    .expect("parse");
    let Description::Module(module) = &parsed.source.descriptions[0] else {
        panic!("module");
    };
    let model =
        elaborate_module(Definition::Module(module), &HashMap::default()).expect("elaborate");
    let cb = &model.clocking_blocks["cb"];
    assert_eq!(cb.clock_events.len(), 1);
    assert!(matches!(cb.clock_events[0].edge, Some(Edge::Posedge)));
}

#[test]
fn multi_term_event_list_is_retained() {
    let parsed = xezim_core::parse_str(
        r#"
module top;
  logic clk, rst;
  clocking cb @(posedge clk or negedge rst);
  endclocking
endmodule
"#,
    )
    .expect("parse");
    let Description::Module(module) = &parsed.source.descriptions[0] else {
        panic!("module");
    };
    let model =
        elaborate_module(Definition::Module(module), &HashMap::default()).expect("elaborate");
    let cb = &model.clocking_blocks["cb"];
    assert_eq!(cb.clock_events.len(), 2);
    assert!(matches!(cb.clock_events[0].edge, Some(Edge::Posedge)));
    assert!(matches!(cb.clock_events[1].edge, Some(Edge::Negedge)));
}
