//! §9.2.3: final procedures execute in zero time, including when declared
//! in an instantiated module or generate block.

fn elaborate(src: &str) -> Result<(), String> {
    xezim_core::parse_and_elaborate_multi(
        &[src.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .map(|_| ())
}

#[test]
fn reject_final_delays_and_event_controls() {
    for (body, diagnostic) in [
        ("final begin #0 $display(\"late\"); end", "blocking delay"),
        ("final begin @(posedge clk) $display(\"late\"); end", "event control"),
        ("final begin wait (clk); end", "wait statement"),
        ("final assert (1) #1 $display(1);", "blocking delay"),
        ("final assert (0) else @(clk) $display(1);", "event control"),
    ] {
        let src = format!(
            "module child; logic clk; {body} endmodule module top; child u(); endmodule"
        );
        let error = elaborate(&src).unwrap_err();
        assert!(error.contains(diagnostic) && error.contains("final procedure"), "{error}");
    }
}

#[test]
fn accept_immediate_final_statements() {
    elaborate(r#"
module top;
    function automatic int value(); return 7; endfunction
    final $display("%0d", value());
endmodule
"#).unwrap();
}
