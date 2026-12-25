use std::process::Command;

#[test]
fn vhdl_inputs_require_opt_in() {
    let root = std::env::temp_dir().join(format!("sv-parse-mode-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(root.join("ok.sv"), "module top; endmodule").unwrap();
    std::fs::write(root.join("ok.VHDL"), "entity dut is end entity;").unwrap();
    std::fs::write(
        root.join("bad.vhd"),
        "entity dut is port (a: in bit; end entity;",
    )
    .unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_sv-parse"))
            .current_dir(&root)
            .args(args)
            .output()
            .unwrap()
    };
    assert!(run(&["ok.sv"]).status.success());
    for args in [
        &["ok.VHDL"][..],
        &["ok.sv", "ok.VHDL"],
        &["--std=19", "ok.sv"],
    ] {
        let out = run(args);
        assert!(
            !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("--ena-vhd"),
            "{out:?}"
        );
    }
    assert!(
        run(&["ok.sv", "--ena-vhd", "--std=19", "ok.VHDL"])
            .status
            .success()
    );
    assert!(!run(&["--ena-vhd", "bad.vhd"]).status.success());
    std::fs::remove_dir_all(root).unwrap();
}
