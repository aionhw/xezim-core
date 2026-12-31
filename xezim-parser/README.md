# xezim-parser

The `sv-parser` crate provides the SystemVerilog front end for
[Xezim](https://github.com/aionhw/xezim). It preprocesses and parses
IEEE 1800-2017 and 1800-2023 source into a typed AST. The `sv-parse`
command also checks VHDL sources with `--ena-vhd`.

Run the commands below from `xezim-parser/` with Rust 1.100 or newer.

---

## Project Layout

```
src/
├── lexer/          — tokenizer (scanner, keywords, literals)
├── preprocessor/   — `include, `define, `ifdef, ... directive expansion
├── parse/          — recursive-descent parser over the token stream
│   ├── declarations.rs
│   ├── expressions.rs
│   ├── items.rs
│   ├── statements.rs
│   └── types.rs
├── ast/            — pure-data AST types (one file per IEEE 1800 chapter)
│   ├── decl.rs     — declarations (§A.2)
│   ├── expr.rs     — expressions (§A.8)
│   ├── stmt.rs     — statements (§A.6)
│   ├── module.rs   — module / program / interface shells
│   └── types.rs    — data types, nets, packed/unpacked dimensions
├── serde/          — optional serialization support (see below)
├── diagnostics/    — diagnostics & error reporting
├── strict_check/   — additional SystemVerilog checks
├── vhdl.rs         — VHDL input classification and revision selection
├── lib.rs          — crate root, public API
├── main.rs         — `sv-parse` binary (smoke-test runner)
└── tests.rs
```

---

## Quick start

```rust
use sv_parser::parse;

let result = parse("module top; endmodule");
assert!(result.errors.is_empty());
assert_eq!(result.source.descriptions.len(), 1);
```

Parse a file with preprocessor settings:

```rust
use sv_parser::parse_file;

let result = parse_file(
    "design.sv",
    &["./includes"],            // -I include dirs
    &[("SYNTHESIS", "1")],      // -D defines
).expect("read design.sv");
assert!(result.errors.is_empty());
```

---

## Cargo features

| Feature | Default | Effect |
|---|---|---|
| `serde` | On | Enables `Serialize` / `Deserialize` on every AST type via gated `cfg_attr(feature="serde", ...)` derives. Code lives in `src/serde/`. |
| `json-cli` | On | Enables `sv-parse --dump-json` for SystemVerilog and enables `serde`. |

Disable serde to build the AST as pure data with no serialization trait impls:

```bash
cargo build --no-default-features
```

---

## Build & test

```bash
cargo build            # debug
cargo build --release
cargo test
cargo build --no-default-features   # without serde
```

The `sv-parse` binary does a quick parse-only smoke test of a file:

```bash
cargo run --bin sv-parse -- path/to/source.sv
cargo run --bin sv-parse -- --ena-vhd --check path/to/dut.vhd
cargo run --bin sv-parse -- --ena-vhd --std=19 top.sv dut.vhdl
```

The default mode accepts Verilog and SystemVerilog. Pass `--ena-vhd` to
check VHDL sources, including mixed input lists. The parser selects VHDL
by the `.vhd` or `.vhdl` extension, ignoring case. It defaults to VHDL-2008
and accepts `--std=19` for VHDL-2019. JSON output is limited to SystemVerilog.

---

## Scope

[xezim-core](../README.md) elaborates the design. Use the
[Xezim simulator](https://github.com/aionhw/xezim) to run a testbench,
check runtime output or generate waveforms. A successful parse alone
does not verify instance bindings or simulation behavior.

---

## License

MIT OR Apache-2.0 (see `../LICENSE`).
