# xezim-core

This repository contains the elaboration and runtime libraries used by
[Xezim](https://github.com/aionhw/xezim), the [SystemVerilog parser](xezim-parser/README.md)
and the [VHDL front end](vhdl-lang/README.md). To run a simulation, follow
the [simulator build guide](https://github.com/aionhw/xezim/blob/main/docs/building.md).

## Build and test

Use Rust 1.100 or newer. Run these commands from the repository root.

```bash
cargo test --release --no-fail-fast
cargo test --release --manifest-path xezim-parser/Cargo.toml --no-fail-fast
```

The first command exercises core and the second runs the parser suite.
For a syntax check, run the standalone parser on your own sources.

```bash
cargo run --release --manifest-path xezim-parser/Cargo.toml --bin sv-parse -- design.sv
cargo run --release --manifest-path xezim-parser/Cargo.toml --bin sv-parse -- --ena-vhd --check design.vhd
```

## Working with Xezim 0.12.0

Xezim pins both `xezim-core` and `sv-parser` to the same Git revision in
its `Cargo.toml`. Use that revision to reproduce a simulator build. When
testing a local change, follow the [local checkout instructions](https://github.com/aionhw/xezim/blob/main/docs/building.md#working-on-xezim-core)
and run the [simulator regression](https://github.com/aionhw/xezim/blob/main/CONTRIBUTING.md#release-regression)
as well.

In 0.12.0, each module instance resolves a class base supplied through a
type parameter. Part-select bounds can use block parameters derived from
constant real or string expressions. A block parameter that reads simulation
time is rejected even when the value is cast to an integer. See the
[release notes](https://github.com/aionhw/xezim/blob/main/NOTES.md) for
simulator changes and upgrade instructions.
