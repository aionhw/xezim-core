# xezim-core — Development Guide for AI Coding Agents

This file is read by coding agents (Claude Code, OpenAI Codex, Cursor, Copilot) at
the start of every session. It is **operational**: what to build, how to build it,
what must never break. It covers only this repository — the sibling `xezim` repo
(bytecode interpreter + simulator) is where behavior is validated; read its
`AGENTS.md` before editing code that this library feeds. If a fact here conflicts
with the code, the code (and the test suite) is the source of truth; fix this file.

## What this is

`xezim-core` is the **shared SystemVerilog library** consumed by two binaries:
`xezim` (bytecode interpreter/simulator) and `xezim-b` (ahead-of-time native
compiler). It owns parsing, elaboration, the 4-state value model, the compiled-
artifact format, and small runtime sinks (stdout, VCD).

Two crates in one repo:

- **`xezim-core`** (this crate, `src/`, lib name `xezim_core`) — elaboration,
  values, artifact serialization, deterministic hasher, SDF, VCD/stdout sinks.
- **`sv-parser`** (subcrate at `xezim-parser/`, lib name `sv_parser`, bin
  `sv-parse`) — lexer, preprocessor, parser, strict-checks. Parse-only; no
  simulation or elaboration.

`xezim` consumes this repo as a **git dependency pinned by `rev`** — each
xezim revision names the exact core revision it was tested against, so bare
clones and release tags always build the verified pair. It is **not** a
submodule. See "Keeping xezim and xezim-core in sync" below before pushing
anything here. The simulators run **elaborated** designs, so most
wrong-result bugs live in `xezim`'s VM — a change here only helps when the
symptom is parse/elaboration/formatting.

**One version for all three crates.** `xezim-core` (`Cargo.toml`), `sv-parser`
(`xezim-parser/Cargo.toml`) and `xezim` (`../xezim/Cargo.toml`) always carry the
same `version`. A release bumps all three in step: commit and push core first,
then repin xezim to that core commit. `sv-parser` is not a separately versioned
crate; never leave it behind.

## Keeping xezim and xezim-core in sync

The same section is in `../xezim/AGENTS.md`; change both together.

- **The pin is the two `rev =` lines** in `../xezim/Cargo.toml`
  (`xezim-core` and `sv-parser`). Both name the same full 40-character core
  commit. `Cargo.lock` is git-ignored in xezim, so nothing else pins core.
- **xezim CI builds the pinned core, not core `main`.** A core change is
  untested by xezim CI, and invisible to xezim users, until the pin moves to
  it. Core's own CI runs only the core and parser tests.
- **Develop against the local checkout.** Run `../xezim/scripts/use-local-core.sh`
  once; plain `cargo build`/`cargo test` in xezim then uses this checkout
  through a git-ignored `.cargo/local-core.toml` `[patch]`, included by
  the tracked `.cargo/config.toml` compiler configuration. `cargo tree -p xezim-core`
  in xezim shows a path when the patch is active.
- **Validate the exact commit you will pin.** Commit everything here first
  (`git status` clean), then run this repo's tests (`cargo test` and
  `cargo test --manifest-path xezim-parser/Cargo.toml`) and the full xezim
  suite against it. Uncommitted core edits make the tested tree differ from
  the pinned one.
- **Push order:**
  1. Push core to `main`.
  2. In xezim, add a commit `Sync core revision` that changes only both
     `rev =` lines to the pushed core `HEAD`
     (`git -C ../xezim-core rev-parse HEAD`).
  3. Check that the pin resolves without the local patch: move
     `.cargo/local-core.toml` aside, run `cargo fetch` in xezim, put it back.
  4. Push xezim, with the commits that need the new core in the same push.
- **Never pin a core commit that is not on core's `origin/main`**
  (`git -C ../xezim-core merge-base --is-ancestor <rev> origin/main`). A
  local-only or force-pushed-away commit breaks every bare clone and CI run.
  Never rewrite pushed core history for the same reason: old xezim pins
  point into it.
- **A core push that xezim does not need yet** (docs, a core-only test)
  still gets a `Sync core revision` in the next xezim push, so the pin does
  not fall behind `main`.
- **Releases:** all three crates carry the same `version` (above). Push the
  core version bump, then pin xezim to that commit in the release push.

## Repository map

```
src/lib.rs                lib name xezim_core; hasher module (deterministic HashMap/
                          HashSet), XEZIM_BYTECODE_MAGIC + artifact (de)serialization,
                          mimalloc global allocator, parse+elaborate orchestration, re-exports
src/elaborate.rs          Elaborator: AST → flat simulation model. The repo's largest file.
                          Resolves decls, continuous assigns, always blocks, classes, params,
                          port binding; produces ElaboratedModule
src/value.rs              4-state Value (0/1/X/Z), width + signedness; ≤64-bit inline u64,
                          wider → owned packed value/XZ planes; BitsRef/BitsIter views
src/packed_value.rs       Separate packed-bit representation; current Value already
                          packs wide values into two bit planes
src/bits2.rs              2-state arbitrary-width value (Verilator-style, no X/Z mask);
                          the compute-core type for the cycle-based path
src/sdf/                  SDF parser + annotator (IEEE 1497-2001): IOPATH/INTERCONNECT delays
src/vhdl/                 VHDL (IEEE 1076-2008; 1076-2019 with --std=19, in development)
                          (foreign.rs: SV instances of VHDL entities, found and rewritten):
                          cst/ parses through rust_hdl's vhdl_lang parser, vendored and
                          patched in vhdl-lang/ (README.md lists the patches; cst/ is its
                          only user) and converts to the own AST; sema/ analyses to a typed
                          HIR (config.rs: component binding and configurations; ceval.rs:
                          static evaluation, function bodies interpreted; mixed.rs: SV
                          parameters and modules for mixed designs; generics.rs:
                          generic packages/subprograms instantiated by re-analysis with
                          bound generics; blocks and generate iterations become nested
                          architectures); lower/
                          elaborates the hierarchy and emits SV with a generated VHDL
                          kernel (elab.rs: signals, drivers and null transactions,
                          resolution, port conversion links, implicit signals, procedures
                          lowered per calling process, postponed processes, kernel;
                          leaves.rs: drivers of parts of signals by scalar leaf;
                          mixed.rs: the SystemVerilog boundary of a mixed design;
                          textio.rs: TEXTIO as GHDL reads and writes; reflect.rs:
                          VHDL-2019 STD.REFLECTION mirrors as ids into SV tables; files.rs: file
                          objects in GHDL's binary format; runtime.rs: SV support
                          code; protected types are handles with per-type variable
                          arrays); vendored
                          IEEE P1076 `std`/`ieee` package sources (libraries/, Apache-2.0)
src/vcd_sink.rs           VCD waveform dump
src/stdout_sink.rs        Locked stdout/stderr sink — feeds xezim's `-l` fd-level redirect
xezim-parser/src/lexer/   Tokenizer (scanner.rs, token.rs)
xezim-parser/src/preprocessor/  `include/`defines/`ifdef handling
xezim-parser/src/parse/   Recursive-descent parser → AST (declarations, expressions, items,
                          statements, types, helpers)
xezim-parser/src/ast/     Typed AST (decl, expr, module, stmt, types)
xezim-parser/src/diagnostics/  Diagnostic type + rendering
xezim-parser/src/strict_check.rs  Additive negative-case lint (gated by --strict)
vhdl-lang/                rust_hdl's vhdl_lang + vhdl_lang_macros 0.88 (MPL-2.0), vendored as
                          path crates: the VHDL parser. xezim's changes are marked `xezim:`
                          and listed in vhdl-lang/README.md; keep that list current
```

## Build & test

Toolchain: Rust **1.100** MSRV (`rust-version` in `Cargo.toml`), edition 2024.
CI (`test.yml`) runs core and parser tests separately; `msrv.yml` verifies
both crates. The parser is a path dependency, not a workspace member.

Native C/C++ builds use Clang and LLVM archive tools. Install `clang`,
`clang++`, `llvm-ar` and `llvm-ranlib` on `PATH`. Linux x86_64 Rust links
use Clang with the Rust toolchain's bundled LLD.

```bash
cargo build                          # debug
cargo build --release                # optimized (lto=true, codegen-units=1)
cargo test                           # core unit and integration tests
cargo test --manifest-path xezim-parser/Cargo.toml # parser unit/integration/doc tests
cargo test --manifest-path vhdl-lang/vhdl_lang/Cargo.toml --lib # vendored VHDL parser
cargo run --manifest-path xezim-parser/Cargo.toml -- --check design.sv # parse-only
cargo run --manifest-path xezim-parser/Cargo.toml -- --dump-ast design.sv # AST
cargo run --manifest-path xezim-parser/Cargo.toml -- --dump-json design.sv # JSON
```

Group integration cases under `tests/<suite>/` and register each file with
`mod <name>;` in that directory's `main.rs`. The parser follows the same
layout. Run one module with `cargo test --test hierarchy generate_scope_array_queries`.
Keep a separate executable for tests that require process isolation, such as
environment overrides and self-invocation.

Unit tests live next to code (`#[cfg(test)] mod tests` in `src/value.rs`,
`src/packed_value.rs`, `src/sdf/mod.rs`, `src/stdout_sink.rs`, `src/bits2.rs`,
`xezim-parser/src/tests.rs`). Because behavior is only observable through the
`xezim` simulator, most parser/elaborator work is validated from the `xezim`
suite (`cargo test --test <group> <name>` there) even when the fix lands here.

## Architecture

Pipeline: source → preprocessor → parse/AST (`sv-parser`) → elaboration
(`elaborate.rs`) → `ElaboratedModule` → (in `xezim`) bytecode compile → execute.
Key types: `Value`/`LogicBit` (4-state), `Bits2` (2-state), `ElaboratedModule`,
`Signal`, `ElaboratedClass`, `ElabInstance`.

| Symptom | Owner |
|---|---|
| Parse/preprocessor errors, AST shape | `xezim-parser` (lexer, preprocessor, parse/, ast/) |
| Type/width/signedness, parameters, classes, port binding, legality | `src/elaborate.rs` |
| Value arithmetic/representation, `$bits`, X/Z propagation | `src/value.rs`, `src/bits2.rs` |
| `$display`/formatting output | `src/stdout_sink.rs` |
| SDF annotation | `src/sdf/` |
| VHDL parse error / VHDL result differs from GHDL | `src/vhdl/` — diff against `ghdl -a/-e/-r --std=08` |
| VCD dumping | `src/vcd_sink.rs` |

`src/lib.rs` re-exports the surface `xezim` relies on:
`pub use sv_parser::{self, parse, lexer, preprocessor, diagnostics, ParseResult, ast};`
and `pub use value::Value;` / `pub use elaborate::{elaborate_module, ElaboratedModule};`.
Keep that surface stable — `xezim` and `xezim-b` both depend on it.

## Critical invariants — do not break these

- **Determinism is a hard requirement.** The `hasher` module
  (`crate::hasher::{HashMap, HashSet}`, fixed ahash seeds in
  `DeterministicState`) exists so iteration order is reproducible run-to-run.
  **Never** use `std::collections::HashMap/HashSet` where iteration order can
  affect observable behavior — `elaborate.rs` deliberately uses
  `crate::hasher::HashMap` everywhere a traversal could leak into output.
- **Global allocator**: mimalloc is installed here (`mimalloc-allocator` default
  feature) because Rust permits exactly ONE `#[global_allocator]` per binary and
  this is the shared lib — declaring it here covers xezim, xezim-b, and every
  test binary. **Never add another `#[global_allocator]`.** A consumer opting
  out uses `xezim-core = { path = "../xezim-core", default-features = false }`.
- **Artifact format versioning**: `XEZIM_BYTECODE_MAGIC = b"XEZIMBC\x4a"`
  (`src/lib.rs`). The last byte is the serialized-format version. When you add
  or change a serialized field in `ElaboratedModule` (or any bincode-serialized
  type), **bump the version byte** (for example, `\x40` to `\x41`) and add one line to the
  version-ladder comment above it, so stale `.xez` artifacts fail with a clear "recompile with
  current xezim" error instead of deserializing garbage.
- **Artifacts are zstd-compressed bincode 2** (serde, standard configuration).
  Default level 3 (overridable via `set_zstd_level`). The magic/version check runs before decompression.
- **Logging routing**: output goes through `log_println`/`log_eprintln`
  (`src/lib.rs`) so the caller's `-l` fd-level redirect works — it captures
  DPI/VPI C output too. Bare `println!`/`eprintln!` bypasses `--log`.
- **Wide-value storage**: `Value` keeps ≤64-bit values inline (a `u64` value/mask
  pair, no heap); wider values own packed value/XZ planes in `WidePlanes`.
  `packed_value.rs` retains a separate packed representation; do not assume
  it reduces current `Value` storage fourfold. Keep all four logic states
  identical when changing either representation.
- **`sv-parser` stays parse-only.** No simulation, no elaboration, no value
  model. Prefer a precise error/diagnostic over silently accepting garbage; the
  parser is deliberately permissive on legal-but-rare LRM forms, and
  `strict_check.rs` adds a separate second pass for negative cases (must be
  precise — a false positive rejects a valid design).

## Coding conventions

snake_case; Rust 2024 edition; MSRV 1.100 (`rust-version` in `Cargo.toml`);
clippy-clean. Modules carry `//!` doc comments. Hard fixes get explanatory
comments with **LRM § citations** (e.g. `§6.6.7`) and regression tests
referencing the same section. User-facing errors are `Result<_, String>` /
diagnostic strings; do not panic on user input. Prefer the smallest correct
change and match the surrounding style.

## Coordinating agents on GitHub

When multiple agents are working on related tasks, use GitHub issues to
coordinate across hosts. Before starting, check the issue and record which
agent owns each task. Update the issue when work is blocked or changes hands.
Link related issues and pull requests, including those in the sibling repository,
so the next agent can find dependencies and test results.

A single agent may skip this coordination.

## Workflows

**Fix a parse/elaboration bug**
1. Reproduce in the `xezim` repo: write the minimal `.sv`, confirm the wrong
   behavior (`./target/release/xezim repro.sv --no-cache`).
2. Add a failing regression test in `xezim`'s suite (`tests/<group>/<name>.rs`
   + group-root mod line) so the fix is pinned there too.
3. Fix it here in `src/elaborate.rs` or `xezim-parser`; keep it localized.
4. `cargo test` here, then run the focused test in `xezim`
   (`cargo test --test <group> <name>`), then `cargo test --no-fail-fast` and
   the two JIT smoke tests selected in `../xezim/.github/workflows/test.yml`
   there. The full JIT regression is available for manual runs.
5. Re-verify determinism (`+seed=1` twice, diff output) for anything touching
   hash/RNG order.

**Add a language feature**: parse it in `xezim-parser` → elaborate/type it in
`elaborate.rs` → (in `xezim`) execute it in `simulator.rs` → add a test there
citing the LRM § → document any new flag/env knob in the `xezim` README.

## Before you open a PR

- Regression test added (here for unit-level, in the `xezim` repo for anything
  observable through the simulator) **with an LRM § citation** in its doc
  comment.
- `cargo test` green here; the corresponding `xezim` suite green
  (`cargo test --no-fail-fast` and the two JIT smoke tests in its CI workflow).
- Serialized-format fields changed? Bump `XEZIM_BYTECODE_MAGIC`'s version byte
  and the version-ladder comment.
- Determinism preserved; no `std` hash/RNG order leaks.
- Minimal diff: no unrelated refactors, no dead code added.
- **Retiring or replacing a test?** Requirements outlive mechanisms: map every
  deleted assertion to a named successor test in the same PR ("superseded by
  X"), and if the old test checked a behavior through a mechanism being
  removed, port the assertion to the new mechanism — never delete coverage
  with the workaround it rode on. (Learned the hard way: the PURE_SV_LRM=0
  TLM-routing test was deleted with the shims; the exact requirement broke
  four days later and CI stayed green.)
- If this guide becomes wrong (paths, commands, conventions), fix it in the same PR.

## Resources

- `../xezim/AGENTS.md` — the interpreter/simulator repo this library feeds
- `../xezim/docs/building.md` ("Working on xezim-core"), `../xezim/CONTRIBUTING.md`
  (test suites), `../xezim/docs/DEBUGGING.md`
- `xezim-parser/` crate docs (`cargo doc -p sv-parser`) — lexer/parser/AST
