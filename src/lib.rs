//! xezim-core: shared SystemVerilog elaboration, runtime primitives, and
//! artifact format used by both the `xezim` bytecode interpreter and the
//! `xezim-b` native compiler.

#[macro_use]
mod stdio;

// Rust permits exactly ONE `#[global_allocator]` per binary, so this lives here
// rather than in the `xezim` bin: declaring it in the shared library means the
// xezim binary, xezim-b, AND every test binary get it, whereas a declaration in
// `xezim/src/main.rs` covered only the CLI and left `cargo test` on glibc
// malloc. Measured on UVM examples: -33% to -45%; c910 memcpy -16%,
// counter-identical.
//
// Default-on but gated: a library that declares a global allocator imposes it
// on every consumer, so a downstream crate wanting its own (or the system one)
// opts out with `default-features = false`.
#[cfg(feature = "mimalloc-allocator")]
#[global_allocator]
static GLOBAL: alloc_trace::Tracing<mimalloc::MiMalloc> = alloc_trace::Tracing(mimalloc::MiMalloc);

#[cfg(feature = "mimalloc-allocator")]
unsafe extern "C" {
    fn mi_collect(force: bool);
}

/// Hand memory that was just freed back to the OS NOW. mimalloc keeps freed
/// pages resident for its purge delay (1 s by default) so that a quick
/// re-allocation finds them warm; after a phase drops a large structure (the
/// parsed AST, the elaboration-time signal map) the next phase's big fresh
/// allocations then land on top of it, and peak RSS carries both (c906
/// CoreMark: 750 MB peak without, 599 MB with). Call it at such phase
/// boundaries only — it walks every heap.
///
/// Only a large process purges. For a small one the saving is a few MB, and
/// purging splits the huge pages later allocations would have reused: the
/// axi4 AVIP ran 2.3% more cycles with it.
pub fn release_free_memory() {
    const MIN_RESIDENT_BYTES: u64 = 256 << 20;
    let resident = std::fs::read_to_string("/proc/self/statm")
        .ok()
        .and_then(|s| {
            s.split_whitespace()
                .nth(1)
                .and_then(|v| v.parse::<u64>().ok())
        })
        .map(|pages| pages * 4096)
        .unwrap_or(0);
    if resident < MIN_RESIDENT_BYTES {
        return;
    }
    #[cfg(feature = "mimalloc-allocator")]
    // SAFETY: `mi_collect` only reorganizes the allocator's own free lists
    // and is safe to call at any time from any thread.
    unsafe {
        mi_collect(true);
    }
}

/// `XEZIM_COMPILE_PHASES`: print the wall time of one elaboration pass,
/// measured from `since`, and restart the clock.
pub(crate) fn elab_phase(label: &str, since: &mut std::time::Instant) {
    oom_trace::checkpoint(label, &[]);
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *ON.get_or_init(|| std::env::var_os("XEZIM_COMPILE_PHASES").is_some()) {
        eprintln!(
            "[ELAB-PHASE] {}: {:.1}ms",
            label,
            since.elapsed().as_secs_f64() * 1000.0
        );
        *since = std::time::Instant::now();
    }
}

mod ast_intern;
pub mod alloc_trace;
pub mod oom_trace;
pub mod packed_value;
pub mod bits2;
pub mod decl_types;
pub mod elaborate;
mod body_const_params;
mod config_bind;
mod body_type_params;
mod duplicate_definitions;
mod type_uses;
mod param_override_lists;
pub mod scope_tree;
pub mod shared_names;
mod unit_subroutine_usage;
mod unit_storage;
#[cfg(test)]
mod unit_assertion_retention_tests;
#[cfg(test)]
mod unit_storage_retention_tests;
pub mod pkg_scope;
pub mod sdf;
pub mod stdout_sink;
pub mod upf;
pub mod vhdl;
pub mod value;
pub mod vcd_sink;

/// Deterministic hasher for `HashMap`/`HashSet` so iteration order is
/// reproducible across runs. Both `crate::hasher::HashMap` (default `RandomState`)
/// and `std::collections::HashMap` use OS-random seeds, which causes
/// non-deterministic iteration. For simulator correctness debugging
/// (and to make c910 memcpy reproducible at the same cycle each run),
/// we use a fixed-seeded ahash state.
pub mod hasher {
    #[derive(Clone, Debug)]
    pub struct DeterministicState(ahash::RandomState);

    impl Default for DeterministicState {
        fn default() -> Self {
            DeterministicState(ahash::RandomState::with_seeds(
                0xdead_beef_cafe_babe,
                0xfeed_face_0123_4567,
                0xbada_55_b01d_face,
                0x0123_4567_89ab_cdef,
            ))
        }
    }

    impl std::hash::BuildHasher for DeterministicState {
        type Hasher = ahash::AHasher;
        fn build_hasher(&self) -> Self::Hasher {
            <ahash::RandomState as std::hash::BuildHasher>::build_hasher(&self.0)
        }
    }

    pub type HashMap<K, V> = std::collections::HashMap<K, V, DeterministicState>;
    pub type HashSet<T> = std::collections::HashSet<T, DeterministicState>;
}

pub use elaborate::{ElaboratedModule, elaborate_module};
pub use sv_parser::{self, ParseResult, ast, diagnostics, lexer, parse, preprocessor};
pub use value::Value;

/// Magic bytes identifying a xezim compiled artifact.
/// Version byte: \x21 = \x20 + ElaboratedModule.alias_slice_groups
/// (§10.11 bit-overlay select/concat aliases, item 10); \x20 = \x1f + ContinuousAssignment.origin (source span
/// and scope of an `assign` or net declaration assignment, for code
/// coverage); \x1f = \x1e + PackageItem::Covergroup (package and
/// file-scope covergroups, §19.3), CoverBin.array_size, TransStep transitions,
/// Cross.options and CrossBin selects (§19.5-§19.6),
/// AssertionStatement.is_sequence (§16.14.3 `cover sequence`);
/// \x1e = \x1d + `local::` kept as HierarchicalIdentifier.root
/// and the parity round's parser/elaboration semantics changes (cached
/// parses from \x1d or earlier carry the old results);
/// \x1d = \x1c + AssertionStatement.label and
/// ElaboratedModule.class_decl_pkg (§21.2.1.7 `%m` scopes);
/// \x1c = \x1b + AssertionStatement.deferred (§16.4 deferred
/// assertions);
/// \x1b = \x1a + SpecifyPath terminal lists/condition/delay
/// list and ElaboratedModule.module_paths (§30.4 module paths);
/// \x1a = \x19 + ElabInstance.src_pos (time-0 process order);
/// \x13 = \x12 + ExprKind::ShallowCopy, ForeachTail.key_type,
/// ElaboratedClass.assoc_index_props, ElaboratedModule.assoc_index_widths
/// (PR #112/#24 integration);
/// \x12 = \x11 + PackageItem::Export (§26.6);
/// \x11 = \x10 + AliasDecl + ElaboratedModule.alias_pairs
/// (§10.11); \x10 = \x0f + ElaboratedClass.assoc_key_types (§6.19.6);
/// \x0f = \x0e + ModuleItem::NestedModule (§23.4);
/// \x0e = \x0d + ResolvedNetKind::ChargeStorage (§6.6.4
/// trireg); \x0d = \x0c + EventTrigger target expression (§15.5
/// runtime-select receivers);
/// \x0a = \x09 + ElaboratedModule.elab_diagnostics (warm-cache
/// diagnostic replay); \x14 = \x13 + reference-verified elaboration
/// semantics changes (untyped-param sizing through unary minus, explicit
/// signing precedence, signed genvars, tf-port implicit-name unpacked dims)
/// — cached parses/elaborations from \x13 carry the old results;
/// \x09 = \x08 + ForeverTail StatementKind variant;
/// \x19 = \x18 + SpecifyBlock.timing_checks and
/// ElaboratedModule.timing_checks (§31 timing checks);
/// \x18 = \x17 + DataType::Interface type_args (virtual-interface
/// parameterization, §25.9); \x17 = \x16 + elab interconnect_nets set (§6.6.8);
/// \x08 = \x07 + genblk branch labels + elab implicit_nets set;
/// \x07 = \x06 + Value is_fill field (§5.7.1 unbased-unsized);
/// \x06 = \x05 + serialized source_files/src_file_of_module
/// (cache-hit file:line diagnostics); \x05 = \x04 + const-NBA and branch fusion opcodes; \x04 = \x03 encoding + fused load-select opcodes
/// (LoadSignalRange/LoadSignalBit) in cached bytecode; \x03 =
/// zstd-compressed varint bincode body (\x02 = uncompressed varint,
/// \x01 = uncompressed fixint).
/// \x21 = \x20 + chained TypeName scopes and per-scope type arguments.
/// \x22 = \x21 + ClassExtends.scopes, and package type names declared in
/// more than one place renamed to `pkg::name` (§26.3).
/// \x23 = \x22 + dynamic-outer associative class property dimensions (§7.4.5).
/// \x24 = \x23 + constant selects in bind target paths (§23.11).
/// \x25 = \x24 + resolved instance binds and bind declaration generate scope (§23.11),
/// and class queue declaration kinds (§7.10).
/// \\x26 = \\x25 + compilation-unit net declarations in the serialized AST (§6.7).
/// \\x27 = \\x26 + assertion clocking event lists (§16.5 / §9.4.2).
/// \x28 = \x27 + hierarchical interface-port aliases (§25.3 / §23.8).
/// \x29 = \x28 + retained specify-parameter declaration kind (§6.20.5).
/// \x2a = \x29 + constructor argument forwarding flags (IEEE 1800-2023 §8.17).
/// \x2b = \x2a + bincode 2 encoding (the standard configuration).
/// \x2c = \x2b + class members with a dynamic outer dimension over unpacked tails (§7.4.5).
/// \x2d = \x2c + the fall delay of a UDP instance (§28.16, §29.3).
/// \x2e = \x2d + associative arrays whose elements are collections (§7.8).
/// \x2f = \x2e + the row dimensions of those arrays (§7.8, §7.10).
/// \x30 = \x2f + the row dimensions of such class members (§7.8).
/// \x31 = \x30 + the `iff` guard of a covergroup bin (§19.5).
/// \x32 = \x31 + the net kind of a package net (§26.2) and the `with` filter of
/// a covergroup bin (§19.5.1.1).
/// \x33 = \x32 + ElaboratedClass.assoc_key_decl_types (§8.25).
/// \x34 = \x33 + ElaboratedModule.coll_shapes and
/// ElaboratedClass.prop_coll_shapes (§7.4.5).
/// \x35 = \x34 − ElaboratedModule.{assoc_row_dims, assoc_coll_elems,
/// assoc_inner_string_keys} and ElaboratedClass.{assoc_coll_properties,
/// assoc_row_property_dims}, superseded by the collection shapes.
/// \x36 = string keys in element names escaped (`value::encode_name_key`).
/// \x37 = \x36 + ExprKind::TypedPattern, the type of `T'{...}` (§10.9), and
/// ElaboratedModule.param_decl_types.
/// \x38 = \x37 + shared callable bodies and interned hierarchical signal names.
/// \x39 = \x38 + whether the formal of an ElaboratedModule.input_port_actuals
/// entry is 2-state (§23.3.3).
/// \x3a = \x39 + the formal's path, not its instance's, in
/// ElaboratedModule.input_port_actuals.
/// \x3b = \x3a + the direct-nesting flags and implicit names of generate
/// constructs.
/// \x3c = \x3b + the full path of a `disable` target (§9.6.2).
/// \x3d = \x3c + clocking skew edges (§14.3).
/// \x3e = \x3d + per-driver primitive fall delays (§28.16); old elaborations
/// kept only the last primitive's delay on the shared net and lost its owner.
/// ContinuousAssignment::gate_delay_fall keeps this metadata separate from
/// the ordinary transition fields used by legacy primitive and net delays.
/// \x3f = \x3e + assignment target bits/vector shape and declared vector nets (§10.3.3).
/// \x40 = \x3f + corrected constant real math and signature parameter types (§11.2.1, §6.20.2).
/// \x41 = \x40 + constant operand contexts, typed function storage and unit parameter scope (§11.8.2, §13.4.1, §3.12.1).
/// \x42 = \x41 + a child module's paths into its own generate blocks take the instance prefix (§23.9, §27.5).
///         Also covers typed constant-expression results, typed assignment-pattern keys, package typedef
///         ranges and instance-qualified class specialization arguments (§11.8.1, §10.9.1, §26.3, §8.25).
/// \x43 = \x42 + an unpacked struct in a generate block stored member by member, class static functions
///         folded in parameter initializers, and the declared type of named packed array ports
///         (§7.2, §13.8, §7.4.1).
/// \x44 = \x43 + compilation-unit variables and nets only in the definitions that name them (§3.12.1, §6.7).
/// \x45 = \x44 + procedural parameter declarations, corrected parameter overlays,
///         alias/port resolution and separate zero-rise gate/net delays.
/// \x46 = \x45 + parameter declaration ownership for waveform scopes (§26.3, §21.7.2.3).
/// \x47 = \x46 + compilation-unit DPI imports and constants only in the definitions that name them
///         (§3.12.1, §35.5.4), each compilation-unit variable and net declared once in the hierarchy
///         root, and declared types shared per declaration.
/// \x48 = \x47 + a formal written with neither a data type nor a direction takes the previous
///         formal's type (§13.5).
/// \x49 = \x48 + package members left unrooted in continuous assignments that write another
///         scope (§26.3), member signals for each element of a multi-dimensional unpacked-struct
///         array (§7.4.2), and `binsof()` of a hierarchical cross item (§19.6.1).
/// \x4a = \x49 + fill operands of real operators folded at one bit (§5.7.1), stream operands
///         keeping their `with [ array_range ]` (§11.4.14.4), per-driver delay stages and
///         declaration-initializer drivers of user-defined nettype nets (§10.3.3, §6.6.7), and
///         nettype input ports kept apart from non-nettype actuals (§23.3.3).
/// \x4b = \x4a + unsized signed decimal numbers sized by their magnitude and a sign bit in
///         parameters, constant expressions and cached literals (§5.7.1).
/// \x4c = \x4b + package parameters qualified in the data types of package subroutines and
///         classes (§26.3), an instance's `[N]` sized by its module's uncontested import
///         (§7.4.2), nested classes named through a specialized host by their renamed spelling
///         (§8.23), class-local typedef property widths (§6.18) and package sequences and
///         properties under `pkg::name` keys (§16.8, §26.3).
/// \x4d = \x4c + real initializers of 64-bit integral variables and typed package parameters
///         held as integers (§6.12.1), and time literals and delays scaled to the unit,
///         precision and tick by exact powers of ten (§5.8, §3.14.1).
/// \x4e = \x4d + assignment pattern type keys bound at every array dimension in
///         continuous assignments, nettype drivers and parameter values (§10.9.1, §10.9.2).
/// \x4f = \x4e + a named assignment pattern key carries its lexically bound type name, real and
///         realtime type keys are one type (§10.9.1, §26.3, §6.12), and aliased nets of a
///         user-defined nettype resolve as one net (§10.11, §6.6.7).
///         Also typedefs of real classified as real, UDP instance delays in the holding
///         module's time unit, the declared types of packed-array and structure ports, and
///         the default actual arguments of named sequences and properties kept in the
///         elaborated design (§6.18, §3.14.2, §7.4.1, §16.8, §16.12).
/// Driver contributions, net-cell resolution, delayed structures, interface-array
/// bounds, sampled input nets and fill-literal state are preserved in this format.
/// \x56 retains sampled input-formal identities through simulator aliasing (§16.5.1).
// §10.9.1: continuous packed array defaults retain their element type.
/// \x58 = \x57 + a macro chain inside a `" ... `" region expanded to the end (§22.5.1), each
///         generate copy's clocking block registered under the copy's name with its clockvar
///         signals, and an instance's block named from inside the instance (§14.3, §27.4), and
///         `[N]` sized by an imported parameter next to another package's type N (§26.3).
/// \x59 = \x58 + cycle delay operands that open with a clocking event, a concatenation, a
///         literal, an escaped name or first_match (§16.13.1, A.2.10); packed user-defined port
///         types of subroutine bodies and escaped port names after a type (§13.4, §5.6.1), enum
///         labels and imported names kept out of the implicit nets of port actuals (§6.19,
///         §6.10, §26.3), a gated_clk_cell elaborated from its body unless it is a plain
///         pass-through (§23.3.2), connection widths of ranges after an index (§7.4.3) and
///         prefixed parameter bounds of unpacked port slices folded (§7.4.6); type parameter
///         overrides resolved with the instantiating instance's typedefs, block-local type
///         parameters with packed dimensions, package array elements in generate conditions
///         below the top, class typedefs through specializations, 2-state struct initial values,
///         statement-local dimensions folded per instance and library-file macros kept across
///         library files (§6.20.3, §7.4.1, §26.3, §8.25.1, §7.2.1, §20.6.2, §22.5.1); compact
///         tokens, nested bind targets elaborated per newly bound scope and instance function and
///         task bodies shared until used (§23.11, §13.4); literal input actuals converted to the
///         formal's type, 2-state port formals, formals kept for X/Z-, real- and pull-sensitive
///         actuals, package constant actual widths and the scoped `$stime` read (§23.3.3.8,
///         §6.11.2, §6.6.5, §20.3.2), fixed-array declaration initializers and continuous
///         assignments of unpacked concatenations (§6.8, §10.3, §10.10), and time reads and time
///         literals of continuous assignments in the declaring module's unit (§3.14.2.3, §5.8).
/// \x69 retains scoped runtime driver delays, shortreal metadata and full packed memory widths.
/// \x6A records the packed shape of the top module's ANSI ports (§7.4.1, §7.2) and keeps a
///         shortreal input formal's own storage for a real actual (§6.12, §23.3.3.8).
/// \x6B expands whole continuous copies of fixed unpacked struct arrays into member assignments
///         (§7.6, §10.3), evaluates case inside ranges in constant functions (§11.4.13, §13.4.3),
///         assigns matching continuous pattern defaults whole (§10.9.2), keeps an input formal's
///         own storage for an actual of the other signedness, element and member actuals included
///         (§23.3.3.7, §11.8.1), and registers an inlined instance's per-element packed-struct
///         layouts and packed-struct nets (§7.2, §7.4.2).
/// \x6C registers a generate block's nettype nets with their declaration assignments as drivers,
///         keeps a nettype declaration's delay (§6.6.7, §10.3.1, §10.3.3, §27.2), declares a
///         variable for a nettype name the module's own type hides (§26.5) and lowers tolerance
///         range bounds to `$__xz_tolerance` (§11.4.13).
/// \x6D preserves driver transitions for unpacked arrays, unit constant precedence, and
///         the widths and visibility of scoped package constants (§10.3.3, §26.3).
/// \x6E stores sparse SVA metadata (#721): `sequences` holds only bodyless sequence/property and
///         checker names (declarations with bodies live in `property_decls`), and
///         `property_params` omits portless declarations.
/// \x6F boxes rare `ContinuousAssignment` origin and multi-delay metadata (#721) and encodes
///         `HierarchicalIdentifier::root` as `HierRoot`.
/// \x70 compact `Span` (`u32`, `u32`), compact AST caches, and streaming pending-body
///         serialization merged with upstream driver-transition and scope fixes (#721).
/// \x71 retains edge and condition metadata on module paths for SDF matching.
/// \x72 drops elaboration-only `decl_sites` from compiled artifacts (#721).
/// \x73 stores compact `SignalValue` and `ContinuousAssignment::PlainLink` encodings (#721).
/// \x74 preserves the bound expressions of parameter-sized static class arrays (§8.25).
/// \x75 retains bounded class queue declarations (§7.10, §8.25).
/// \x76 retains a design definition's default net type (§22.8).
/// \x77 retains primitive drive strengths and distinguishes supply and unresolved nets.
/// \x78 records member signals for bounded unpacked structure-array input and output ports
///         (§7.2.2, §7.4.2, §7.6, §23.2.2.3, §23.3.3.2–§23.3.3.3, §23.3.3.5).
/// \x79 retains Chapter 6 forward-typedef kinds, explicit `#()` spec flags, UDN resolver scopes,
///         `interconnect` per-element types, and adds `wildcard_assoc_arrays`,
///         `assoc_key_struct_types` and their class counterparts, `CollShape::queue_bounds`,
///         `TypeQueryDims::is_string`, mixed fixed and dynamic array shapes and bulk array-copy
///         continuous assignments (§7.4–§7.11, aionhw/xezim#1661–#1664).
/// \x7d (merged #1638) additionally groups sequence repetitions, `?:`, `->` and `<->` by
///         A.2.10 and keeps `dist` sequence operands as `inside` (§16.9.2, §16.14.2,
///         aionhw/xezim#1692); rounds `shortreal` parameter values to binary32 and resolves an
///         instance's bare type names outside the instantiating module's types (§6.12, §6.20.2,
///         §23.2, aionhw/xezim#1687); invalidates elaborated constants affected by integral powers
///         (negative and wide exponents, base-typed results), typedef-typed parameters and the
///         signedness of struct-parameter member constants (§6.20.2, §7.2.1, §11.4.3, §11.8.1,
///         aionhw/xezim#1725); drops the `Void` placeholder of a forward class declaration from
///         the type tables (§6.18, aionhw/xezim#1722); keeps the adopted `-v`/`-y` library files
///         and their texts in the elaborated design (§37.17, aionhw/xezim#1723); scales time
///         literals and time reads in every statement and expression of package, compilation-unit
///         and class subroutines (§3.14.2.3, §5.8, §8, §9, aionhw/xezim#1689); splits a whole-array
///         copy that drives a resolved nettype array into one driver per element (§6.6.7, §7.6,
///         aionhw/xezim#1655); and keeps the generate scope of a final procedure with a path
///         through a procedure's block label in a generate block (§9.2.3, §9.3.4, §27.6,
///         aionhw/xezim#1651); sizes a type named through a class specialization with the
///         design's constants and the naming instance's parameters as its arguments (§6.20.2,
///         §8.25, §23.10, aionhw/xezim#1755, aionhw/xezim#1769), a class typedef that names
///         another typedef of the class as that typedef (§6.18, aionhw/xezim#1768), and a
///         typedef and class property named through a specialization as that specialization's
///         typedef
///         (§6.18, §8.25, aionhw/xezim#1770); drops an escaped line end in a string literal and
///         keeps the later lines of a continued string out of macro expansion (§5.9, §22.5.1,
///         aionhw/xezim#1741), gives `` `__LINE__ `` on a joined line its own line (§22.13), and
///         keeps plaintext `pragma protect begin`/`end` regions and comma-separated
///         `begin_protected`/`end_protected` keywords (§34.2, §34.3, aionhw/xezim#1742);
///         qualifies the colliding package type names of definitions adopted from `-y`/`-v`
///         library files, under their file's unit-scope imports (§3.12.1, §26.3, #325,
///         aionhw/xezim#1779), and accepts a plain value assigned to a whole packed enum array
///         (§7.4.1, §6.19.3, aionhw/xezim#1775).
/// \x7e SV-2023 §22.6 parenthesized boolean `ifdef/`ifndef/`elsif expressions (#1758),
///         §25.5.4 modport omitted-member rejection (#1759), §23.2.2.1 non-ANSI shared-net
///         inout ports (core#316), §26.3 $unit enum vs sibling wildcard import (core#318),
///         IEEE 1801 UPF unknown supply $error / supply sets / root-dot isolation / leaf
///         retention exemption (core#326–#329), IEEE 1497 SDF backslash unescaping under
///         (DIVIDER .) (core#330), `ElaboratedModule::interface_param_default_exprs` for
///         dependent virtual-interface parameter defaults (§6.20.2, §25.9, #1767), Ch9
///         parser/elaboration checks (#1716), and constant functions returning unpacked/2D-packed
///         array typedefs (§13.4.3, §6.20.2, core#336).
/// \x7f declares a packed struct or vector named through a class specialization as the type that
///         specialization defines, in a module, instance, package, typedef, class property and
///         port, its arguments read in the naming scope, sizes `$bits` of such a type in a
///         constant expression under the specialization, and sizes an instance variable or
///         non-ANSI port named through a class its own module declares by that class (§6.18,
///         §7.2.1, §7.4.1, §8.25, §20.6.2, §23.2.2.3, §23.10, §26.3); leaves `$bits` of a module
///         type parameter bound to a class to the run time (§20.6.2, §11.4.14.1); shapes an
///         element of a multidimensional packed enum array by the enum's base type (§7.4.1,
///         §6.19); fills a forward typedef from a library file's typedef under that file's
///         compilation unit and imports (§6.18, §3.12.1, §26.3); and records the full shape of a
///         multi-dimensional static class array, parameter-sized ones included (§7.4.5, §8.9,
///         §8.25).
///         v0x80: multi-dimensional unpacked-array element bit/part selects, formals, casts and
///         whole-array parameter seeds in constant functions (§13.4.3, §6.20.2, #336) and UPF
///         retention force/release during power-down (IEEE 1801 §5.4, #337).
///         v0x81: Chapter 6 data types/enums/strings/events/typedefs/UDNs/interconnect (PR #305),
///         Chapter 8 inheritance/default ctors/visibility/virtual overrides/interface classes
///         (PR #324) and std::weak_reference#(T) (PR #339).
///         v0x82: register typedef-of-string variables/params (#1826), generate-block strings
///         (#1831), and string ports (#1832) in string_signals.
///         v0x83: a real interface parameter's default recorded as a real, its default expression
///         converted to real (§6.20.2, §25.9, aionhw/xezim#1843); a type named through a class
///         specialization spelled as written in an `extends` argument, and a textual class-scoped
///         type reference looked up as the type it stands for (§8.25, §8.25.1, aionhw/xezim#1844);
///         an unpacked-array localparam's packed whole kept out of an instance's parameters after
///         the parameter fixpoint (§6.20.2, §27, #336).
///         v0x84: serialize optional `source_texts`/`source_line_maps` (#1838), lower DPI
///         unpacked-array typedef formals/members in declaring scope (#1852), and fix signed/cast
///         const eval (#1798-#1800).
///         v0x85: `$sva_not` property negation (#1868), `$unit` DPI typedef/export disambiguation
///         (#1858), top-level 2-state ports (#1880), unpacked-struct conditional CA/nettype
///         lowering (#1861), and packed-struct const-fn casts (core #341).
///         v0x86: constant-function calls under a select, member selects of a call, nested
///         struct-member reads and writes in a constant function, and a part-select of a
///         parameter bounding a dimension fold at elaboration (§7.2.1, §11.5.1, §13.4.3, #341).
///         v0x87: ElaboratedModule.net_types — the declared §6.6.2 built-in net type of every
///         net, added to enforce the §10.11 net-alias type-compatibility rule.
///         v0x88: instance-array port actuals split per element through typedef'd packed and
///         unpacked shapes, and non-ANSI port lists take their declared widths (§7.4, §23.2.2.1,
///         §23.3.2, §23.3.3.5, #1940).
///         v0x89: procedural block parameter dimensions, checker event actuals,
///         first_match items, unpacked struct imports and non-ANSI output initializers.
///         v0x8a: generated local dimensions and patterns, constant-function array returns,
///         and instance arrays with dimensions inherited from a typedef.
///         v0x8b: scoped constant calls, member widths, implicit generate connections,
///         and element part-select folding (§7.4.6, §13.4.3, §20.6.2, §23.9).
///         v0x8c: wildcard extern headers preserve declared parameters and port expressions,
///         and package or unit typedefs fold constants at their declared width (§6.20.2, §23.5).
///         v0x8d: packed-struct constant-function patterns and instance clockvar names
///         keep their declaration context (§10.9.2, §13.4.3, §14.3).
///         v0x8e: a clocking event inside a sequence (`a ##1 @(posedge c2) b`) is kept as an
///         `SvaClocked` operand instead of being dropped (§16.13.1).
///         v0x8f: `$global_clock` in an event expression resolves to the event of the
///         design element's global clocking (§14.14).
///         v0x90: preserve nettype element drivers, typed patterns and structured-process checks.
///         v0x91: retain structural timing options for user-written artifacts.
///         v0x92: sequences and properties declared in a clocking block are kept as
///         `cb::name`, clocked by the block's event (§14.3, §16.14.6).
///         v0x93: a free checker variable (`rand` in a checker) starts with a
///         random value unless initialized (§17.7, §17.7.2).
///         v0x94: sampled value functions retain global clocking and edge kind.
///         v0x95: hierarchical identifiers retain design-scope let bindings.
///         v0x96: dist default weights (§18.5.3).
///         v0x97: resistive MOS pull strength and generated UPF targets.
///         v0x98: stage strength-marked concatenation drivers once.
///         v0x99: preserve elaborated port shapes, driver stages, type scopes, and delays.
///         v0x9a: retain nested bit-concatenation widths and randomize typed checker variables.
///         v0x9b: nested interfaces inside modules (§23.4, §25.3), resistive bidirectional
///         switches (§28.8), exported/`extern forkjoin` interface tasks (§25.7, §25.7.4),
///         and UPF array power-down updates.
///         v0x9c: boxed expression payloads and corrected constant evaluation.
///         v0x9f: trireg charge decay and compact UDP definition tables.
///         v0xa0: retain the clocking argument of future sampled value functions (§16.9.4).
///         v0x9c: class parameter/localparam declared types (`param_types`, §6.19).
///         v0xa5: preserve scope resolution on path segments and member access (§8.23).
///         v0xa6: specify path pulse limits and styles (§30.7).
///         v0xa7: chained predicates and nested program initials (§12.6, §24.3).
///         v0xa8: block-level package imports (§26.3) as statements.
///         v0xa9: elaboration system tasks (§20.11) as module items and in the model.
///         v0xaa: instance scopes of resolved net drivers (§21.7.4).
///         v0xab: per-module delay modes (Annex E).
///         v0xac: randsequence interleaving and recursion limit (§18.17).
///         v0xad: retain scopes per resolved net and driver.
///         v0xae: shared specify data and explicit zero-delay stages.
///         v0xaf: persist external type bindings for function return defaults.
///         v0xb0: persist associative index state domains.
///         v0xb1: retain disable soft constraints.
///         v0xb2: keep gate instance ranges.
///         v0xb3: retain coverage bin set expressions.
///         v0xb5: charge-aware switch drivers.
///         v0xb4: signal of a clocking block's output edge skews (§14.4).
///         v0xb6: typed SVA formal types (§16.8.1).
///         v0xb7: cross body functions and cross set expressions (§19.6.1.3/§19.6.1.4).
///         v0xb9: parameter bindings for interface class multi-extends / implements.
///         v0xb9: ElaboratedClass::span for class diagnostic locations.
pub const XEZIM_BYTECODE_MAGIC: &[u8; 8] = b"XEZIMBC\xb9";
// Distinguish mixed-language artifacts without changing the SV format.
// Keep the seven-byte prefix recognized by the CLI artifact detector.
const VHDL_MAGIC: &[u8; 8] = b"XEZIMBC\xfc";

fn artifact_magic() -> &'static [u8; 8] {
    if vhdl::configured() { VHDL_MAGIC } else { XEZIM_BYTECODE_MAGIC }
}

fn valid_magic(magic: &[u8]) -> Result<bool, String> {
    if magic == VHDL_MAGIC && !vhdl::enabled() {
        return Err("VHDL artifact requires --ena-vhd".into());
    }
    Ok(magic == XEZIM_BYTECODE_MAGIC || magic == VHDL_MAGIC)
}


/// Name of the synthetic root that instantiates every top of a multi-top
/// design (§23.3.3), each instance named after its module. It is not part of
/// the user's hierarchy: printed paths start at the top below it.
pub const MULTI_TOP_WRAPPER: &str = "__xezim_multi_top";

/// zstd compression level used for `.xez` artifacts. Level 3 is zstd's own
/// default — strong compression at high throughput. Empirically shrinks
/// the elaborated-bincode stream ~27×, which more than pays for the
/// compute via reduced disk I/O.
///
/// Can be overridden at runtime via `set_zstd_level()`. Default is 3.
const XEZIM_ZSTD_LEVEL_DEFAULT: i32 = 3;

/// Thread-local compression level setting. Defaults to XEZIM_ZSTD_LEVEL_DEFAULT.
/// Use `set_zstd_level()` to change it before calling `write_compiled`.
static ZSTD_LEVEL: std::sync::OnceLock<std::sync::RwLock<i32>> = std::sync::OnceLock::new();

/// Flag to enable compression statistics output. When enabled, `write_compiled`
/// and `read_compiled` will print statistics about compression ratios.
static COMPRESSION_STATS: std::sync::OnceLock<std::sync::atomic::AtomicBool> =
    std::sync::OnceLock::new();

/// Set the zstd compression level (1-22). Must be called before `write_compiled`.
/// Higher levels = better compression but slower. Level 3 is the default.
/// `--artifact-compression none`: write `-o` artifacts as raw bincode (no
/// zstd). The read side sniffs the zstd frame magic after the XEZIM header,
/// so both kinds load transparently.
static ARTIFACT_UNCOMPRESSED: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

pub fn set_artifact_uncompressed(on: bool) {
    ARTIFACT_UNCOMPRESSED.store(on, std::sync::atomic::Ordering::Relaxed);
}

pub fn artifact_uncompressed() -> bool {
    ARTIFACT_UNCOMPRESSED.load(std::sync::atomic::Ordering::Relaxed)
}

pub fn set_zstd_level(level: i32) {
    let cell = ZSTD_LEVEL.get_or_init(|| std::sync::RwLock::new(XEZIM_ZSTD_LEVEL_DEFAULT));
    if let Ok(mut guard) = cell.write() {
        *guard = level.clamp(1, 22);
    }
}

/// Get the current zstd compression level.
pub fn get_zstd_level() -> i32 {
    ZSTD_LEVEL
        .get_or_init(|| std::sync::RwLock::new(XEZIM_ZSTD_LEVEL_DEFAULT))
        .read()
        .map(|g| *g)
        .unwrap_or(XEZIM_ZSTD_LEVEL_DEFAULT)
}

/// Enable or disable compression statistics output.
pub fn set_compression_stats(enabled: bool) {
    let cell = COMPRESSION_STATS.get_or_init(|| std::sync::atomic::AtomicBool::new(false));
    cell.store(enabled, std::sync::atomic::Ordering::Relaxed);
}

/// Check if compression statistics are enabled.
fn compression_stats_enabled() -> bool {
    COMPRESSION_STATS
        .get()
        .map(|c| c.load(std::sync::atomic::Ordering::Relaxed))
        .unwrap_or(false)
}

/// Bincode configuration for xezim compiled artifacts and caches: the
/// bincode 2 standard configuration (little-endian, variable-length
/// integers, no limit). Variable-int encoding shrinks length tags, enum
/// discriminants, and small integers. The single source of truth for every
/// writer and reader, in this crate and in xezim.
pub fn xez_bincode_config() -> impl bincode::config::Config + Copy {
    bincode::config::standard()
}

/// Maximum decoded artifact/checkpoint size, independent of compressed size.
pub const XEZIM_DECODE_LIMIT: usize = if usize::BITS >= 64 {
    (64_u64 << 30) as usize
} else {
    1_usize << 30
};

/// Bound decoders while retaining the encoding used by `xez_bincode_config`.
pub fn xez_bincode_decode_config() -> impl bincode::config::Config + Copy {
    bincode::config::standard().with_limit::<XEZIM_DECODE_LIMIT>()
}

/// Above the largest window written by the supported compression levels.
pub const XEZIM_ZSTD_WINDOW_LOG_MAX: u32 = 28;

fn artifact_version_error(file_magic: &[u8; 8]) -> Option<String> {
    if file_magic[..7] == XEZIM_BYTECODE_MAGIC[..7] && file_magic[7] != XEZIM_BYTECODE_MAGIC[7] {
        Some(format!(
            "incompatible xezim artifact version (file v{}, expected v{}); recompile with current xezim",
            file_magic[7], XEZIM_BYTECODE_MAGIC[7]
        ))
    } else {
        None
    }
}

/// Serialize a compiled ElaboratedModule to a file. Streams bincode through
/// a zstd encoder into the file; never holds the full serialized blob in
/// memory, and writes ~27× less to disk than the raw bincode stream.
///
/// Uses the compression level set via `set_zstd_level()` (default: 3).
/// If compression statistics are enabled via `set_compression_stats(true)`,
/// prints the compression ratio after writing.
pub fn write_compiled(elab: &elaborate::ElaboratedModule, path: &str) -> Result<(), String> {
    let _oom_trace = oom_trace::session();
    let _oom_write = oom_trace::scope("write compiled artifact", path, "", "");
    oom_trace::model("write.artifact.begin", elab, None);
    use std::io::Write;

    let result = if artifact_uncompressed() {
        let f = std::fs::File::create(path).map_err(|e| format!("create '{}': {}", path, e))?;
        let mut w = std::io::BufWriter::with_capacity(1 << 20, f);
        w.write_all(artifact_magic())
            .map_err(|e| format!("write '{}': {}", path, e))?;
        bincode::serde::encode_into_std_write(elab, &mut w, xez_bincode_config())
            .map_err(|e| format!("serialize: {}", e))?;
        w.flush().map_err(|e| format!("flush '{}': {}", path, e))
    } else {
        let level = get_zstd_level();
        let stats_enabled = compression_stats_enabled();

        let f = std::fs::File::create(path).map_err(|e| format!("create '{}': {}", path, e))?;
        let mut w = std::io::BufWriter::with_capacity(1 << 20, f);
        w.write_all(artifact_magic())
            .map_err(|e| format!("write '{}': {}", path, e))?;

        // Create a wrapper to count bytes written
        let enc = zstd::stream::Encoder::new(w, level).map_err(|e| format!("zstd init: {}", e))?;

        // We need to measure uncompressed size for statistics
        // Unfortunately zstd::Encoder doesn't expose this directly, so we'll
        // serialize to a separate buffer first to measure, then compress
        if stats_enabled {
            // First, serialize to measure uncompressed size
            let mut uncompressed = Vec::new();
            bincode::serde::encode_into_std_write(elab, &mut uncompressed, xez_bincode_config())
                .map_err(|e| format!("serialize: {}", e))?;
            let uncompressed_size = uncompressed.len();

            // Now compress and write
            let f2 =
                std::fs::File::create(path).map_err(|e| format!("create '{}': {}", path, e))?;
            let mut w2 = std::io::BufWriter::with_capacity(1 << 20, f2);
            w2.write_all(artifact_magic())
                .map_err(|e| format!("write '{}': {}", path, e))?;
            let mut enc2 =
                zstd::stream::Encoder::new(w2, level).map_err(|e| format!("zstd init: {}", e))?;
            enc2.write_all(&uncompressed)
                .map_err(|e| format!("zstd write: {}", e))?;
            let mut w2 = enc2.finish().map_err(|e| format!("zstd finish: {}", e))?;
            w2.flush().map_err(|e| format!("flush '{}': {}", path, e))?;

            // Get compressed size
            let compressed_size = std::fs::metadata(path).map(|m| m.len()).unwrap_or(0);

            let ratio = if uncompressed_size > 0 {
                compressed_size as f64 / uncompressed_size as f64
            } else {
                1.0
            };

            eprintln!(
                "[CACHE][COMPRESS] {}: {} bytes -> {} bytes ({:.2}× ratio, level {})",
                path,
                uncompressed_size,
                compressed_size,
                1.0 / ratio,
                level
            );

            Ok(())
        } else {
            // Standard path without statistics. bincode writes field by field;
            // batch those writes before they reach the compressor.
            let mut buffered = std::io::BufWriter::with_capacity(1 << 20, enc);
            bincode::serde::encode_into_std_write(elab, &mut buffered, xez_bincode_config())
                .map_err(|e| format!("serialize: {}", e))?;
            let enc = buffered
                .into_inner()
                .map_err(|e| format!("flush '{}': {}", path, e))?;
            let mut w = enc.finish().map_err(|e| format!("zstd finish: {}", e))?;
            w.flush().map_err(|e| format!("flush '{}': {}", path, e))
        }
    };
    if result.is_ok() && oom_trace::enabled() {
        let artifact_bytes = std::fs::metadata(path).map(|m| m.len() as usize).unwrap_or(0);
        oom_trace::checkpoint("write.artifact.done", &[("artifact_bytes", artifact_bytes)]);
    }
    result
}

/// Read a compiled artifact from a file. Returns Ok(Some(elab)) if the file is
/// a valid artifact, Ok(None) if it lacks the magic header, Err on I/O,
/// version-mismatch, or deserialization failure.
///
/// If compression statistics are enabled via `set_compression_stats(true)`,
/// prints the file size and decompression info.
pub fn read_compiled(path: &str) -> Result<Option<elaborate::ElaboratedModule>, String> {
    let _oom_trace = oom_trace::session();
    let _oom_read = oom_trace::scope("read compiled artifact", path, "", "");
    let _name_registry = shared_names::registry_scope();
    use std::io::Read;

    let stats_enabled = compression_stats_enabled();

    if stats_enabled {
        let file_size = std::fs::metadata(path).map(|m| m.len()).unwrap_or(0);
        eprintln!(
            "[CACHE][COMPRESS] reading {}: {} bytes (compressed)",
            path, file_size
        );
    }

    let f = std::fs::File::open(path).map_err(|e| format!("read '{}': {}", path, e))?;
    let mut r = std::io::BufReader::with_capacity(1 << 20, f);
    let mut magic = [0u8; 8];
    if r.read_exact(&mut magic).is_err() {
        return Ok(None);
    }
    if !valid_magic(&magic)? {
        if let Some(err) = artifact_version_error(&magic) {
            return Err(err);
        }
        return Ok(None);
    }
    // Sniff: a zstd frame starts 28 B5 2F FD; an uncompressed artifact's
    // first payload bytes are a bincode string length (low bytes small), so
    // the two cannot collide. Chain the peeked bytes back in front.
    let mut head = [0u8; 4];
    let got = r
        .read(&mut head)
        .map_err(|e| format!("read '{}': {}", path, e))?;
    let chained = std::io::Read::chain(std::io::Cursor::new(head[..got].to_vec()), r);
    // bincode pulls every field through `read_exact`; buffer the decoder's
    // output so those are memory copies, not one decompression call each.
    let elab = if got == 4 && head == [0x28, 0xB5, 0x2F, 0xFD] {
        let mut dec =
            zstd::stream::Decoder::new(chained).map_err(|e| format!("zstd init: {}", e))?;
        dec.window_log_max(XEZIM_ZSTD_WINDOW_LOG_MAX)
            .map_err(|e| format!("zstd window: {e}"))?;
        bincode::serde::decode_from_std_read(
            &mut std::io::BufReader::with_capacity(1 << 20, dec.take(XEZIM_DECODE_LIMIT as u64)),
            xez_bincode_decode_config(),
        )
        .map_err(|e| format!("deserialize: {}", e))?
    } else {
        bincode::serde::decode_from_std_read(
            &mut std::io::BufReader::with_capacity(
                1 << 16,
                chained.take(XEZIM_DECODE_LIMIT as u64),
            ),
            xez_bincode_decode_config(),
        )
        .map_err(|e| format!("deserialize: {}", e))?
    };
    Ok(Some(elab))
}

/// Like `read_compiled` but reads from an in-memory slice (e.g. an embedded
/// `include_bytes!()` payload in a binary produced by `--emit-native`).
pub fn read_compiled_bytes(bytes: &[u8]) -> Result<elaborate::ElaboratedModule, String> {
    let _name_registry = shared_names::registry_scope();
    if bytes.len() < 8 {
        return Err("xezim artifact: payload shorter than magic header".to_string());
    }
    let (magic, body) = bytes.split_at(8);
    if !valid_magic(magic)? {
        let mut m = [0u8; 8];
        m.copy_from_slice(magic);
        if let Some(err) = artifact_version_error(&m) {
            return Err(err);
        }
        return Err("xezim artifact: missing magic header".to_string());
    }
    // Same compressed/uncompressed sniff as `read_compiled`.
    if body.len() >= 4 && body[..4] == [0x28, 0xB5, 0x2F, 0xFD] {
        use std::io::Read as _;
        let mut dec = zstd::stream::Decoder::new(body).map_err(|e| format!("zstd init: {}", e))?;
        dec.window_log_max(XEZIM_ZSTD_WINDOW_LOG_MAX)
            .map_err(|e| format!("zstd window: {e}"))?;
        bincode::serde::decode_from_std_read(
            &mut std::io::BufReader::with_capacity(1 << 20, dec.take(XEZIM_DECODE_LIMIT as u64)),
            xez_bincode_decode_config(),
        )
        .map_err(|e| format!("deserialize: {}", e))
    } else {
        bincode::serde::decode_from_slice(body, xez_bincode_decode_config())
            .map(|(elab, _)| elab)
            .map_err(|e| format!("deserialize: {}", e))
    }
}

use std::rc::Rc;

/// Implementation-defined `--module-timescale` command-line extension.
/// `global` applies to every module with no explicit source-level timescale;
/// `named` applies to the listed modules likewise. Exponents are powers of ten
/// in seconds (e.g. `1ns` = -9). Never overrides an explicit timescale.
///
/// `force` (`-override_timescale`) is the exception: when set, it is the
/// timescale of EVERY design element, package and compilation-unit scope.
/// `\`timescale` directives, `timeunit`/`timeprecision` declarations and the
/// other fields are ignored. Time literals with a unit (`#3ns`) keep their
/// absolute value.
#[derive(Clone, Default)]
pub struct ModuleTimescaleCli {
    pub global: Option<(i32, i32)>,
    pub named: std::collections::HashMap<String, (i32, i32)>,
    pub force: Option<(i32, i32)>,
}

/// Timescale for a package or `$unit` subroutine with no `timescale
/// directive and no in-scope `timeunit`. A directive-less module uses the
/// global `--module-timescale` / `-timescale`, else 1ns/1ns. Packages
/// follow that, not the global tick: counting their delays in the finest
/// precision turns a nanosecond timeout into picoseconds as soon as any
/// module is `1ps`.
fn untimed_scope_secs(recorded: Option<(f64, f64)>, cli_global: Option<(i32, i32)>) -> (f64, f64) {
    if let Some(ts) = recorded {
        return ts;
    }
    if let Some((u, p)) = cli_global {
        return (elaborate::exp_to_secs(u), elaborate::exp_to_secs(p));
    }
    (1e-9, 1e-9)
}

/// Library-search configuration from the CLI (`-v <file>`, `-y <dir>`,
/// `+libext+<ext>`),
/// consumed by `resolve_library_modules`. Commercial semantics: a `-v` file's
/// definitions are adopted only to satisfy unresolved instantiations (never
/// top candidates); `+libext+` REPLACES the default `-y` extension list.
#[derive(Default, Clone)]
pub struct LibraryCli {
    pub lib_files: Vec<String>,
    pub lib_dirs: Vec<String>,
    /// `None` = default extensions (v, sv, V); `Some(list)` = exactly `list`.
    pub lib_exts: Option<Vec<String>>,
    /// Emit detailed parse and adoption diagnostics for explicit `-v` files.
    pub primitive_verbose: bool,
    /// Which macros a library file starts from besides the command-line
    /// defines (`--carry-src-macros`, `--carry-lib-macros`).
    pub macro_carry: LibraryMacroCarry,
}

/// The text macros a `-v`/`-y` library file is preprocessed with. The
/// command-line defines (`+define+`, `-D`) reach every library file in each
/// mode; what else does is a tool choice, since §3.12.1 leaves how library
/// files form compilation units to the tool.
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LibraryMacroCarry {
    /// Only the command-line defines: no macro of a source file or of another
    /// library file, as in the reference simulator (the default).
    #[default]
    None,
    /// The macros the source files left defined (`--carry-src-macros`).
    Source,
    /// Those, then the macros each library file read before this one left
    /// defined, in read order (`--carry-lib-macros`): `-v` files in
    /// command-line order, `-y` files in the order their modules resolve.
    Library,
}

/// The `LibraryMacroCarry` of the installed library configuration, for a
/// cache key: a design elaborated under one mode must not serve another.
pub fn library_macro_carry() -> LibraryMacroCarry {
    library_cli_cell()
        .lock()
        .map(|g| g.macro_carry)
        .unwrap_or_default()
}

/// The macros the library files are read with (`resolve_library_modules`).
#[derive(Default)]
struct LibraryMacros {
    /// What the next library file starts from: the command-line defines,
    /// or under `Source` and `Library` the macros the source files left
    /// defined, which already hold the command-line defines a source file
    /// did not undefine; under `Library` also the macros of the library
    /// files read so far.
    next: std::collections::HashMap<String, preprocessor::MacroDef>,
    command_line: std::collections::HashSet<String>,
    /// The macros of the source files, and of the library files read so far,
    /// that `next` leaves out: an undefined macro use in a library file that
    /// names one gets a note naming the switch that carries it.
    from_sources: std::collections::HashSet<String>,
    from_libraries: std::collections::HashSet<String>,
}

impl LibraryMacros {
    fn new(
        carry: LibraryMacroCarry,
        defines: &[(String, Option<String>)],
        source_macros: std::collections::HashMap<String, preprocessor::MacroDef>,
        command_line: std::collections::HashSet<String>,
    ) -> Self {
        match carry {
            LibraryMacroCarry::None => {
                let next = new_design_preprocessor(&[], defines).snapshot_defines();
                let from_sources = source_macros
                    .into_keys()
                    .filter(|k| !next.contains_key(k))
                    .collect();
                Self {
                    command_line: defines.iter().map(|(name, _)| name.clone()).collect(),
                    next,
                    from_sources,
                    ..Default::default()
                }
            }
            LibraryMacroCarry::Source | LibraryMacroCarry::Library => Self {
                next: source_macros,
                command_line,
                ..Default::default()
            },
        }
    }

    /// After a library file was read with `pp`: under `Library` it leaves
    /// its macros to the next one; otherwise note any use of a macro it did
    /// not see that a carry switch would have passed it, and remember the
    /// file's own macros for the files read after it.
    fn after_file(
        &mut self,
        carry: LibraryMacroCarry,
        pp: &preprocessor::Preprocessor,
        path: &std::path::Path,
    ) {
        if carry == LibraryMacroCarry::Library {
            self.next = pp.snapshot_defines();
            self.command_line.clone_from(pp.command_line_names());
            return;
        }
        for name in pp.undefined_macros() {
            let (origin, switch) = if self.from_sources.contains(&name) {
                ("a source file", "--carry-src-macros")
            } else if self.from_libraries.contains(&name) {
                ("a library file read before it", "--carry-lib-macros")
            } else {
                continue;
            };
            elab_diag(format!(
                "note: library file '{}' uses macro `{}, which {} defines; a library file \
                 sees it only with {} (§22.5.1)",
                path.display(),
                name,
                origin,
                switch
            ));
        }
        let own: Vec<String> = pp
            .snapshot_defines()
            .into_keys()
            .filter(|k| !self.next.contains_key(k))
            .collect();
        self.from_libraries.extend(own);
    }
}

static LIBRARY_CLI: std::sync::OnceLock<std::sync::Mutex<LibraryCli>> = std::sync::OnceLock::new();

/// Whether `--primitive-verbose` is active — read by the simulator's UDP
/// lowering to print per-terminal resolution detail.
pub fn primitive_verbose() -> bool {
    library_cli_cell()
        .lock()
        .map(|g| g.primitive_verbose)
        .unwrap_or(false)
}

fn library_cli_cell() -> &'static std::sync::Mutex<LibraryCli> {
    LIBRARY_CLI.get_or_init(|| std::sync::Mutex::new(LibraryCli::default()))
}

/// `-xenowarn`: suppress the §6.10 "implicit 1-bit net created" warnings.
/// Gate-level customer designs with thousands of vendor-cell pins can emit
/// thousands of these; the flag silences the WARNING while keeping the
/// implicit-net behavior itself (and the `default_nettype none error).
static IMPLICIT_NET_WARN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);

pub fn set_implicit_net_warn(on: bool) {
    IMPLICIT_NET_WARN.store(on, std::sync::atomic::Ordering::Relaxed);
}

/// `--strict-top`: a `-s <name>` that names no known module is an ERROR
/// instead of a warning plus auto-detection of the hierarchy root.
///
/// The lenient default exists to recover from wrong `:top_module:` values in
/// generated corpora (sv-tests' veer-el2 names a module that does not exist),
/// and there is no way to tell that case apart from a plain typo — both are
/// "named top absent, other modules present".
///
/// Strict is now the DEFAULT (xezim#107): `-s name` is an explicit user
/// assertion about the design, and silently simulating a DIFFERENT root on a
/// typo is exactly the CI failure mode reported — a warning line is the
/// easiest thing to lose in a CI log. The tolerance worth keeping is "you
/// didn't say" (no `-s` still auto-detects), not "you said wrong". A
/// generated corpus that knowingly carries stale `:top_module:` names (the
/// sv-tests case above) opts back out with `--no-strict-top`.
static STRICT_TOP: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);

pub fn set_strict_top(on: bool) {
    STRICT_TOP.store(on, std::sync::atomic::Ordering::Relaxed);
}

pub fn strict_top() -> bool {
    STRICT_TOP.load(std::sync::atomic::Ordering::Relaxed)
}

/// One command-line parameter override: `-gNAME=VALUE`, or `-GNAME=VALUE`
/// (`force`).
#[derive(Clone, Debug)]
pub struct ParamOverride {
    /// The module a `/<top>/NAME` path names; None: every module.
    pub module: Option<String>,
    pub name: String,
    /// Value text: a constant expression, or plain text for a `string`
    /// parameter.
    pub value: String,
    /// Also beats a value given at an instantiation or by `defparam`.
    pub force: bool,
}

static PARAM_OVERRIDES: std::sync::Mutex<Vec<ParamOverride>> = std::sync::Mutex::new(Vec::new());
static FORCED_PARAM_NAMES: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());
static ANY_FORCED_PARAM: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Install the command-line parameter overrides, in command-line order;
/// replaces any earlier set. Each value becomes the parameter's declared
/// default, so a value given at an instantiation or by `defparam` still wins
/// unless the override is forced.
pub fn set_param_overrides(overrides: Vec<ParamOverride>) {
    let forced: Vec<String> = overrides
        .iter()
        .filter(|o| o.force && o.module.is_none())
        .map(|o| o.name.clone())
        .collect();
    ANY_FORCED_PARAM.store(!forced.is_empty(), std::sync::atomic::Ordering::Relaxed);
    *FORCED_PARAM_NAMES.lock().unwrap() = forced;
    *PARAM_OVERRIDES.lock().unwrap() = overrides;
}

/// Parameters a forced override (`-GNAME=VALUE`) set in every module: an
/// instance's own value for one of them is dropped so the default applies.
pub(crate) fn forced_param_names() -> Vec<String> {
    if !ANY_FORCED_PARAM.load(std::sync::atomic::Ordering::Relaxed) {
        return Vec::new();
    }
    FORCED_PARAM_NAMES.lock().unwrap().clone()
}

/// `--verbose`: per-file compile progress — which file is being parsed and
/// which definitions it contributed to the working library. The point is
/// debuggability of big `-f` builds ("did my testbench actually get compiled,
/// and what came out of it?"), so the output names every module/interface/
/// package/program/class rather than just counting them.
static COMPILE_VERBOSE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn set_compile_verbose(on: bool) {
    COMPILE_VERBOSE.store(on, std::sync::atomic::Ordering::Relaxed);
}

pub fn compile_verbose() -> bool {
    COMPILE_VERBOSE.load(std::sync::atomic::Ordering::Relaxed)
}

/// Single-line build progress on stderr: rewrites itself with `\r` so a long
/// parse/elaboration shows a live indicator instead of silence. Active only
/// when stderr is a terminal — piped output and `-l` logs never see control
/// characters — and callers skip it under `--verbose`, which already prints a
/// full line per file.
pub fn progress_status(msg: &str) {
    use std::io::{IsTerminal, Write};
    let err = std::io::stderr();
    if !err.is_terminal() {
        return;
    }
    // Truncate to one line: a long path must not wrap, or the \r rewrite
    // leaves stale fragments behind.
    let msg: String = if msg.len() > 100 {
        format!("...{}", &msg[msg.len() - 97..])
    } else {
        msg.to_string()
    };
    let mut h = err.lock();
    let _ = write!(h, "\r\x1b[K{}", msg);
    let _ = h.flush();
}

/// Erase the progress line (call before printing normal output).
pub fn progress_clear() {
    use std::io::{IsTerminal, Write};
    let err = std::io::stderr();
    if !err.is_terminal() {
        return;
    }
    let mut h = err.lock();
    let _ = write!(h, "\r\x1b[K");
    let _ = h.flush();
}

pub(crate) fn implicit_net_warn() -> bool {
    IMPLICIT_NET_WARN.load(std::sync::atomic::Ordering::Relaxed)
}

// --- Elaboration diagnostic capture (for warm-cache replay) ---------------
//
// Elaboration emits diagnostics (implicit-net warnings, port-width lint,
// unresolved-module notes, width-underflow) as a side effect. A warm design-
// cache HIT skips elaboration, so those messages would silently vanish. When
// capture is active, `elab_diag` records each message so the caller can store
// it in the artifact and replay it on a hit. Messages are ALWAYS printed live.
thread_local! {
    static ELAB_DIAG_SINK: std::cell::RefCell<Option<Vec<String>>> =
        const { std::cell::RefCell::new(None) };
}

/// Start capturing elaboration diagnostics (single-threaded elaboration).
pub fn elab_diag_capture_begin() {
    ELAB_DIAG_SINK.with(|c| *c.borrow_mut() = Some(Vec::new()));
}

/// Stop capturing and return the captured messages (empty if not capturing).
pub fn elab_diag_capture_take() -> Vec<String> {
    ELAB_DIAG_SINK.with(|c| c.borrow_mut().take().unwrap_or_default())
}

/// Print a parser warning and record it like an elaboration diagnostic, so
/// a warm design-cache hit, which skips parsing too, replays it.
fn parse_warning(msg: String) {
    eprintln!("{}", msg);
    ELAB_DIAG_SINK.with(|c| {
        if let Some(v) = c.borrow_mut().as_mut() {
            v.push(msg);
        }
    });
}

/// How many times one KIND of elaboration diagnostic is reported before the
/// rest are summarized away. A design with hundreds of implicit nets (or
/// width-mismatched ports) otherwise buries every other message.
const DIAG_KIND_LIMIT_DEFAULT: u32 = 5;

/// The active cap, from `XEZIM_DIAG_LIMIT` (`0` = unlimited).
///
/// The default keeps a noisy design readable, but it hides exactly the
/// messages you reach for when a whole CLASS of things is wrong: five port
/// width mismatches followed by "further messages suppressed" reads as "there
/// were five", and the count that would have told you it was systemic is gone.
/// Raise it when a diagnostic is the thing you are chasing rather than noise.
///
/// Read once — the cap must not change mid-elaboration, or a warm-cache replay
/// would not reproduce the same output. An unparseable value keeps the default
/// rather than failing a run over a diagnostic setting.
fn diag_kind_limit() -> u32 {
    static LIMIT: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    *LIMIT.get_or_init(|| match std::env::var("XEZIM_DIAG_LIMIT") {
        Ok(v) => match v.trim().parse::<u32>() {
            Ok(0) => u32::MAX,
            Ok(n) => n,
            Err(_) => DIAG_KIND_LIMIT_DEFAULT,
        },
        Err(_) => DIAG_KIND_LIMIT_DEFAULT,
    })
}

/// Group key for the duplicate cap: the message up to the first quoted name.
/// "…undeclared identifier 'a'" and "…undeclared identifier 'b'" share a key,
/// so the cap counts one KIND rather than one exact string.
fn diag_kind_key(msg: &str) -> &str {
    match msg.find('\'') {
        Some(i) => &msg[..i],
        None => msg,
    }
}

thread_local! {
    static ELAB_DIAG_COUNTS: std::cell::RefCell<crate::hasher::HashMap<String, u32>> =
        std::cell::RefCell::new(crate::hasher::HashMap::default());
    /// Set while elaboration does work that a later pass repeats.
    static ELAB_DIAG_MUTED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Run `f` with elaboration diagnostics dropped: neither printed, counted
/// nor recorded by a warn-once site, because a later pass elaborates the
/// same scopes again and reports them there.
pub(crate) fn with_elab_diags_muted<R>(f: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            ELAB_DIAG_MUTED.with(|c| c.set(self.0));
        }
    }
    let _restore = Restore(ELAB_DIAG_MUTED.with(|c| c.replace(true)));
    f()
}

/// Whether elaboration diagnostics are currently dropped
/// (`with_elab_diags_muted`).
pub(crate) fn elab_diags_muted() -> bool {
    ELAB_DIAG_MUTED.with(|c| c.get())
}

/// Reset the per-kind diagnostic counters (start of an elaboration run).
pub fn elab_diag_reset_counts() {
    ELAB_DIAG_COUNTS.with(|c| c.borrow_mut().clear());
}

/// Emit an elaboration diagnostic: printed live, and recorded when capture is
/// active so a warm cache hit can replay it.
///
/// At most `diag_kind_limit()` messages of a given kind are emitted; the last
/// one carries a note that the rest are suppressed, and names the env var so
/// the reader can see the rest. Suppressed messages are dropped from the
/// capture sink too, so a warm-cache replay reproduces the same output.
pub(crate) fn elab_diag(msg: String) {
    if elab_diags_muted() {
        return;
    }
    let n = ELAB_DIAG_COUNTS.with(|c| {
        let mut m = c.borrow_mut();
        let e = m.entry(diag_kind_key(&msg).to_string()).or_insert(0);
        *e += 1;
        *e
    });
    let limit = diag_kind_limit();
    if n > limit {
        return;
    }
    // `u32::MAX` is the unlimited sentinel: no cap, and no suppression note.
    let msg = if n == limit && limit != u32::MAX {
        format!(
            "{}\n[xezim][warning] further messages of this kind are suppressed \
             (limit {}; set XEZIM_DIAG_LIMIT=N, or 0 for unlimited, to see them).",
            msg, limit
        )
    } else {
        msg
    };
    eprintln!("{}", msg);
    ELAB_DIAG_SINK.with(|c| {
        if let Some(v) = c.borrow_mut().as_mut() {
            v.push(msg);
        }
    });
}

pub fn set_library_cli(cfg: LibraryCli) {
    *library_cli_cell().lock().unwrap() = cfg;
}

/// Library files whose definitions were ADOPTED during elaboration (module
/// name list per file, insertion-ordered). Consumed by `--dump-merged-sv` to
/// append the needed `-v`/`-y` sources so the merged artifact rebuilds
/// standalone.
static ADOPTED_LIB_FILES: std::sync::OnceLock<
    std::sync::Mutex<Vec<(std::path::PathBuf, Vec<String>)>>,
> = std::sync::OnceLock::new();

fn adopted_lib_files_cell() -> &'static std::sync::Mutex<Vec<(std::path::PathBuf, Vec<String>)>> {
    ADOPTED_LIB_FILES.get_or_init(|| std::sync::Mutex::new(Vec::new()))
}

/// A library file's text, decoded as source files and `include`d files are:
/// a byte sequence that is not UTF-8 (a Latin-1 `®` in a comment) becomes
/// U+FFFD instead of failing the read, which dropped the whole file.
fn read_library_file(path: &std::path::Path) -> std::io::Result<String> {
    std::fs::read(path).map(|bytes| {
        String::from_utf8(bytes)
            .unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
    })
}

pub(crate) fn record_adopted_lib_file(path: std::path::PathBuf, module: &str) {
    if let Ok(mut v) = adopted_lib_files_cell().lock() {
        if let Some((_, mods)) = v.iter_mut().find(|(p, _)| *p == path) {
            if !mods.iter().any(|m| m == module) {
                mods.push(module.to_string());
            }
        } else {
            v.push((path, vec![module.to_string()]));
        }
    }
}

/// Forget the library files a previous elaboration adopted and the texts
/// they were preprocessed to; called at the start of each elaboration.
fn clear_adopted_libs() {
    if let Ok(mut v) = adopted_lib_files_cell().lock() {
        v.clear();
    }
    if let Ok(mut t) = adopted_lib_texts_cell().lock() {
        t.clear();
    }
}

/// The adopted-library record of the last elaboration, in adoption order.
pub fn adopted_lib_files() -> Vec<(std::path::PathBuf, Vec<String>)> {
    adopted_lib_files_cell()
        .lock()
        .map(|v| v.clone())
        .unwrap_or_default()
}

/// One adopted library file as `ElaboratedModule::adopted_libs` keeps it:
/// the `adopted_lib_files` entry and the `preprocess_adopted_lib` text.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AdoptedLib {
    /// The file's path, as text (a path that is not UTF-8 is kept lossily
    /// rather than failing the artifact write).
    pub path: String,
    pub modules: Vec<String>,
    pub text: Option<std::sync::Arc<str>>,
}

/// The adopted-library record of the last elaboration with its texts, in
/// adoption order. The texts are shared, not copied.
fn adopted_lib_records() -> Vec<AdoptedLib> {
    let files = adopted_lib_files();
    let texts = adopted_lib_texts_cell().lock().ok();
    files
        .into_iter()
        .map(|(path, modules)| {
            let text = texts.as_ref().and_then(|t| t.get(&path).cloned().flatten());
            AdoptedLib {
                path: path.to_string_lossy().into_owned(),
                modules,
                text,
            }
        })
        .collect()
}

/// Make `libs` the adopted-library record, as if the elaboration that
/// produced them had just run: a design loaded from the design cache then
/// answers `adopted_lib_files` and `preprocess_adopted_lib` as the run that
/// elaborated it did (aionhw/xezim#1723).
pub fn restore_adopted_libs(libs: &[AdoptedLib]) {
    clear_adopted_libs();
    if let Ok(mut v) = adopted_lib_files_cell().lock() {
        v.extend(
            libs.iter()
                .map(|l| (std::path::PathBuf::from(&l.path), l.modules.clone())),
        );
    }
    if let Ok(mut t) = adopted_lib_texts_cell().lock() {
        t.extend(
            libs.iter()
                .map(|l| (std::path::PathBuf::from(&l.path), l.text.clone())),
        );
    }
}

/// The text each adopted library file's definitions were parsed from, as
/// `-v`/`-y` indexing preprocessed it (§22.5.1: from the macros its
/// `LibraryMacroCarry` mode starts it from), or `None` when that
/// preprocessing reported errors. Only adopted files are kept, the first
/// read of a file named twice; recorded by `resolve_library_modules` and
/// consumed by `preprocess_adopted_lib`, so `--dump-merged-sv` can append
/// library text with includes and macros resolved instead of raw bytes (raw
/// text broke standalone re-compiles of the merged file the moment it left
/// the original directory).
static ADOPTED_LIB_TEXTS: std::sync::OnceLock<
    std::sync::Mutex<
        std::collections::HashMap<std::path::PathBuf, Option<std::sync::Arc<str>>>,
    >,
> = std::sync::OnceLock::new();

fn adopted_lib_texts_cell() -> &'static std::sync::Mutex<
    std::collections::HashMap<std::path::PathBuf, Option<std::sync::Arc<str>>>,
> {
    ADOPTED_LIB_TEXTS.get_or_init(Default::default)
}

/// One adopted library file's text exactly as the `-v`/`-y` indexing pass
/// preprocessed it: includes resolved relative to the file, the recorded
/// include dirs, and the macros that file started from. Returns None for a
/// file no library pass adopted or whose preprocessing reported errors —
/// callers fall back to the raw bytes so the merged dump still contains the
/// file either way.
pub fn preprocess_adopted_lib(path: &std::path::Path) -> Option<String> {
    let texts = adopted_lib_texts_cell().lock().ok()?;
    texts.get(path)?.as_deref().map(str::to_string)
}

static MODULE_TIMESCALE_CLI: std::sync::OnceLock<std::sync::Mutex<ModuleTimescaleCli>> =
    std::sync::OnceLock::new();

fn module_timescale_cli_cell() -> &'static std::sync::Mutex<ModuleTimescaleCli> {
    MODULE_TIMESCALE_CLI.get_or_init(|| std::sync::Mutex::new(ModuleTimescaleCli::default()))
}

/// Install the parsed `--module-timescale` configuration before elaboration.
pub fn set_module_timescale_cli(cli: ModuleTimescaleCli) {
    if let Ok(mut g) = module_timescale_cli_cell().lock() {
        *g = cli;
    }
}

fn module_timescale_cli() -> ModuleTimescaleCli {
    module_timescale_cli_cell()
        .lock()
        .map(|g| g.clone())
        .unwrap_or_default()
}

#[derive(Debug, Clone)]
pub enum SourceDefinition {
    Module(Rc<ast::module::ModuleDeclaration>),
    Interface(Rc<ast::module::InterfaceDeclaration>),
    Program(Rc<ast::module::ProgramDeclaration>),
    Class(Rc<ast::decl::ClassDeclaration>),
    Package(Rc<ast::module::PackageDeclaration>),
    Typedef(Rc<ast::decl::TypedefDeclaration>),
    /// IEEE 1800-2017 §29 User-Defined Primitive.
    Udp(Rc<ast::decl::UdpDecl>),
}

impl SourceDefinition {
    pub fn name(&self) -> String {
        match self {
            SourceDefinition::Module(m) => m.name.name.clone(),
            SourceDefinition::Interface(i) => i.name.name.clone(),
            SourceDefinition::Program(p) => p.name.name.clone(),
            SourceDefinition::Class(c) => c.name.name.clone(),
            SourceDefinition::Package(p) => p.name.name.clone(),
            SourceDefinition::Typedef(t) => t.name.name.clone(),
            SourceDefinition::Udp(u) => u.name.name.clone(),
        }
    }

    /// §23.4: a definition declared inside another module. It is not a
    /// top-level module (§23.3.1): a portless one is implicitly
    /// instantiated in its enclosing module, and a ported one that is
    /// not explicitly instantiated is ignored.
    pub fn is_nested_definition(&self) -> bool {
        match self {
            SourceDefinition::Module(m) => m.lexical_parent.is_some(),
            SourceDefinition::Interface(i) => i.lexical_parent.is_some(),
            _ => false,
        }
    }

    pub fn items(&self) -> &[ast::decl::ModuleItem] {
        match self {
            SourceDefinition::Module(m) => &m.items,
            SourceDefinition::Interface(i) => &i.items,
            SourceDefinition::Program(p) => &p.items,
            SourceDefinition::Class(_)
            | SourceDefinition::Package(_)
            | SourceDefinition::Typedef(_)
            | SourceDefinition::Udp(_) => &[],
        }
    }
}

/// Tokenize a source string.
pub fn tokenize_file(source: &str, path: Option<&std::path::Path>) -> Vec<lexer::OwnedToken> {
    lexer::Lexer::new_for_file(source, path.and_then(|p| p.to_str()))
        .tokenize()
        .to_owned_tokens()
}

/// Parse a source string into an AST.
pub fn parse_str(source: &str) -> Result<ParseResult, Vec<diagnostics::Diagnostic>> {
    let result = sv_parser::parse(source);
    if !result.errors.is_empty() {
        Err(result.errors)
    } else {
        Ok(result)
    }
}

/// `--verbose` compile reporting: what a source file contributed to the
/// working library, by name. An empty result is called out explicitly — a
/// file whose entire body sits behind a false `ifdef` is the classic
/// "my testbench never compiled" failure and deserves a loud line.
fn report_file_definitions(label: &str, descriptions: &[ast::Description]) {
    let mut named: Vec<(&'static str, &str)> = Vec::new();
    let mut other = 0usize;
    for d in descriptions {
        match d {
            ast::Description::Module(m) => named.push(("module", &m.name.name)),
            ast::Description::Interface(x) => named.push(("interface", &x.name.name)),
            ast::Description::Program(p) => named.push(("program", &p.name.name)),
            ast::Description::Package(p) => named.push(("package", &p.name.name)),
            ast::Description::Class(c) => named.push(("class", &c.name.name)),
            ast::Description::Udp(u) => named.push(("primitive", &u.name.name)),
            ast::Description::TypedefDecl(t) => named.push(("typedef", &t.name.name)),
            _ => other += 1,
        }
    }
    if named.is_empty() && other == 0 {
        eprintln!(
            "[compile]   {}: NO definitions — if unexpected, check `ifdef guards and defines",
            label
        );
        return;
    }
    let list = named
        .iter()
        .map(|(k, n)| format!("{} {}", k, n))
        .collect::<Vec<_>>()
        .join(", ");
    if other > 0 {
        eprintln!("[compile]   {}: {} (+{} other item(s))", label, list, other);
    } else {
        eprintln!("[compile]   {}: {}", label, list);
    }
}

/// Render the `severity` diagnostics of one parsed file, each located
/// through `map` (spans index `text`, the file's preprocessed text). The
/// parser's error recovery can report one problem twice at the same place;
/// identical repeats are dropped, and past the first 20 (by then mostly
/// recovery cascades) only a count is given.
pub fn render_parse_diagnostics(
    diags: &[diagnostics::Diagnostic],
    severity: diagnostics::Severity,
    text: &str,
    map: Option<&sv_parser::source_map::LineMap>,
    file: &str,
) -> Vec<String> {
    const SHOWN: usize = 20;
    let mut seen: std::collections::HashSet<(u32, u32, &str)> = std::collections::HashSet::new();
    let unique: Vec<&diagnostics::Diagnostic> = diags
        .iter()
        .filter(|d| d.severity == severity)
        .filter(|d| seen.insert((d.span.start, d.span.end, d.message.as_str())))
        .collect();
    let mut out: Vec<String> = unique
        .iter()
        .take(SHOWN)
        .map(|d| diagnostics::render_diagnostic(d, text, map, file))
        .collect();
    if unique.len() > SHOWN {
        out.push(format!(
            "... {} more {}(s) in '{}' not shown",
            unique.len() - SHOWN,
            severity.as_str(),
            file
        ));
    }
    out
}

/// A design's sources preprocessed once, in parse order, together with the
/// preprocessor state elaboration reads afterwards. Produced by
/// `preprocess_design` so a driver that already preprocessed the sources
/// (for its own diagnostics) can hand the result to
/// `parse_and_elaborate_multi_preprocessed` instead of paying for a second,
/// identical pass.
/// Compact content fingerprint (`(byte_len, fnv1a_64)`) for a raw source text
/// so `PreprocessedSources` can verify cache reuse without retaining a second
/// full copy of every source file in memory (#721).
fn source_fingerprint(src: &str) -> (usize, u64) {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in src.as_bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    (src.len(), h)
}

pub struct PreprocessedSources {
    /// Content fingerprints of the raw inputs the texts were produced from; a
    /// consumer checks these before reusing the texts.
    pub source_fingerprints: Vec<(usize, u64)>,
    /// Line counts of the raw pre-preprocessing sources (parallel to `texts`).
    pub source_orig_lines: Vec<u32>,
    pub source_files: Vec<String>,
    pub include_dirs: Vec<String>,
    pub defines: Vec<(String, Option<String>)>,
    /// Per-file preprocessed text and line map.
    pub texts: Vec<String>,
    pub line_maps: Vec<Option<sv_parser::source_map::LineMap>>,
    /// Preprocessor errors over all files (empty on success).
    pub errors: Vec<String>,
    /// End-of-pass preprocessor state.
    pub command_line_names: std::collections::HashSet<String>,
    pub macro_defines: std::collections::HashMap<String, preprocessor::MacroDef>,
    pub module_timescales: std::collections::HashMap<String, (f64, f64)>,
    /// Annex E.4–E.7: the delay mode directive each design element follows.
    pub module_delay_modes: std::collections::HashMap<String, u8>,
    pub module_ts_own_file: std::collections::HashSet<String>,
    /// Thread-local directive state the pass recorded (`default_nettype
    /// none`, `unconnected_drive`), replayed on the elaborating thread.
    pub default_nettype_none: bool,
    pub unconnected_drive: Vec<(String, bool)>,
}

fn new_design_preprocessor(
    include_dirs: &[String],
    defines: &[(String, Option<String>)],
) -> preprocessor::Preprocessor {
    sv_parser::set_default_nettype_none_seen(false);
    let mut pp = preprocessor::Preprocessor::new();
    for dir in include_dirs {
        pp.add_include_dir(std::path::PathBuf::from(dir));
    }
    for (name, val) in defines {
        pp.define_command_line(
            name.clone(),
            preprocessor::MacroDef {
                name: name.clone(),
                params: None,
                body: val.clone().unwrap_or_default(),
            },
        );
    }
    pp
}

/// Preprocess every source with one preprocessor, exactly as
/// `parse_and_elaborate_multi` does file by file, but over all files even
/// when one reports errors (the caller decides what to do with `errors`).
pub fn preprocess_design(
    sources: &[String],
    source_files: &[String],
    include_dirs: &[String],
    defines: &[(String, Option<String>)],
) -> PreprocessedSources {
    let _oom_trace = oom_trace::session();
    let mut pp = new_design_preprocessor(include_dirs, defines);
    let mut texts = Vec::with_capacity(sources.len());
    let mut line_maps = Vec::with_capacity(sources.len());
    for (i, source) in sources.iter().enumerate() {
        let source_path = source_files.get(i).map(std::path::PathBuf::from);
        let _oom_source = oom_trace::scope(
            "preprocess",
            source_files.get(i).map(String::as_str).unwrap_or("<unnamed>"),
            "",
            "",
        );
        pp.begin_top_level_file();
        texts.push(pp.preprocess_file(source, source_path.as_deref()));
        line_maps.push(pp.take_line_map());
    }
    PreprocessedSources {
        source_fingerprints: sources.iter().map(|s| source_fingerprint(s)).collect(),
        source_orig_lines: sources.iter().map(|s| s.lines().count() as u32).collect(),
        source_files: source_files.to_vec(),
        include_dirs: include_dirs.to_vec(),
        defines: defines.to_vec(),
        texts,
        line_maps,
        errors: pp.errors().to_vec(),
        command_line_names: pp.command_line_names().clone(),
        macro_defines: pp.snapshot_defines(),
        module_timescales: pp.module_timescales.clone(),
        module_delay_modes: pp.module_delay_modes.clone(),
        module_ts_own_file: pp.module_ts_own_file.clone(),
        default_nettype_none: sv_parser::default_nettype_none_seen(),
        unconnected_drive: sv_parser::unconnected_drive_snapshot(),
    }
}

impl PreprocessedSources {
    /// True when this pass was produced from exactly these inputs and
    /// finished without errors, so its texts are what a fresh pass would
    /// produce.
    pub fn matches(
        &self,
        sources: &[String],
        source_files: &[String],
        include_dirs: &[String],
        defines: &[(String, Option<String>)],
    ) -> bool {
        self.errors.is_empty()
            && self.texts.len() == sources.len()
            && self.source_fingerprints.len() == sources.len()
            && self.source_files == source_files
            && self.include_dirs == include_dirs
            && self.defines == defines
            && self
                .source_fingerprints
                .iter()
                .zip(sources.iter())
                .all(|(&fp, s)| fp == source_fingerprint(s))
    }
}

pub fn parse_and_elaborate_multi(
    sources: &[String],
    top_module_name: Option<&str>,
    include_dirs: &[String],
    source_files: &[String],
    defines: &[(String, Option<String>)],
) -> Result<
    (
        crate::hasher::HashMap<String, SourceDefinition>,
        elaborate::ElaboratedModule,
    ),
    String,
> {
    parse_and_elaborate_multi_preprocessed(
        sources,
        top_module_name,
        include_dirs,
        source_files,
        defines,
        None,
    )
}

/// Parse and elaborate directly from a completed [`PreprocessedSources`],
/// allowing callers (such as `--compile`) to drop the raw source buffers before
/// lexing, parsing, and hierarchy expansion (#721).
pub fn parse_and_elaborate_preprocessed_owned(
    pre: PreprocessedSources,
    top_module_name: Option<&str>,
    include_dirs: &[String],
    defines: &[(String, Option<String>)],
) -> Result<
    (
        crate::hasher::HashMap<String, SourceDefinition>,
        elaborate::ElaboratedModule,
    ),
    String,
> {
    let source_files = pre.source_files.clone();
    parse_and_elaborate_multi_inner(
        None,
        top_module_name,
        include_dirs,
        &source_files,
        defines,
        Some(pre),
    )
}

/// `parse_and_elaborate_multi` reusing an earlier `preprocess_design` pass
/// over the same inputs (checked with `PreprocessedSources::matches`; a
/// mismatch preprocesses afresh).
pub fn parse_and_elaborate_multi_preprocessed(
    sources: &[String],
    top_module_name: Option<&str>,
    include_dirs: &[String],
    source_files: &[String],
    defines: &[(String, Option<String>)],
    pre: Option<PreprocessedSources>,
) -> Result<
    (
        crate::hasher::HashMap<String, SourceDefinition>,
        elaborate::ElaboratedModule,
    ),
    String,
> {
    let pre = pre.filter(|p| p.matches(sources, source_files, include_dirs, defines));
    parse_and_elaborate_multi_inner(
        Some(sources),
        top_module_name,
        include_dirs,
        source_files,
        defines,
        pre,
    )
}

fn parse_and_elaborate_multi_inner(
    sources: Option<&[String]>,
    top_module_name: Option<&str>,
    include_dirs: &[String],
    source_files: &[String],
    defines: &[(String, Option<String>)],
    pre: Option<PreprocessedSources>,
) -> Result<
    (
        crate::hasher::HashMap<String, SourceDefinition>,
        elaborate::ElaboratedModule,
    ),
    String,
> {
    let _oom_trace = oom_trace::session();
    let result = parse_and_elaborate_multi_traced(
        sources,
        top_module_name,
        include_dirs,
        source_files,
        defines,
        pre,
    );
    if let Err(message) = &result {
        oom_trace::failure(message);
    }
    result
}

fn parse_and_elaborate_multi_traced(
    sources: Option<&[String]>,
    top_module_name: Option<&str>,
    include_dirs: &[String],
    source_files: &[String],
    defines: &[(String, Option<String>)],
    mut pre: Option<PreprocessedSources>,
) -> Result<
    (
        crate::hasher::HashMap<String, SourceDefinition>,
        elaborate::ElaboratedModule,
    ),
    String,
> {
    let _census_session = sv_parser::census_session();
    if let Some(p) = pre.as_ref() {
        if p.default_nettype_none {
            sv_parser::set_default_nettype_none_seen(true);
        }
        for (name, pull1) in &p.unconnected_drive {
            sv_parser::record_unconnected_drive(name, *pull1);
        }
    }
    let file_count = pre
        .as_ref()
        .map_or_else(|| sources.map_or(0, |s| s.len()), |p| p.texts.len());
    let pre_orig_lines = pre
        .as_mut()
        .map(|p| std::mem::take(&mut p.source_orig_lines));
    let pre_raw_lens: Option<Vec<usize>> = pre
        .as_ref()
        .map(|p| p.source_fingerprints.iter().map(|&(len, _)| len).collect());
    let mut pre_files = pre.as_mut().map(|p| {
        (
            std::mem::take(&mut p.texts).into_iter(),
            std::mem::take(&mut p.line_maps).into_iter(),
        )
    });
    let mut phase_t = std::time::Instant::now();
    let mut all_descriptions = Vec::new();
    // Preprocessed text of each source, kept in parse order. Every AST
    // `Span` is a byte offset into ITS file's preprocessed text, so these
    // are what runtime diagnostics need to turn a span into `file:line`
    // (see `ElaboratedModule::source_texts`).
    let mut preprocessed_texts: Vec<String> = Vec::with_capacity(file_count);
    // Line map of each preprocessed text back to the original files, for
    // `file:line:col` diagnostics through `include`s and macros.
    let mut line_maps: Vec<Option<sv_parser::source_map::LineMap>> =
        Vec::with_capacity(file_count);
    // Which file defined each module/interface/program, by name. Captured
    // HERE — the only point where a description's originating file is still
    // known — and handed to runtime diagnostics via
    // `ElaboratedModule::src_file_of_module` (see that field's doc).
    let mut src_file_of_module: crate::hasher::HashMap<String, u32> =
        crate::hasher::HashMap::default();
    let mut pp = new_design_preprocessor(include_dirs, defines);
    let mut duplicate_definitions = duplicate_definitions::DuplicateDefinitions::default();
    let mut type_uses = type_uses::TypeUses::default();
    let mut externs = sv_parser::parse::ExternDesignHeaders::default();

    for i in 0..file_count {
        let source_bytes = sources
            .and_then(|s| s.get(i).map(String::len))
            .or_else(|| pre_raw_lens.as_ref().and_then(|lens| lens.get(i).copied()))
            .unwrap_or(0);
        let source_path = source_files.get(i).map(std::path::PathBuf::from);
        let label = source_files
            .get(i)
            .map(|s| s.as_str())
            .unwrap_or("<unnamed>");
        // With the text preprocessed earlier, only lexing and parsing remain.
        let _oom_source = oom_trace::scope(
            if pre_files.is_some() {
                "parse source"
            } else {
                "preprocess"
            },
            label,
            "",
            "",
        );
        if compile_verbose() {
            eprintln!("[compile] ({}/{}) parsing {}", i + 1, file_count, label);
        } else {
            progress_status(&format!(
                "[compile] parsing {}/{}: {}",
                i + 1,
                file_count,
                label.rsplit('/').next().unwrap_or(label)
            ));
        }
        // Mark a new compilation file so a `timescale that stuck across from a
        // prior file is treated as inherited (overridable by --module-timescale)
        // rather than declared here.
        let (preprocessed, line_map) = match pre_files.as_mut() {
            Some((texts, maps)) => (
                texts.next().unwrap_or_default(),
                maps.next().unwrap_or_default(),
            ),
            None => {
                let source = sources
                    .and_then(|s| s.get(i))
                    .map(String::as_str)
                    .unwrap_or("");
                pp.begin_top_level_file();
                let text = pp.preprocess_file(source, source_path.as_deref());
                (text, pp.take_line_map())
            }
        };
        // Preprocessor-fatal conditions (missing/unreadable `include, include
        // recursion, strict directive violations): fail the run at the first
        // affected file. Continuing used to silently drop the include's
        // declarations, and the damage surfaced far away as implicit nets and
        // width mismatches.
        if !pp.errors().is_empty() {
            progress_clear();
            return Err(format!(
                "Preprocessing failed in '{}' (file {} of {}):\n{}",
                label,
                i + 1,
                file_count,
                pp.errors().join("\n")
            ));
        }

        oom_trace::checkpoint(
            "lex",
            &[
                ("source_bytes", source_bytes),
                ("preprocessed_bytes", preprocessed.len()),
            ],
        );
        // Per-file language mode: a `.v` file is read with the
        // Verilog-2005 keyword set, a `.sv` file as SystemVerilog (see
        // `lexer::LanguageMode`); `-sv`/`--v2001` force one mode.
        let tokens = lexer::Lexer::new_for_file(
            &preprocessed,
            source_files.get(i).map(String::as_str),
        )
        .tokenize();
        oom_trace::checkpoint(
            "parse",
            &[
                ("tokens", tokens.len()),
                ("preprocessed_bytes", preprocessed.len()),
            ],
        );
        let mut parser = sv_parser::parse::Parser::new(tokens);
        let mut source_ast = parser.parse_source_text_with_externs(&mut externs);
        let diags = parser.diagnostics().to_vec();
        drop(parser);

        if diags
            .iter()
            .any(|d| d.severity == diagnostics::Severity::Error)
        {
            progress_clear();
            let errs = render_parse_diagnostics(
                &diags,
                diagnostics::Severity::Error,
                &preprocessed,
                line_map.as_ref(),
                label,
            );
            // A SystemVerilog construct in a `.v` file now fails here
            // (its keywords are identifiers); name the way back. An
            // explicit `--keywords` choice gets no hint: `-sv` does not
            // override it, and the user named the set themselves.
            let hint = match lexer::scanner::keywords_version_for_file(Some(label)) {
                Some(version)
                    if version.starts_with("1364")
                        && !lexer::scanner::explicit_keywords() =>
                {
                    format!(
                        "\nnote: this file is read with the {version} keyword set \
                         (IEEE 1800-2023 §22.14); pass -sv if it is SystemVerilog"
                    )
                }
                _ => String::new(),
            };
            return Err(format!(
                "Parse errors in '{}' (file {} of {}):\n{}{}",
                label,
                i + 1,
                file_count,
                errs.join("\n"),
                hint
            ));
        }
        // Parser warnings (an unsupported UDP table, a nonstandard
        // construct accepted for compatibility), located like the errors;
        // informational notes only under --verbose.
        let mut shown = vec![diagnostics::Severity::Warning];
        if compile_verbose() {
            shown.push(diagnostics::Severity::Info);
        }
        for sev in shown {
            let warning = sev == diagnostics::Severity::Warning;
            for w in render_parse_diagnostics(&diags, sev, &preprocessed, line_map.as_ref(), label)
            {
                progress_clear();
                if warning {
                    parse_warning(w);
                } else {
                    eprintln!("{}", w);
                }
            }
        }
        if compile_verbose() {
            report_file_definitions(label, &source_ast.descriptions);
        }
        // Second, AST-level strict pass (runs alongside the permissive parser;
        // gated by --strict, on by default). Rejects LRM violations the main
        // parser accepts. See sv_parser::strict_check.
        let mut strict_viol = sv_parser::strict_check::strict_diagnostics(&source_ast.descriptions);
        let mut types = type_uses.check_file(&source_ast.descriptions);
        if sv_parser::strict_checks() {
            types.retain(|t| !strict_viol.iter().any(|v| v.span.start == t.span.start));
            strict_viol.extend(types);
        }
        if !strict_viol.is_empty() {
            progress_clear();
            let errs = render_parse_diagnostics(
                &strict_viol,
                diagnostics::Severity::Error,
                &preprocessed,
                line_map.as_ref(),
                label,
            );
            return Err(format!(
                "Strict check failed in '{}' (file {} of {}):\n{}",
                label,
                i + 1,
                file_count,
                errs.join("\n")
            ));
        }
        // §3.13, §6.18, §8.3, §26.2: a scope holds one class/typedef/package
        // of a name. The name-keyed tables used to replace (or be replaced by)
        // the first without a word.
        let dup = duplicate_definitions.check_file(
            &source_ast.descriptions,
            &preprocessed,
            line_map.as_ref(),
            label,
            i,
        );
        for w in dup.warnings {
            progress_clear();
            elab_diag(w);
        }
        if !dup.errors.is_empty() {
            progress_clear();
            return Err(format!(
                "Duplicate definition in '{}' (file {} of {}):\n{}",
                label,
                i + 1,
                file_count,
                dup.errors.join("\n")
            ));
        }
        for d in &source_ast.descriptions {
            let name = match d {
                ast::Description::Module(m) => Some(&m.name.name),
                ast::Description::Interface(iface) => Some(&iface.name.name),
                ast::Description::Program(p) => Some(&p.name.name),
                ast::Description::PackageItem(ast::decl::PackageItem::Checker(c)) => {
                    Some(&c.name.name)
                }
                // Packages too: a diagnostic about a package subroutine
                // resolves its file:line by hinting with the PACKAGE name
                // (see `span_location_of`); without this entry a package
                // span is ambiguous across files and reports no location.
                ast::Description::Package(p) => Some(&p.name.name),
                // File-scope classes, for the file:line of their methods in
                // code coverage.
                ast::Description::Class(c) => Some(&c.name.name),
                ast::Description::PackageItem(ast::decl::PackageItem::Class(c)) => {
                    Some(&c.name.name)
                }
                _ => None,
            };
            if let Some(name) = name {
                src_file_of_module.entry(name.clone()).or_insert(i as u32);
            }
        }
        oom_trace::checkpoint(
            "parsed file",
            &[
                ("descriptions", source_ast.descriptions.len()),
                ("preprocessed_bytes", preprocessed.len()),
            ],
        );
        elaborate::lower_verilog_2005_initializers(source_path.as_deref(), &mut source_ast.descriptions);
        all_descriptions.extend(source_ast.descriptions);
        preprocessed_texts.push(preprocessed);
        line_maps.push(line_map);
    }

    let (source_macros, command_line, module_timescales, module_ts_own_file, module_delay_modes) = match pre {
        Some(p) => (
            p.macro_defines,
            p.command_line_names,
            p.module_timescales,
            p.module_ts_own_file,
            p.module_delay_modes,
        ),
        None => (
            pp.snapshot_defines(),
            pp.command_line_names().clone(),
            pp.module_timescales.clone(),
            pp.module_ts_own_file.clone(),
            pp.module_delay_modes.clone(),
        ),
    };
    let macro_carry = library_macro_carry();
    let lib_macros = LibraryMacros::new(macro_carry, defines, source_macros, command_line);
    // A `-v` library file supplies only modules, interfaces, programs and
    // primitives, so its packages are not compiled (#937). With
    // `--relax-library-packages` they are, as if the file were also a source
    // file: they join the design here, before anything imports them. A
    // package a source file declares wins.
    let mut source_files = source_files.to_vec();
    let mut extra_orig_lines: Vec<u32> = Vec::new();
    if sv_parser::RELAX_LIBRARY_PACKAGES.get() {
        let lib_files = library_cli_cell()
            .lock()
            .map(|c| c.lib_files.clone())
            .unwrap_or_default();
        let mut declared: std::collections::HashSet<String> = all_descriptions
            .iter()
            .filter_map(|d| match d {
                ast::Description::Package(p) => Some(p.name.name.clone()),
                _ => None,
            })
            .collect();
        // §22.5.1: the module pass (`resolve_library_modules`) reads the
        // `-v` files in this order, each from the macros `lib_macros.next`
        // and, under `--carry-lib-macros`, the files before it left. Read
        // them the same way here, files without packages included, so a
        // `` `define `` in one library file picks the same `` `ifdef ``
        // branch of a later one in both passes: the package compiled here is
        // then the one the adopted module imports.
        let mut pkg_macros = lib_macros.next.clone();
        let mut pkg_cli = lib_macros.command_line.clone();
        for file in lib_files {
            let path = std::path::PathBuf::from(&file);
            // An unreadable file is reported when the library is indexed.
            let Ok(text) = read_library_file(&path) else {
                continue;
            };
            let mut lpp = preprocessor::Preprocessor::new();
            for dir in include_dirs {
                lpp.add_include_dir(std::path::PathBuf::from(dir));
            }
            lpp.inherit_defines(&pkg_macros, &pkg_cli);
            let preprocessed = lpp.preprocess_file(&text, Some(&path));
            if macro_carry == LibraryMacroCarry::Library {
                pkg_macros = lpp.snapshot_defines();
                pkg_cli.clone_from(lpp.command_line_names());
            }
            let line_map = lpp.take_line_map();
            let result = sv_parser::parse_for_file(&preprocessed, Some(&path));
            let line_map = line_map.filter(|_| result.source_text == preprocessed);
            let packages: Vec<ast::Description> = result
                .source
                .descriptions
                .into_iter()
                .filter(|d| {
                    matches!(d, ast::Description::Package(p) if declared.insert(p.name.name.clone()))
                })
                .collect();
            if packages.is_empty() {
                continue;
            }
            let index = preprocessed_texts.len() as u32;
            for d in &packages {
                if let ast::Description::Package(p) = d {
                    src_file_of_module
                        .entry(p.name.name.clone())
                        .or_insert(index);
                }
            }
            all_descriptions.extend(packages);
            preprocessed_texts.push(result.source_text);
            line_maps.push(line_map);
            source_files.push(file);
            extra_orig_lines.push(text.lines().count() as u32);
        }
    }
    // Publish the sources BEFORE elaborating so an error raised during
    // elaboration (e.g. a duplicate declaration) can report `file:line`;
    // `elab.source_texts` below is assigned too late for that. Moved, not
    // cloned, then moved back out.
    elaborate::set_elab_sources(preprocessed_texts, source_files.clone());
    elaborate::set_elab_line_maps(line_maps);
    elaborate::set_elab_module_files(src_file_of_module.clone());
    if !compile_verbose() {
        progress_status(&format!(
            "[compile] elaborating design ({} files parsed, {} definitions)...",
            file_count,
            all_descriptions.len()
        ));
    }
    elab_phase("parse", &mut phase_t);
    let elaborated = parse_and_elaborate(
        all_descriptions,
        top_module_name,
        include_dirs,
        lib_macros,
        &module_timescales,
        &module_ts_own_file,
    );
    progress_clear();
    let (texts, files) = elaborate::take_elab_sources();
    let maps = elaborate::take_elab_line_maps();
    let (defs, mut elab) = elaborated?;
    elab.external_type_keys = pkg_scope::external_type_keys();
    elab.module_delay_modes = module_delay_modes.into_iter().collect();
    elab.source_texts = texts;
    elab.source_files = files;
    elab.source_line_maps = maps;
    elab.src_file_of_module = src_file_of_module;
    // Captured from the RAW sources — the only place the pre-preprocessing
    // line counts are still known.
    elab.source_orig_lines = match pre_orig_lines {
        Some(lines) => lines,
        None => sources
            .map(|s| s.iter().map(|t| t.lines().count() as u32).collect())
            .unwrap_or_default(),
    };
    elab.source_orig_lines.extend(extra_orig_lines);
    elab.adopted_libs = adopted_lib_records();
    Ok((defs, elab))
}

/// Where the overridable value parameter `name` of a module, interface or
/// program is declared: a non-local parameter-port-list entry, or a body
/// `parameter` of a definition without a port list (§6.20.1: with one, a
/// body `parameter` is local). Parameters in generate blocks are local too
/// and are never looked at. Returns (in the port list, declaration index,
/// assignment index, declared `string`).
fn find_overridable_param(
    params: &[ast::decl::ParameterDeclaration],
    items: &[ast::decl::ModuleItem],
    name: &str,
) -> Option<(bool, usize, usize, bool)> {
    use ast::decl::{ModuleItem, ParameterKind};
    let body_overridable = params.is_empty();
    let decls = params
        .iter()
        .enumerate()
        .map(|(i, pd)| (true, i, pd))
        .chain(items.iter().enumerate().filter_map(|(i, it)| match it {
            ModuleItem::ParameterDeclaration(pd) if body_overridable => Some((false, i, pd)),
            _ => None,
        }));
    for (in_header, di, pd) in decls {
        let ParameterKind::Data {
            data_type,
            assignments,
        } = &pd.kind
        else {
            continue;
        };
        if pd.local {
            continue;
        }
        if let Some(ai) = assignments.iter().position(|a| a.name.name == name) {
            let is_string = matches!(
                data_type,
                ast::types::DataType::Simple {
                    kind: ast::types::SimpleType::String,
                    ..
                }
            );
            return Some((in_header, di, ai, is_string));
        }
    }
    None
}

/// Set the default of the parameter `find_overridable_param` located.
fn set_param_default(
    params: &mut [ast::decl::ParameterDeclaration],
    items: &mut [ast::decl::ModuleItem],
    (in_header, di, ai): (bool, usize, usize),
    value: ast::expr::Expression,
) {
    let pd = if in_header {
        Some(&mut params[di])
    } else {
        match &mut items[di] {
            ast::decl::ModuleItem::ParameterDeclaration(pd) => Some(pd),
            _ => None,
        }
    };
    if let Some(ast::decl::ParameterDeclaration {
        kind: ast::decl::ParameterKind::Data { assignments, .. },
        ..
    }) = pd
    {
        assignments[ai].init = Some(value);
    }
}

/// Parse a type fragment (e.g. `logic [2:0]`, `byte`) into a `DataType`.
pub(crate) fn parse_override_type(text: &str) -> Option<ast::types::DataType> {
    use ast::decl::ModuleItem;
    let src = format!("module __xezim_type_arg; typedef {} __xezim_t;\nendmodule\n", text);
    let mut parser = sv_parser::parse::Parser::new(lexer::Lexer::new(&src).tokenize());
    let parsed = parser.parse_source_text();
    let has_err = parser
        .diagnostics()
        .iter()
        .any(|d| d.severity == diagnostics::Severity::Error);
    drop(parser);
    if has_err {
        return None;
    }
    let Some(ast::Description::Module(m)) = parsed.descriptions.into_iter().next() else {
        return None;
    };
    m.items.into_iter().find_map(|it| match it {
        ModuleItem::TypedefDeclaration(td) => Some(td.data_type),
        _ => None,
    })
}

/// Parse a `-g` value as a constant expression; None when it is not one.
pub(crate) fn parse_override_value(text: &str) -> Option<ast::expr::Expression> {
    use ast::decl::{ModuleItem, ParameterKind};
    let src = format!(
        "module __xezim_param_value; localparam __xezim_v = {};\nendmodule\n",
        text
    );
    let mut parser = sv_parser::parse::Parser::new(lexer::Lexer::new(&src).tokenize());
    let parsed = parser.parse_source_text();
    let has_err = parser
        .diagnostics()
        .iter()
        .any(|d| d.severity == diagnostics::Severity::Error);
    drop(parser);
    if has_err {
        return None;
    }
    let Some(ast::Description::Module(m)) = parsed.descriptions.into_iter().next() else {
        return None;
    };
    m.items.into_iter().find_map(|it| match it {
        ModuleItem::LocalparamDeclaration(pd) | ModuleItem::ParameterDeclaration(pd) => {
            match pd.kind {
                ParameterKind::Data { assignments, .. } => {
                    assignments.into_iter().next().and_then(|a| a.init)
                }
                _ => None,
            }
        }
        _ => None,
    })
}

/// Apply the command-line overrides (see `set_param_overrides`) to the
/// parsed definitions, except those named in `skip`. Returns how many
/// definitions each override changed. A `string` parameter takes an
/// unquoted value as its text.
fn apply_param_overrides(
    definitions: &mut crate::hasher::HashMap<String, SourceDefinition>,
    skip: Option<&std::collections::HashSet<String>>,
) -> Result<Vec<usize>, String> {
    let overrides = PARAM_OVERRIDES.lock().unwrap().clone();
    let mut hits = vec![0usize; overrides.len()];
    for (o, hit) in overrides.iter().zip(hits.iter_mut()) {
        let expr = parse_override_value(&o.value);
        for (dname, def) in definitions.iter_mut() {
            if o.module.as_ref().is_some_and(|m| m != dname)
                || skip.is_some_and(|s| s.contains(dname))
            {
                continue;
            }
            let found = match def {
                SourceDefinition::Module(m) => find_overridable_param(&m.params, &m.items, &o.name),
                SourceDefinition::Interface(m) => {
                    find_overridable_param(&m.params, &m.items, &o.name)
                }
                SourceDefinition::Program(m) => {
                    find_overridable_param(&m.params, &m.items, &o.name)
                }
                _ => None,
            };
            let Some((in_header, di, ai, is_string)) = found else {
                continue;
            };
            let value = match &expr {
                Some(e)
                    if !is_string || matches!(e.kind, ast::expr::ExprKind::StringLiteral(_)) =>
                {
                    e.clone()
                }
                _ if is_string => ast::expr::Expression::new(
                    ast::expr::ExprKind::StringLiteral(o.value.clone()),
                    ast::Span::dummy(),
                ),
                _ => {
                    return Err(format!(
                        "-{}{}={}: '{}' is not a valid parameter value",
                        if o.force { 'G' } else { 'g' },
                        o.name,
                        o.value,
                        o.value
                    ));
                }
            };
            let at = (in_header, di, ai);
            match def {
                SourceDefinition::Module(m) => {
                    let m = Rc::make_mut(m);
                    set_param_default(&mut m.params, &mut m.items, at, value);
                }
                SourceDefinition::Interface(m) => {
                    let m = Rc::make_mut(m);
                    set_param_default(&mut m.params, &mut m.items, at, value);
                }
                SourceDefinition::Program(m) => {
                    let m = Rc::make_mut(m);
                    set_param_default(&mut m.params, &mut m.items, at, value);
                }
                _ => {}
            }
            *hit += 1;
        }
    }
    Ok(hits)
}

/// Warn about each command-line override no definition declared.
fn warn_unapplied_param_overrides(hits: &[usize]) {
    let overrides = PARAM_OVERRIDES.lock().unwrap().clone();
    for (o, _) in overrides.iter().zip(hits).filter(|(_, h)| **h == 0) {
        let path = o
            .module
            .as_ref()
            .map(|m| format!("/{}/", m))
            .unwrap_or_default();
        let owner = o
            .module
            .as_ref()
            .map(|m| format!("module '{}'", m))
            .unwrap_or_else(|| "module".to_string());
        eprintln!(
            "[xezim][warning] -{}{}{}={}: no {} declares an overridable parameter '{}'; ignored",
            if o.force { 'G' } else { 'g' },
            path,
            o.name,
            o.value,
            owner,
            o.name
        );
    }
}

/// Every name a module declares in its OWN scope: ports, nets, variables,
/// parameters and genvars. Used to decide whether a compilation-unit (`$unit`)
/// declaration is shadowed here (§3.12.1) — items nested in a generate region
/// or a subroutine belong to an inner scope and are deliberately not counted.
fn design_declared_names(
    ports: &ast::module::PortList,
    params: &[ast::decl::ParameterDeclaration],
    items: &[ast::decl::ModuleItem],
) -> std::collections::HashSet<String> {
    use ast::decl::{ModuleItem, ParameterKind};
    let mut names: std::collections::HashSet<String> = std::collections::HashSet::new();
    match ports {
        ast::module::PortList::Ansi(ports) => {
            names.extend(ports.iter().map(|p| p.name.name.clone()));
        }
        ast::module::PortList::NonAnsi(ids) => {
            names.extend(ids.iter().map(|i| i.name.clone()));
        }
        ast::module::PortList::Empty => {}
    }
    for p in params {
        if let ParameterKind::Data { assignments, .. } = &p.kind {
            names.extend(assignments.iter().map(|a| a.name.name.clone()));
        }
    }
    for it in items {
        match it {
            ModuleItem::PortDeclaration(pd) => {
                names.extend(pd.declarators.iter().map(|d| d.name.name.clone()));
            }
            ModuleItem::NetDeclaration(nd) => {
                names.extend(nd.declarators.iter().map(|d| d.name.name.clone()));
            }
            ModuleItem::DataDeclaration(dd) => {
                names.extend(dd.declarators.iter().map(|d| d.name.name.clone()));
            }
            ModuleItem::ParameterDeclaration(pd) | ModuleItem::LocalparamDeclaration(pd) => {
                if let ParameterKind::Data { assignments, .. } = &pd.kind {
                    names.extend(assignments.iter().map(|a| a.name.name.clone()));
                }
            }
            ModuleItem::GenvarDeclaration(gd) => {
                names.extend(gd.names.iter().map(|n| n.name.clone()));
            }
            _ => {}
        }
    }
    names
}

fn def_kind_name(def: &SourceDefinition) -> Option<&'static str> {
    match def {
        SourceDefinition::Module(_) => Some("module"),
        SourceDefinition::Interface(_) => Some("interface"),
        SourceDefinition::Program(_) => Some("program"),
        SourceDefinition::Udp(_) => Some("primitive"),
        _ => None,
    }
}

/// A module, interface, program or primitive name already taken by another of
/// them (§3.13): warn that the later definition overwrites the earlier one,
/// and mark the name so parameter-override lists are not judged against the
/// wrong body.
fn note_if_redefined(
    definitions: &crate::hasher::HashMap<String, SourceDefinition>,
    name: &str,
    new_kind: &str,
) {
    let Some(prev_kind) = definitions.get(name).and_then(def_kind_name) else {
        return;
    };
    param_override_lists::note_redefined_module(name);
    let msg = if prev_kind == new_kind {
        let clause = match new_kind {
            "module" => "§3.3",
            "interface" => "§3.13, §25.3",
            _ => "§3.13",
        };
        format!(
            "[xezim][warning] {new_kind} '{name}' redefined; the later definition overwrites the earlier one (IEEE 1800-2017 {clause})"
        )
    } else {
        format!(
            "[xezim][warning] {new_kind} '{name}' redefines earlier {prev_kind} '{name}'; the later definition overwrites the earlier one (IEEE 1800-2017 §3.13)"
        )
    };
    elab_diag(msg);
}

fn parse_and_elaborate(
    mut all_descriptions: Vec<ast::Description>,
    top_module_name: Option<&str>,
    include_dirs: &[String],
    lib_macros: LibraryMacros,
    module_timescales: &std::collections::HashMap<String, (f64, f64)>,
    module_ts_own_file: &std::collections::HashSet<String>,
) -> Result<
    (
        crate::hasher::HashMap<String, SourceDefinition>,
        elaborate::ElaboratedModule,
    ),
    String,
> {
    // §33.4: `-s cfg` naming a configuration elaborates its design with
    // the configuration's bindings.
    let config_top = config_bind::apply(&mut all_descriptions, top_module_name)?;
    let top_module_name = config_top.as_deref().or(top_module_name);
    // Generate the power intent after the source and relaxed library
    // packages are available, so their types participate in corruption.
    let vhdl_top = if vhdl::configured() {
        vhdl::inject(&mut all_descriptions, top_module_name)?
    } else {
        None
    };
    let top_module_name = vhdl_top.as_deref().or(top_module_name);
    let isolated_ports = upf::inject_with_isolation(&mut all_descriptions, top_module_name)?;
    let _oom_prepare = oom_trace::scope("prepare definitions", "", "", "");
    // Generated text and token batches have been dropped at this boundary.
    // Return their unused pages before allocating the definition indexes.
    release_free_memory();
    oom_trace::checkpoint("prepare.memory_released", &[]);
    let _name_registry = shared_names::registry_scope();
    let _declaration_order_scope = elaborate::declaration_order_scope();
    // Every elaboration starts from the same state, whatever the thread
    // elaborated before (§23.11 binds elaborate a design twice).
    elaborate::reset_const_eval_snapshots();
    param_override_lists::reset_redefined_modules();
    // Array defaults are needed through the final bind/parameter passes,
    // including elaboration of the compilation-unit and top scopes.
    let _array_param_scope = elaborate::array_params::scope();
    // Effective per-module timescale, unifying `\`timescale` directives (from
    // the preprocessor) with in-body `timeunit`/`timeprecision` declarations
    // (§3.14.2). A `timeunit` decl was previously ignored here, so its module's
    // delays were never scaled — `#5` in a `timeunit 1us` module ran as 5 ns.
    // Precedence, highest first (implementation-defined --module-timescale
    // extension): local timeunit/timeprecision decl > active `\`timescale`
    // directive > named --module-timescale > global --module-timescale >
    // 1 ns / 1 ns default. The command-line forms never override an explicit
    // source-level timescale (a local decl OR an active directive).
    // §26.3: a type name declared by two packages (or a package and $unit / a
    // module) gets its package-qualified spelling before anything keys the
    // flat per-design type tables by it (#300).
    oom_trace::checkpoint("prepare.body_types.begin", &[]);
    body_type_params::normalize(&mut all_descriptions);
    body_const_params::inline(&mut all_descriptions);
    oom_trace::checkpoint("prepare.body_types.ready", &[]);
    pkg_scope::qualify_colliding_package_types(&mut all_descriptions)?;
    oom_trace::checkpoint("prepare.package_types.ready", &[]);
    // §6.6.7: the compilation-unit and package nettypes, whose nets keep a
    // delay in the type's argument list for the delay rewrite to scale.
    {
        let mut names = crate::hasher::HashSet::default();
        for desc in &all_descriptions {
            match desc {
                ast::Description::PackageItem(ast::decl::PackageItem::Nettype(n)) => {
                    names.insert(n.name.name.clone());
                }
                ast::Description::Package(p) => {
                    for item in &p.items {
                        if let ast::decl::PackageItem::Nettype(n) = item {
                            // A colliding name already carries its package.
                            if !n.name.name.contains("::") {
                                names.insert(format!("{}::{}", p.name.name, n.name.name));
                            }
                            names.insert(n.name.name.clone());
                        }
                    }
                }
                _ => {}
            }
        }
        elaborate::set_design_nettype_names(names);
    }
    // §8.25.1: the parameterized classes whose typedefs name a member of a
    // type parameter, for `Cls#(args)::t` lookups.
    elaborate::class_scope_types::install(&all_descriptions);
    pkg_scope::stamp_automatic_subroutines(&mut all_descriptions);
    oom_trace::checkpoint("prepare.automatic.ready", &[]);
    scope_tree::build_design(&mut all_descriptions);
    oom_trace::checkpoint("prepare.scope_tree.ready", &[]);
    let cli = module_timescale_cli();
    let lib_cli = library_cli_cell().lock().unwrap().clone();
    elaborate::set_elab_library_sources(Default::default());
    clear_adopted_libs();
    // §3.14, §22.7: discover adopted library definitions before choosing the
    // global precision. An unused library definition must not refine the tick.
    let (mut library_defs, library_timescales) =
        if !lib_cli.lib_dirs.is_empty() || !lib_cli.lib_files.is_empty() {
            resolve_library_modules(&all_descriptions, include_dirs, lib_macros, &lib_cli)?
        } else {
            Default::default()
        };
    // Deterministic: `module_timescale_exp` is filled by walking this map,
    // and its serialized order follows the order entries are inserted in.
    let mut eff_ts: crate::hasher::HashMap<String, (f64, f64)> = crate::hasher::HashMap::default();
    let mut named_matched: std::collections::HashSet<String> = std::collections::HashSet::new();
    // §3.14.2.2 — track modules that carry NO `timescale (no source-level
    // decl, no preceding directive, no CLI override) so a mixed design (some
    // modules timed, some not) can be warned about after the pass.
    let mut any_explicit_ts = false;
    let mut modules_without_ts: Vec<String> = Vec::new();
    // §3.14.2.3: `timeunit`/`timeprecision` at COMPILATION-UNIT scope — parsed
    // as Description::TimeunitsDecl but previously dropped entirely, so
    // `timeunit 1ns; timeprecision 10ps;` before a module left the design on
    // the 1 ns default tick and `#78.1ps` collapsed to 0. Track it sticky, in
    // source order, as the fallback for modules with no timescale of their
    // own.
    let mut unit_scope_ts: (Option<i32>, Option<i32>) = (None, None);
    // §3.14.2.3(a): a nested module/interface definition inherits the time
    // unit (and, by the same precedence, the time precision) of the enclosing
    // definition; its own declaration overrides the inherited field. Nested
    // definitions are hoisted under the qualified key `<parent>::<inner>`
    // (see `hoist_nested` below), so register that key here — without an
    // entry they fell back to the global tick as both unit and precision and
    // their delays scaled by the tick (a `#2` under an enclosing 1ns/1ps ran
    // 2ps). Registering before the tick is chosen also lets a nested
    // definition's own finer precision refine the global tick (§3.14.2.3).
    fn register_nested_timescales(
        items: &[ast::decl::ModuleItem],
        parent: &str,
        parent_exp: (i32, i32),
        force: Option<(i32, i32)>,
        eff_ts: &mut crate::hasher::HashMap<String, (f64, f64)>,
    ) {
        use ast::decl::ModuleItem;
        for item in items {
            match item {
                ModuleItem::NestedModule(inner) => {
                    let mut local_u: Option<i32> = None;
                    let mut local_p: Option<i32> = None;
                    for it in &inner.items {
                        if let ModuleItem::TimeunitsDecl(td) = it {
                            if let Some(u) = &td.unit {
                                local_u = Some(elaborate::time_literal_to_exp(u));
                            }
                            if let Some(p) = &td.precision {
                                local_p = Some(elaborate::time_literal_to_exp(p));
                            }
                        }
                    }
                    let exp = force.unwrap_or((
                        local_u.unwrap_or(parent_exp.0),
                        local_p.unwrap_or(parent_exp.1),
                    ));
                    let key = format!("{}::{}", parent, inner.name.name);
                    eff_ts.insert(
                        key.clone(),
                        (elaborate::exp_to_secs(exp.0), elaborate::exp_to_secs(exp.1)),
                    );
                    register_nested_timescales(&inner.items, &key, exp, force, eff_ts);
                }
                ModuleItem::GenerateRegion(gr) => {
                    register_nested_timescales(&gr.items, parent, parent_exp, force, eff_ts)
                }
                ModuleItem::GenerateIf(gi) => {
                    for (_, branch) in &gi.branches {
                        register_nested_timescales(branch, parent, parent_exp, force, eff_ts);
                    }
                }
                ModuleItem::GenerateCase(gc) => {
                    for arm in &gc.arms {
                        register_nested_timescales(&arm.items, parent, parent_exp, force, eff_ts);
                    }
                }
                ModuleItem::GenerateFor(gf) => {
                    register_nested_timescales(&gf.items, parent, parent_exp, force, eff_ts)
                }
                _ => {}
            }
        }
    }
    for desc in &all_descriptions {
        if let ast::Description::TimeunitsDecl(td) = desc {
            if let Some(u) = &td.unit {
                unit_scope_ts.0 = Some(elaborate::time_literal_to_exp(u));
            }
            if let Some(p) = &td.precision {
                unit_scope_ts.1 = Some(elaborate::time_literal_to_exp(p));
            }
        }
        // §3.14.2: a `timescale governs every design element it precedes, not
        // just modules. An INTERFACE's tasks (a BFM's drive/sample routines)
        // and a PROGRAM's blocks carry `#` delays and read `$realtime` exactly
        // like module items do, but only modules were ever entered into the
        // effective-timescale map — so an interface's delays stayed raw ticks
        // and its `$realtime` reported the wrong unit. The preprocessor already
        // records interfaces and programs in `module_timescales`
        // (`design_element_name` covers module/interface/program/package), so
        // they only had to be walked here.
        let ts_target: Option<(&String, &Vec<ast::decl::ModuleItem>)> = match desc {
            ast::Description::Module(m) => Some((&m.name.name, &m.items)),
            ast::Description::Interface(i) => Some((&i.name.name, &i.items)),
            ast::Description::Program(p) => Some((&p.name.name, &p.items)),
            _ => None,
        };
        if let Some((name, ts_items)) = ts_target {
            // Explicit source-level declarations.
            let mut local_u: Option<i32> = None;
            let mut local_p: Option<i32> = None;
            for it in ts_items {
                if let ast::decl::ModuleItem::TimeunitsDecl(td) = it {
                    if let Some(u) = &td.unit {
                        local_u = Some(elaborate::time_literal_to_exp(u));
                    }
                    if let Some(p) = &td.precision {
                        local_p = Some(elaborate::time_literal_to_exp(p));
                    }
                }
            }
            let directive = module_timescales
                .get(name)
                .map(|&(u, p)| (elaborate::secs_to_exp(u), elaborate::secs_to_exp(p)));
            // A `\`timescale` that STUCK across from a prior file (inherited) is
            // NOT the module's own source-level timescale. `--module-timescale`
            // may override such an inheritance; only a local `timeunit` decl or a
            // directive in the module's OWN file is truly "explicit source-level"
            // and wins over the CLI.
            let directive_own_file = directive.is_some() && module_ts_own_file.contains(name);
            let own_explicit = local_u.is_some() || local_p.is_some() || directive_own_file;
            let named = cli.named.get(name).copied();
            let cli_ts = named.or(cli.global);
            if named.is_some() {
                named_matched.insert(name.clone());
            }
            if cli.force.is_some() {
                // Uniform by construction: nothing to warn about.
            } else if own_explicit {
                any_explicit_ts = true;
            } else if directive.is_none() && cli_ts.is_none() {
                // Genuinely no timescale anywhere (own or inherited) and no CLI.
                modules_without_ts.push(name.clone());
            }

            let eff_exp: Option<(i32, i32)> = if let Some(f) = cli.force {
                // `-override_timescale` replaces every source-level and
                // command-line timescale.
                Some(f)
            } else if own_explicit {
                // A local decl overrides the (own-file) directive field by field;
                // a missing field falls back to the directive, then to 1 ns.
                let (du, dp) = directive.unwrap_or((-9, -9));
                let u = local_u.unwrap_or(du);
                let p = local_p.unwrap_or(dp);
                if named.is_some() && cli.force.is_none() {
                    eprintln!(
                        "[warn] --module-timescale for module '{}' ignored; it has an explicit source-level timescale",
                        name
                    );
                }
                Some((u, p))
            } else if unit_scope_ts.0.is_some() || unit_scope_ts.1.is_some() {
                // §3.14.2.3 compilation-unit-scope decl: source-explicit, so
                // it outranks the CLI and inherited directives.
                let u = unit_scope_ts.0.unwrap_or(-9);
                let p = unit_scope_ts.1.unwrap_or(unit_scope_ts.0.unwrap_or(-9));
                any_explicit_ts = true;
                Some((u, p))
            } else if let Some(ts) = cli_ts {
                // --module-timescale supplies the timescale, OVERRIDING any
                // directive merely inherited (sticky) from a prior file.
                Some(ts)
            } else {
                // No CLI: keep a cross-file-inherited directive (single-compilation-
                // unit sticky behavior) when present; else the tool default
                // (§3.14.2.2 leaves it tool-defined): 1ns/1ns, the unit the
                // reference simulator applies, so an untimed module's `#1` and
                // `$realtime` both count nanoseconds. (1ps/1ps was tried on
                // 2026-09-04: testbenches that mix bare `#10` clocks with
                // absolute `3000ns` literals then ran 1000x more clock cycles,
                // 10x slower, and no longer matched the reference.)
                directive.or(Some((-9, -9)))
            };
            if let Some((u, p)) = eff_exp {
                eff_ts.insert(
                    name.clone(),
                    (elaborate::exp_to_secs(u), elaborate::exp_to_secs(p)),
                );
                register_nested_timescales(ts_items, name, (u, p), cli.force, &mut eff_ts);
            }
        }
    }
    for (name, def) in &library_defs {
        let items = match def {
            SourceDefinition::Module(m) => &m.items,
            SourceDefinition::Interface(i) => &i.items,
            SourceDefinition::Program(p) => &p.items,
            _ => continue,
        };
        let named = cli.named.get(name).copied();
        if named.is_some() {
            named_matched.insert(name.clone());
        }
        let directive = library_timescales.get(name).copied();
        let mut unit = None;
        let mut precision = None;
        for item in items {
            if let ast::decl::ModuleItem::TimeunitsDecl(td) = item {
                if let Some(value) = &td.unit {
                    unit = Some(elaborate::time_literal_to_exp(value));
                }
                if let Some(value) = &td.precision {
                    precision = Some(elaborate::time_literal_to_exp(value));
                }
            }
        }
        let explicit = directive.is_some() || unit.is_some() || precision.is_some();
        let effective = cli.force.or_else(|| {
            if explicit {
                let (du, dp) = directive.unwrap_or((-9, -9));
                Some((unit.unwrap_or(du), precision.unwrap_or(dp)))
            } else {
                named.or(cli.global)
            }
        });
        if let Some((u, p)) = effective {
            eff_ts.insert(name.clone(), (elaborate::exp_to_secs(u), elaborate::exp_to_secs(p)));
            register_nested_timescales(items, name, (u, p), cli.force, &mut eff_ts);
        }
    }
    // §3.14.2.2 — a design that MIXES timed and untimed modules is a common
    // source of surprise (the untimed module falls back to the default unit).
    // Warn once per untimed module, but only in the mixed case (a fully
    // untimed design has a uniform default and needs no warning).
    if any_explicit_ts {
        for name in &modules_without_ts {
            eprintln!(
                "[warn] module '{}' has no timescale directive; defaulting its timescale to 1ns/1ns",
                name
            );
        }
    }
    // §10: warn on a named assignment that matched no module definition.
    let mut unmatched: Vec<_> = cli.named.keys().filter(|name| !named_matched.contains(*name)).collect();
    unmatched.sort_unstable();
    for name in unmatched {
        eprintln!("[warn] --module-timescale did not match module '{}'", name);
    }

    // Global simulation tick = the finest precision across the design
    // (default 1 ns). All module delays are then pre-scaled to this unit.
    let tick_s = eff_ts.values().map(|&(_, p)| p).fold(1e-9_f64, f64::min);
    let mut module_timescale_exp: crate::hasher::HashMap<String, (i32, i32)> =
        crate::hasher::HashMap::default();
    for (n, &(u, p)) in &eff_ts {
        module_timescale_exp.insert(
            n.clone(),
            (elaborate::secs_to_exp(u), elaborate::secs_to_exp(p)),
        );
    }
    // IEEE 1800-2023 §8.17: constructor argument forwarding, on the parsed
    // declarations themselves, before the registries below share them.
    elaborate::constructor_forwarding::forward(&mut all_descriptions)?;
    let mut definitions: crate::hasher::HashMap<String, SourceDefinition> =
        crate::hasher::HashMap::default();
    // §3.13/§23.2: a module and a CLASS may legally share a name — they live in
    // different namespaces (hierarchy vs data type), as the reference
    // simulator accepts (`class test` + `module test`). The single
    // name-keyed `definitions` map cannot hold both, and the module (needed
    // for top-module detection/instantiation) overwrites the class, silently
    // dropping its factory/type registration. Keep every top-level (compilation
    // unit scope) class in a separate registry keyed by its class name so it
    // can always be re-registered into `elab.classes` regardless of a
    // same-named module.
    let mut class_defs: crate::hasher::HashMap<String, Rc<ast::decl::ClassDeclaration>> =
        crate::hasher::HashMap::default();
    // §3.13/§6.18: the same collision applies to TYPEDEFs — a typedef is a
    // compilation-unit-scope DATA type and legally coexists with a same-named
    // hierarchy kind (module/interface/program/package/UDP), but the single
    // name-keyed `definitions` map gives the slot to the hierarchy kind.
    // Keep every top-level typedef in its own registry so it can always be
    // re-registered into `elab.typedef_types` regardless of a same-named
    // hierarchy declaration (the reference resolves `typedef base shared;`
    // + `module shared;` to the typedef for a `shared h;` handle value).
    let mut typedef_defs: crate::hasher::HashMap<String, Rc<ast::decl::TypedefDeclaration>> =
        crate::hasher::HashMap::default();
    let mut top_module = None;
    // Source position of each module/interface/program declaration: several
    // auto-detected tops elaborate in this order, as the reference does.
    let mut def_source_pos: crate::hasher::HashMap<String, usize> =
        crate::hasher::HashMap::default();
    // When the design has multiple uninstantiated top-level modules, this
    // holds their names so that — after elaboration of the synthetic
    // `__xezim_multi_top` wrapper — each one's module-local static
    // declarations (classes/typedefs) can be hoisted into the global table
    // exactly as they would be if that module alone were the root. Empty for
    // single-top designs (no hoisting needed, no behaviour change).
    let mut multi_top_modules: Vec<String> = Vec::new();
    let mut top_level_imports = Vec::new();
    let mut top_level_lets = Vec::new();
    let mut top_level_functions: Vec<ast::decl::FunctionDeclaration> = Vec::new();
    let mut top_level_tasks: Vec<ast::decl::TaskDeclaration> = Vec::new();
    let mut early_unit_methods: Vec<(String, String, ast::Span)> = Vec::new();
    let mut top_level_nettypes: Vec<ast::decl::NettypeDeclaration> = Vec::new();
    // §35.5.4: a compilation-unit `import "DPI-C"` is visible in every
    // module of the unit, exactly like a $unit function — it was the one
    // $unit declaration kind never injected, so `add(1, 2)` was undeclared.
    let mut top_level_dpi_imports: Vec<ast::decl::DPIImport> = Vec::new();
    // Likewise `export "DPI-C" function f;` at $unit: the exported
    // subroutine is injected as a $unit function already; the export
    // directive must follow it so the symbol is published.
    let mut top_level_dpi_exports: Vec<ast::decl::DPIExport> = Vec::new();
    let mut top_level_params: Vec<ast::decl::ParameterDeclaration> = Vec::new();
    let mut top_level_vars: Vec<ast::decl::DataDeclaration> = Vec::new();
    let mut top_level_nets: Vec<ast::decl::NetDeclaration> = Vec::new();
    // §19.3 $unit-scope covergroups, injected into every module like the
    // $unit subroutines.
    let mut top_level_covergroups: Vec<ast::decl::CovergroupDeclaration> = Vec::new();
    // §3.12.1, A.1.11: `$unit` property and sequence declarations (#653).
    let mut top_level_assertion_decls: Vec<ast::decl::ModuleItem> = Vec::new();
    let mut top_level_binds: Vec<ast::decl::BindDirective> = Vec::new();
    // §18.5.1 $unit-scope out-of-class constraint definitions (class, name).
    let mut top_level_ooc_constraints: Vec<(String, String, Vec<ast::decl::ConstraintItem>)> =
        Vec::new();
    // §3.14.2.3: sticky compilation-unit timeunit/timeprecision, tracked in
    // source order through THIS loop so classes / $unit subroutines /
    // packages pick up the scope timescale in force at their declaration
    // (ivtest br1003a-d). Mirrors the eff_ts walk above.
    let mut cu_ts_defs: (Option<i32>, Option<i32>) = (None, None);
    for desc in all_descriptions {
        if let ast::Description::TimeunitsDecl(td) = &desc {
            if let Some(u) = &td.unit {
                cu_ts_defs.0 = Some(elaborate::time_literal_to_exp(u));
            }
            if let Some(p) = &td.precision {
                cu_ts_defs.1 = Some(elaborate::time_literal_to_exp(p));
            }
        }
        let cu_scope_ts: Option<(i32, i32)> = if let Some(f) = cli.force {
            Some(f)
        } else if cu_ts_defs.0.is_some() || cu_ts_defs.1.is_some() {
            let u = cu_ts_defs.0.unwrap_or(-9);
            let p = cu_ts_defs.1.unwrap_or(u);
            Some((u, p))
        } else {
            None
        };
        // §3.14.2.3: the time unit of a scope that is never instantiated (a
        // package, a `$unit` class or subroutine). Its delays, time literals
        // and `$time` are all rewritten to it here: at run time only the
        // calling module's unit is known.
        let untimed_scope_exp = |recorded: Option<(f64, f64)>| -> (i32, i32) {
            cu_scope_ts.unwrap_or_else(|| {
                let (u, p) = untimed_scope_secs(recorded, cli.global);
                (elaborate::secs_to_exp(u), elaborate::secs_to_exp(p))
            })
        };
        let decl_name = match &desc {
            ast::Description::Module(m) => Some(&m.name.name),
            ast::Description::Interface(i) => Some(&i.name.name),
            ast::Description::Program(p) => Some(&p.name.name),
            _ => None,
        };
        if let Some(n) = decl_name {
            let pos = def_source_pos.len();
            def_source_pos.entry(n.clone()).or_insert(pos);
        }
        match desc {
            ast::Description::Module(mut m) => {
                // §23.4: give each nested definition a unique key and
                // resolve local instantiations before flattening the scopes.
                fn bind_nested_types(
                    items: &mut [ast::decl::ModuleItem],
                    local: &crate::hasher::HashMap<String, String>,
                ) {
                    use ast::decl::ModuleItem;
                    let rename = |id: &mut ast::Identifier| {
                        if let Some(key) = local.get(&id.name) {
                            id.name.clone_from(key);
                        }
                    };
                    for item in items {
                        match item {
                            ModuleItem::ModuleInstantiation(i) => rename(&mut i.module_name),
                            ModuleItem::Bind(b) => rename(&mut b.instantiation.module_name),
                            ModuleItem::GenerateRegion(g) => bind_nested_types(&mut g.items, local),
                            ModuleItem::GenerateFor(g) => bind_nested_types(&mut g.items, local),
                            ModuleItem::GenerateIf(g) => {
                                for (_, branch) in &mut g.branches {
                                    bind_nested_types(branch, local);
                                }
                            }
                            ModuleItem::GenerateCase(g) => {
                                for arm in &mut g.arms {
                                    bind_nested_types(&mut arm.items, local);
                                }
                            }
                            _ => {}
                        }
                    }
                }

                fn hoist_nested(
                    m: &mut ast::module::ModuleDeclaration,
                    inherited: &crate::hasher::HashMap<String, String>,
                    out: &mut Vec<ast::module::ModuleDeclaration>,
                ) {
                    if !m.items.iter().any(|item| matches!(item, ast::decl::ModuleItem::NestedModule(_))) {
                        if !inherited.is_empty() {
                            bind_nested_types(&mut m.items, inherited);
                        }
                        return;
                    }
                    let mut local = inherited.clone();
                    for item in &m.items {
                        if let ast::decl::ModuleItem::NestedModule(inner) = item {
                            let name = &inner.name.name;
                            local.insert(name.clone(), format!("{}::{name}", m.name.name));
                        }
                    }
                    bind_nested_types(&mut m.items, &local);
                    // §23.4: "Nested modules with no ports that are not
                    // explicitly instantiated shall be implicitly
                    // instantiated once with an instance name identical to
                    // the module name. Otherwise, if they have ports and
                    // are not explicitly instantiated, they are ignored."
                    // The hoisted definition alone must not run: synthesize
                    // the implicit instance for the portless form here, in
                    // the enclosing module, and keep every nested
                    // definition out of the top-level candidates below.
                    let mut explicit = std::collections::HashSet::new();
                    collect_instantiated_modules(&m.items, &mut explicit);
                    let mut kept = Vec::with_capacity(m.items.len());
                    for item in m.items.drain(..) {
                        if let ast::decl::ModuleItem::NestedModule(inner) = item {
                            let mut inner = *inner;
                            let plain_name = inner.name.name.clone();
                            inner.lexical_parent = Some(m.name.name.clone());
                            inner.name.name = local[&inner.name.name].clone();
                            let portless = matches!(
                                &inner.ports,
                                ast::module::PortList::Empty
                            ) || matches!(
                                &inner.ports,
                                ast::module::PortList::Ansi(p) if p.is_empty()
                            ) || matches!(
                                &inner.ports,
                                ast::module::PortList::NonAnsi(p) if p.is_empty()
                            );
                            if portless
                                && inner.kind != ast::module::ModuleKind::Interface
                                && !explicit.contains(&inner.name.name)
                            {
                                kept.push(ast::decl::ModuleItem::ModuleInstantiation(
                                    ast::decl::ModuleInstantiation {
                                        strength: None,
                                        module_name: ast::Identifier {
                                            name: inner.name.name.clone(),
                                            span: inner.span,
                                        },
                                        params: None,
                                        instances: vec![ast::decl::HierarchicalInstance {
                                            decl: crate::ast::binding::Bound::UNSET,
                                            name: ast::Identifier {
                                                name: plain_name,
                                                span: inner.span,
                                            },
                                            dimensions: vec![],
                                            connections: vec![],
                                            gen_indices: vec![],
                                            span: inner.span,
                                        }],
                                        scope: None,
                                        span: inner.span,
                                    },
                                ));
                            }
                            hoist_nested(&mut inner, &local, out);
                            out.push(inner);
                        } else {
                            kept.push(item);
                        }
                    }
                    m.items = kept;
                }
                let mut nested: Vec<ast::module::ModuleDeclaration> = Vec::new();
                hoist_nested(&mut m, &crate::hasher::HashMap::default(), &mut nested);
                for n in nested {
                    let nname = n.name.name.clone();
                    let (unit_s, prec_s) = eff_ts.get(&nname).copied().unwrap_or((tick_s, tick_s));
                    let mut n = n;
                    elaborate::rewrite_module_delays_pub(&mut n.items, unit_s, prec_s, tick_s);
                    elaborate::scope_time_param_ports_pub(&mut n.params, unit_s, prec_s);
                    // A.1.4, §25.3: a nested interface declaration is an
                    // interface definition, visible in its enclosing module.
                    if n.kind == ast::module::ModuleKind::Interface {
                        note_if_redefined(&definitions, &nname, "interface");
                        let i = ast::module::InterfaceDeclaration {
                            default_net_type: n.default_net_type,
                            lexical_parent: n.lexical_parent,
                            attrs: n.attrs,
                            lifetime: n.lifetime,
                            name: n.name,
                            params: n.params,
                            ports: n.ports,
                            items: n.items,
                            let_sampled_usage_spans: n.let_sampled_usage_spans,
                            endlabel: n.endlabel,
                            span: n.span,
                        };
                        definitions.insert(nname, SourceDefinition::Interface(Rc::new(i)));
                        continue;
                    }
                    note_if_redefined(&definitions, &nname, "module");
                    definitions.insert(nname, SourceDefinition::Module(Rc::new(n)));
                }
                let name = m.name.name.clone();
                // The reference simulator ACCEPTS a definitions-namespace
                // redefinition with a warning and the LAST definition wins.
                // Rejecting broke multi-file flows that deliberately override a
                // module/interface. A class/package/typedef with the SAME name
                // is legal (§3.13: separate namespaces), so `note_if_redefined`
                // matches only module/interface/program/primitive.
                note_if_redefined(&definitions, &name, "module");
                // Pre-scale this module's delays from its own timeunit to the
                // global tick (no-op when both are 1 ns).
                // Every module's delays are pre-scaled to the global tick, even
                // those with no explicit or CLI timescale — the simulator
                // consumes tick-denominated delays. A module with no effective
                // timescale uses the tick unit, making the rewrite a numeric
                // no-op but still converting the delay form.
                let (unit_s, prec_s) = eff_ts.get(&name).copied().unwrap_or((tick_s, tick_s));
                elaborate::rewrite_module_delays_pub(&mut m.items, unit_s, prec_s, tick_s);
                elaborate::scope_time_param_ports_pub(&mut m.params, unit_s, prec_s);
                top_module = Some(name.clone());
                definitions.insert(name, SourceDefinition::Module(Rc::new(m)));
            }
            ast::Description::Interface(i) => {
                let name = i.name.name.clone();
                // Interface items ARE `ModuleItem`s, so the module walker
                // applies unchanged; the effective timescale now exists for
                // interfaces too (see the ts_target walk above).
                let (unit_s, prec_s) = eff_ts.get(&name).copied().unwrap_or((tick_s, tick_s));
                let mut i = i;
                elaborate::rewrite_module_delays_pub(&mut i.items, unit_s, prec_s, tick_s);
                elaborate::scope_time_param_ports_pub(&mut i.params, unit_s, prec_s);
                note_if_redefined(&definitions, &name, "interface");
                definitions.insert(name, SourceDefinition::Interface(Rc::new(i)));
            }
            ast::Description::Program(mut p) => {
                let name = p.name.name.clone();
                // A program's delays scale like a module's; the pass never
                // visited programs, so `#7` in one ran at zero time.
                let (unit_s, prec_s) = eff_ts.get(&name).copied().unwrap_or((tick_s, tick_s));
                elaborate::rewrite_module_delays_pub(&mut p.items, unit_s, prec_s, tick_s);
                elaborate::scope_time_param_ports_pub(&mut p.params, unit_s, prec_s);
                top_module = Some(name.clone());
                note_if_redefined(&definitions, &name, "program");
                definitions.insert(name, SourceDefinition::Program(Rc::new(p)));
            }
            ast::Description::Class(mut c) => {
                let (u, p) = untimed_scope_exp(module_timescales.get("$unit").copied());
                elaborate::rewrite_class_time_semantics(&mut c, u, p, tick_s);
                let name = c.name.name.clone();
                let rc = Rc::new(c);
                // Always keep the class in its own registry so a same-named
                // module cannot clobber it (see `class_defs`). Into
                // `definitions` it goes ONLY when the name is free of a
                // hierarchy kind (module/interface/program/UDP) — a class and a
                // module may share a name (§3.13), and if the module came
                // first we must not evict it from the name-keyed slot the
                // top-module/instantiation walkers rely on. In that case the
                // registration below restores the class into `elab.classes`.
                class_defs.insert(name.clone(), rc.clone());
                match definitions.get(&name) {
                    Some(SourceDefinition::Module(_))
                    | Some(SourceDefinition::Interface(_))
                    | Some(SourceDefinition::Program(_))
                    | Some(SourceDefinition::Udp(_)) => {}
                    _ => {
                        definitions.insert(name, SourceDefinition::Class(rc));
                    }
                }
            }
            ast::Description::Package(mut p) => {
                let name = p.name.name.clone();
                // Packages are not in `eff_ts` (that walk covers instantiable
                // elements); the preprocessor records the directive in effect
                // at the package, else the compilation unit's first one.
                let (mut u, mut pr) = untimed_scope_exp(
                    module_timescales
                        .get(&name)
                        .or_else(|| module_timescales.get("$unit"))
                        .copied(),
                );
                // A `timeunit`/`timeprecision` declared IN the package wins
                // (§3.14.2.2), but not over `-override_timescale`.
                for item in p.items.iter().filter(|_| cli.force.is_none()) {
                    if let ast::decl::PackageItem::TimeunitsDecl(td) = item {
                        if let Some(t) = &td.unit {
                            u = elaborate::time_literal_to_exp(t);
                        }
                        if let Some(t) = &td.precision {
                            pr = elaborate::time_literal_to_exp(t);
                        }
                    }
                }
                elaborate::rewrite_package_time_semantics(&mut p.items, u, pr, tick_s);
                definitions.insert(name, SourceDefinition::Package(Rc::new(p)));
            }
            ast::Description::TypedefDecl(t) => {
                let name = t.name.name.clone();
                // §6.18: a bare forward typedef (`typedef name;`) must not
                // displace a real definition of the same name — `typedef_test_0`
                // restates the forward name after the full `typedef int name;`.
                // Forward → insert only if absent; real → keep the first real
                // definition (for cross-file identical typedefs).
                if t.forward {
                    // A bare forward typedef (`typedef name;`) is a placeholder;
                    // it must not displace a real definition of the same name —
                    // `definitions.entry().or_insert` leaves a prior real entry
                    // in place. A placeholder has no entity to preserve across a
                    // hierarchy-name clash (only REAL typedefs do — they are
                    // recorded in `typedef_defs` below).
                    definitions
                        .entry(name)
                        .or_insert_with(|| SourceDefinition::Typedef(Rc::new(t)));
                } else if !matches!(t.data_type, ast::types::DataType::Void(_))
                    && typedef_defs
                        .get(&name)
                        .is_some_and(|prev| !matches!(prev.data_type, ast::types::DataType::Void(_)))
                {
                    // An identical cross-file typedef already filled this slot;
                    // keep the first definition.
                } else {
                    // Real typedef: keep it in the dedicated registry so a
                    // same-named hierarchy kind (module/interface/program/
                    // package/UDP) that later takes the `definitions` slot
                    // can't erase it (see `typedef_defs`). Mirrors the class
                    // guard: into the name-keyed `definitions` map it goes
                    // ONLY when the name is free of a hierarchy-kind slot the
                    // instantiation/type walkers rely on (§3.13 data vs
                    // hierarchy namespaces are separate).
                    typedef_defs.insert(name.clone(), Rc::new(t.clone()));
                    match definitions.get(&name) {
                        Some(SourceDefinition::Module(_))
                        | Some(SourceDefinition::Interface(_))
                        | Some(SourceDefinition::Program(_))
                        | Some(SourceDefinition::Udp(_)) => {}
                        _ => {
                            definitions.insert(name, SourceDefinition::Typedef(Rc::new(t)));
                        }
                    }
                }
            }
            ast::Description::ImportDecl(id) => {
                top_level_imports.push(id);
            }
            ast::Description::PackageItem(ast::decl::PackageItem::Checker(c)) => {
                // §17.2: stamp the checker's own redefined default
                // clocking onto its assertions before lowering it to a
                // module definition; the stamped clock's formal names
                // are rewritten to the actuals at instantiation, and a
                // §17.5 procedure-inferred clock overwrites it there.
                let mut items = c.items;
                elaborate::checker_apply_clock_context(&mut items);
                let m = ast::module::ModuleDeclaration {
                    default_net_type: Some(ast::types::NetType::Wire),
                    lexical_parent: None,
                    attrs: Vec::new(),
                    kind: ast::module::ModuleKind::Module,
                    lifetime: None,
                    name: c.name,
                    params: Vec::new(),
                    ports: c.ports,
                    items,
                    let_sampled_usage_spans: Vec::new(),
                    endlabel: c.endlabel,
                    span: c.span,
                };
                let name = m.name.name.clone();
                definitions.insert(name, SourceDefinition::Module(Rc::new(m)));
            }
            ast::Description::PackageItem(ast::decl::PackageItem::Let(l)) => {
                top_level_lets.push(*l);
            }
            ast::Description::PackageItem(ast::decl::PackageItem::Function(mut f)) => {
                if let Some(head) = f.name.scopes.first()
                    && !class_defs.contains_key(head.name.name.as_str())
                {
                    early_unit_methods.push((
                        head.name.name.clone(),
                        f.name.name.name.clone(),
                        f.span,
                    ));
                }
                let (u, p) = untimed_scope_exp(module_timescales.get("$unit").copied());
                elaborate::scope_time_port_defaults(&mut f.ports, u, p);
                elaborate::rewrite_scope_time_semantics(&mut f.items, u, p, tick_s);
                top_level_functions.push(*f);
            }
            ast::Description::PackageItem(ast::decl::PackageItem::Task(mut t)) => {
                if let Some(head) = t.name.scopes.first()
                    && !class_defs.contains_key(head.name.name.as_str())
                {
                    early_unit_methods.push((
                        head.name.name.clone(),
                        t.name.name.name.clone(),
                        t.span,
                    ));
                }
                let (u, p) = untimed_scope_exp(module_timescales.get("$unit").copied());
                elaborate::scope_time_port_defaults(&mut t.ports, u, p);
                elaborate::rewrite_scope_time_semantics(&mut t.items, u, p, tick_s);
                top_level_tasks.push(*t);
            }
            ast::Description::PackageItem(ast::decl::PackageItem::Nettype(n)) => {
                top_level_nettypes.push(*n);
            }
            ast::Description::PackageItem(ast::decl::PackageItem::DPIImport(di)) => {
                top_level_dpi_imports.push(*di);
            }
            ast::Description::DPIImport(di) => {
                top_level_dpi_imports.push(di);
            }
            ast::Description::DPIExport(e) => {
                top_level_dpi_exports.push(e);
            }
            ast::Description::PackageItem(ast::decl::PackageItem::DPIExport(e)) => {
                top_level_dpi_exports.push(*e);
            }
            // §3.14.2.3, §5.8: compilation-unit declarations are in the
            // compilation unit's time unit, like its subroutines (#1689).
            ast::Description::PackageItem(ast::decl::PackageItem::Parameter(mut pd)) => {
                let (u, p) = untimed_scope_exp(module_timescales.get("$unit").copied());
                elaborate::scope_time_param_decl(&mut pd, u, p);
                top_level_params.push(pd);
            }
            ast::Description::PackageItem(ast::decl::PackageItem::Data(mut d)) => {
                let (u, p) = untimed_scope_exp(module_timescales.get("$unit").copied());
                elaborate::scope_time_data_decl(&mut d, u, p);
                top_level_vars.push(d);
            }
            // §6.7 / §10.3.1: keep net kind, strengths, delays and continuous
            // declaration assignments when hoisting compilation-unit storage.
            ast::Description::PackageItem(ast::decl::PackageItem::Net(n)) => {
                top_level_nets.push(n);
            }
            ast::Description::PackageItem(ast::decl::PackageItem::Covergroup(cg)) => {
                top_level_covergroups.push(*cg);
            }
            ast::Description::PackageItem(ast::decl::PackageItem::Property(pd)) => {
                top_level_assertion_decls.push(ast::decl::ModuleItem::PropertyDeclaration(pd));
            }
            ast::Description::PackageItem(ast::decl::PackageItem::Sequence(sd)) => {
                top_level_assertion_decls.push(ast::decl::ModuleItem::SequenceDeclaration(sd));
            }
            ast::Description::Bind(b) => {
                top_level_binds.push(b);
            }
            ast::Description::OutOfClassConstraint {
                class_name,
                constraint_name,
                items,
            } => {
                top_level_ooc_constraints.push((class_name, constraint_name, items));
            }
            ast::Description::Udp(u) => {
                // IEEE 1800-2017 §29: register the UDP in the definition map so
                // instantiations resolve to it (elaboration lowers each
                // instance into a runtime truth-table evaluator).
                let name = u.name.name.clone();
                // Mirror the historical behavior where a UDP parsed as an empty
                // `Description::Module` advanced the source-order `top_module`
                // cursor. A UDP is never a real hierarchy root, but keeping this
                // cursor identical preserves auto-top-detection: a following
                // heuristic re-selects a proper module/program candidate, and
                // leaving the cursor on a trailing UDP (an instantiated,
                // non-candidate name) correctly forces that heuristic instead of
                // pinning a trivial trailing program/package.
                note_if_redefined(&definitions, &name, "primitive");
                top_module = Some(name.clone());
                definitions.insert(name, SourceDefinition::Udp(Rc::new(u)));
            }
            _ => {}
        }
    }

    // §8.24: an out-of-block method body at compilation-unit ($unit) scope must
    // follow its class declaration in the unit.
    for (cls, method, span) in early_unit_methods {
        if class_defs.contains_key(&cls) {
            return Err(elaborate::tls_span_error(
                span,
                &format!(
                    "Out-of-block method '{cls}::{method}' appears before class '{cls}' is declared (IEEE 1800-2023 §8.24)"
                ),
            ));
        }
    }

    // Before binds clone any definition, so a specialized clone carries the
    // overridden default too.
    let mut param_override_hits = apply_param_overrides(&mut definitions, None)?;

    // §3.12.1/§6.5: source modules still have their own lexical items here.
    // Check before unit declarations are copied into their storage; source
    // spans are file-local and cannot identify that provenance after merging.
    elaborate::declaration_order_unit_types(&top_level_vars);
    {
        let mut defs: crate::hasher::HashMap<_, _> = definitions
            .iter()
            .map(|(name, def)| {
                let def = match def {
                    SourceDefinition::Module(m) => elaborate::Definition::Module(m),
                    SourceDefinition::Interface(i) => elaborate::Definition::Interface(i),
                    SourceDefinition::Program(p) => elaborate::Definition::Program(p),
                    SourceDefinition::Class(c) => elaborate::Definition::Class(c),
                    SourceDefinition::Package(p) => elaborate::Definition::Package(p),
                    SourceDefinition::Typedef(t) => elaborate::Definition::Typedef(t),
                    SourceDefinition::Udp(u) => elaborate::Definition::Udp(u),
                };
                (name.clone(), def)
            })
            .collect();
        // A class and a module may share a name (§3.13). Preserve the
        // class values without replacing the module's definition-map entry.
        for (name, class) in &class_defs {
            defs.insert(
                format!("$unit-class::{name}"),
                elaborate::Definition::Class(class),
            );
        }
        let first = top_module_name
            .or(top_module.as_deref())
            .and_then(|name| defs.get(name))
            .copied();
        elaborate::validate_module_data_declarations(first, Some(&defs), &top_level_imports)?;
    }

    // §13.4.3/§6.24.1: constant folding distinguishes a retained `$unit`
    // function from a function the module declares itself. §3.12.1: the
    // same sites mark the bare table entries that are `$unit` copies (of
    // functions AND tasks), for `%m` scope resolution.
    elaborate::set_unit_function_sites(
        top_level_functions
            .iter()
            .map(|f| (f.name.name.name.clone(), f.span.start, f.span.end))
            .chain(
                top_level_tasks
                    .iter()
                    .map(|t| (t.name.name.name.clone(), t.span.start, t.span.end)),
            )
            .collect(),
    );

    let mut unit_phase_t = std::time::Instant::now();
    // §3.12.1 / §8.24: a compilation-unit body is one declaration, not
    // part of every module. Retain all bodies in a known hierarchy root for
    // diagnostics and out-of-block method linking; other definitions need
    // only the bodies they reference, including transitive dependencies.
    // With several roots, the first in source order carries all bodies.
    let carrier_eligible = |def: &SourceDefinition| {
        matches!(
            def,
            SourceDefinition::Module(_)
                | SourceDefinition::Program(_)
                | SourceDefinition::Interface(_)
        )
    };
    // Match the later top selection when a missing named top may fall back
    // to automatic detection with strict-top checking disabled.
    let named_top = top_module_name.filter(|name| definitions.contains_key(*name));
    let unit_carrier = if top_level_functions.is_empty()
        && top_level_tasks.is_empty()
        && top_level_params.is_empty()
        && top_level_assertion_decls.is_empty()
        && top_level_vars.is_empty()
        && top_level_nets.is_empty()
        && top_level_dpi_imports.is_empty()
    {
        None
    } else if let Some(name) = named_top {
        definitions
            .get(name)
            .and_then(|d| carrier_eligible(d).then(|| name.to_string()))
    } else {
        let mut instantiated = std::collections::HashSet::new();
        for d in definitions.values() {
            collect_instantiated_modules(d.items(), &mut instantiated);
        }
        for bind in &top_level_binds {
            instantiated.insert(bind.instantiation.module_name.name.clone());
        }
        // §23.3.1 (#834): packages and classes are not hierarchy roots;
        // retain one deterministic module-like carrier for unit bodies.
        definitions
            .iter()
            .filter(|(name, d)| {
                !instantiated.contains(name.as_str())
                    && carrier_eligible(d)
                    && !d.is_nested_definition()
            })
            .min_by(|(a, _), (b, _)| {
                let ap = def_source_pos
                    .get(a.as_str())
                    .copied()
                    .unwrap_or(usize::MAX);
                let bp = def_source_pos
                    .get(b.as_str())
                    .copied()
                    .unwrap_or(usize::MAX);
                ap.cmp(&bp).then_with(|| a.cmp(b))
            })
            .map(|(name, _)| name.clone())
    };
    // §3.12.1 / §35.5.4 (#721): a unit DPI import is a unit subroutine. A
    // definition receives the imports it names, or that a unit subroutine
    // or declaration it receives names; copying every import into every
    // definition held one declaration per import and definition, twice
    // (the injected item and its prepared copy). The carrier keeps them all,
    // and an import registers under its one global name wherever it is.
    let unit_usage = unit_subroutine_usage::Usage::new(
        &top_level_functions,
        &top_level_tasks,
        &top_level_dpi_imports,
    );
    let common_unit_refs = unit_usage.references(&(
        &top_level_nettypes,
        &top_level_params,
        &top_level_vars,
        &top_level_nets,
        &top_level_covergroups,
        &top_level_assertion_decls,
        &top_level_dpi_exports,
    ));

    // §3.12.1 / §16.8 / §16.12: retain unused unit properties/sequences on
    // the carrier for validation, rather than cloning their expression trees
    // into every unrelated definition. A use anywhere conservatively keeps
    // its declaration and dependencies everywhere, including hierarchical
    // references from another module.
    let unit_assertion_usage = unit_subroutine_usage::Usage::assertions(&top_level_assertion_decls);
    let mut needed_unit_assertions = unit_assertion_usage.references(&(
        (&top_level_functions, &top_level_tasks, &top_level_nettypes),
        (&top_level_vars, &top_level_nets, &top_level_covergroups),
        (&top_level_dpi_imports, &top_level_dpi_exports),
        (
            &top_level_lets,
            &top_level_binds,
            &top_level_ooc_constraints,
        ),
        (&top_level_imports, &class_defs, &typedef_defs),
    ));
    if !top_level_assertion_decls.is_empty() {
        for def in definitions.values() {
            let references = match def {
                SourceDefinition::Module(d) => unit_assertion_usage.references(d),
                SourceDefinition::Interface(d) => unit_assertion_usage.references(d),
                SourceDefinition::Program(d) => unit_assertion_usage.references(d),
                SourceDefinition::Class(d) => unit_assertion_usage.references(d),
                SourceDefinition::Package(d) => unit_assertion_usage.references(d),
                SourceDefinition::Typedef(d) => unit_assertion_usage.references(d),
                SourceDefinition::Udp(d) => unit_assertion_usage.references(d),
            };
            needed_unit_assertions.extend(references);
        }
    }

    // §3.12.1 / §6.20: compilation-unit constants need not become owned
    // declarations and parameter/signal/type entries in every unrelated
    // definition and instance. Retain all constants on the root carrier for
    // diagnostics and global lookup. Elsewhere discard only constants unused
    // throughout the design: a reference from another scope (including a
    // hierarchical reference) conservatively retains the constant everywhere.
    // Do not seed from the parameter declarations themselves: their names
    // would mark every candidate used. Follow their dependencies instead.
    let unit_param_usage = unit_subroutine_usage::Usage::parameters(&top_level_params);
    let mut needed_unit_params = unit_param_usage.references(&(
        (&top_level_functions, &top_level_tasks, &top_level_nettypes),
        (&top_level_vars, &top_level_nets, &top_level_covergroups),
        (
            &top_level_assertion_decls,
            &top_level_dpi_imports,
            &top_level_dpi_exports,
        ),
        (&top_level_lets, &top_level_binds, &top_level_ooc_constraints),
        (&top_level_imports, &class_defs, &typedef_defs),
    ));
    // §23.9 (#721): a constant a module, interface or program reads by its
    // bare name resolves in that definition, so only that definition needs
    // its declaration. Every other spelling keeps the constant everywhere,
    // as do the uses of the other kinds of definition.
    let mut own_unit_params: std::collections::HashMap<String, crate::hasher::HashSet<String>> =
        Default::default();
    for (def_name, def) in definitions.iter() {
        let (refs, heads) = match def {
            SourceDefinition::Module(d) => unit_param_usage.references_by_scope(d),
            SourceDefinition::Interface(d) => unit_param_usage.references_by_scope(d),
            SourceDefinition::Program(d) => unit_param_usage.references_by_scope(d),
            SourceDefinition::Class(d) => (unit_param_usage.references(d), Default::default()),
            SourceDefinition::Package(d) => (unit_param_usage.references(d), Default::default()),
            SourceDefinition::Typedef(d) => (unit_param_usage.references(d), Default::default()),
            SourceDefinition::Udp(d) => (unit_param_usage.references(d), Default::default()),
        };
        needed_unit_params.extend(refs);
        if !heads.is_empty() {
            own_unit_params.insert(def_name.clone(), unit_param_usage.close(heads));
        }
    }
    // Library modules are adopted below, after unit injection. Their bodies
    // may contain hierarchical references into these definitions that this
    // scan cannot see yet. Keep all candidates until those sources can be
    // included in the dependency scan as well.
    if !lib_cli.lib_dirs.is_empty() || !lib_cli.lib_files.is_empty() {
        needed_unit_params.extend(unit_param_usage.references(&top_level_params));
        needed_unit_assertions.extend(unit_assertion_usage.references(&top_level_assertion_decls));
    }
    let needed_unit_params = unit_param_usage.close(needed_unit_params);
    let needed_unit_assertions = unit_assertion_usage.close(needed_unit_assertions);

    // §3.12.1 / §6.7 / §6.8 (#721): compilation-unit variables and nets are
    // declarations of the unit, not of every module. A definition receives
    // only the unit storage its own ports, parameters and items name, that
    // the unit subroutines it receives read, or that a declaration injected
    // into every definition (or a unit class, typedef, package, let or bind)
    // names. Copying all of them into every definition cloned each
    // declaration once per definition and created its signals and drivers
    // once per instance. The carrier keeps all of them; with library
    // modules, whose bodies are adopted later, every definition does.
    let unit_storage_usage =
        unit_subroutine_usage::Usage::storage(&top_level_vars, &top_level_nets);
    let retain_all_storage = !lib_cli.lib_dirs.is_empty() || !lib_cli.lib_files.is_empty();
    let mut common_storage_refs = unit_storage_usage.references(&(
        (&top_level_nettypes, &top_level_params, &top_level_covergroups),
        (
            &top_level_assertion_decls,
            &top_level_dpi_imports,
            &top_level_dpi_exports,
        ),
        (&top_level_lets, &top_level_binds, &top_level_ooc_constraints),
        (&top_level_imports, &class_defs, &typedef_defs),
    ));
    if !(top_level_vars.is_empty() && top_level_nets.is_empty()) {
        for def in definitions.values() {
            let refs = match def {
                SourceDefinition::Class(d) => unit_storage_usage.references(d),
                SourceDefinition::Package(d) => unit_storage_usage.references(d),
                SourceDefinition::Typedef(d) => unit_storage_usage.references(d),
                SourceDefinition::Udp(d) => unit_storage_usage.references(d),
                _ => continue,
            };
            common_storage_refs.extend(refs);
        }
    }
    let unit_sub_storage_refs: std::collections::HashMap<String, crate::hasher::HashSet<String>> =
        top_level_functions
            .iter()
            .filter(|f| !f.name.has_scope())
            .map(|f| (f.name.name.name.clone(), unit_storage_usage.references(f)))
            .chain(
                top_level_tasks
                    .iter()
                    .filter(|t| !t.name.has_scope())
                    .map(|t| (t.name.name.name.clone(), unit_storage_usage.references(t))),
            )
            .chain(top_level_dpi_imports.iter().map(|di| {
                (
                    unit_subroutine_usage::dpi_import_name(di),
                    unit_storage_usage.references(di),
                )
            }))
            .filter(|(_, refs)| !refs.is_empty())
            .collect();

    // §23.11: retain module/generate bind declarations in their lexical
    // scopes. Targets are resolved after the ordinary hierarchy is elaborated.
    if !top_level_functions.is_empty()
        || !top_level_tasks.is_empty()
        || !top_level_nettypes.is_empty()
        || !top_level_params.is_empty()
        || !top_level_vars.is_empty()
        || !top_level_nets.is_empty()
        || !top_level_covergroups.is_empty()
        || !top_level_assertion_decls.is_empty()
        || !top_level_dpi_imports.is_empty()
        || !top_level_dpi_exports.is_empty()
    {
        let _oom_unit = oom_trace::scope("compilation-unit declarations", "", "", "");
        let unit_typedef_names: std::collections::HashSet<String> = definitions
            .values()
            .filter_map(|d| match d {
                SourceDefinition::Typedef(td) => Some(td.name.name.clone()),
                _ => None,
            })
            .collect();
        fn scope_unit_data_type(
            dt: &ast::types::DataType,
            unit_typedefs: &std::collections::HashSet<String>,
        ) -> ast::types::DataType {
            if unit_typedefs.is_empty() {
                return dt.clone();
            }
            match dt {
                ast::types::DataType::TypeReference {
                    name,
                    dimensions,
                    type_args,
                    span,
                } if name.scopes.is_empty() && unit_typedefs.contains(&name.name.name) => {
                    let mut nn = name.clone();
                    nn.name.name = format!("$unit::{}", name.name.name);
                    ast::types::DataType::TypeReference {
                        name: nn,
                        dimensions: dimensions.clone(),
                        type_args: type_args.clone(),
                        span: *span,
                    }
                }
                ast::types::DataType::Struct(su) => {
                    let mut s2 = su.clone();
                    for m in &mut s2.members {
                        m.data_type = scope_unit_data_type(&m.data_type, unit_typedefs);
                    }
                    ast::types::DataType::Struct(s2)
                }
                ast::types::DataType::Enum(e) => {
                    let mut e2 = e.clone();
                    if let Some(b) = &e.base_type {
                        e2.base_type = Some(Box::new(scope_unit_data_type(b, unit_typedefs)));
                    }
                    ast::types::DataType::Enum(e2)
                }
                _ => dt.clone(),
            }
        }
        for (def_name, def) in definitions.iter_mut() {
            let _oom_definition = if oom_trace::enabled() {
                let definition = match &*def {
                    SourceDefinition::Module(d) => Some(elaborate::Definition::Module(d)),
                    SourceDefinition::Interface(d) => Some(elaborate::Definition::Interface(d)),
                    SourceDefinition::Program(d) => Some(elaborate::Definition::Program(d)),
                    _ => None,
                };
                definition.map(|d| oom_trace::definition(d, "inject unit declarations", ""))
            } else {
                None
            };
            oom_trace::checkpoint(
                "inject unit declarations",
                &[
                    ("unit_variables", top_level_vars.len()),
                    ("unit_nets", top_level_nets.len()),
                    ("unit_parameters", top_level_params.len()),
                    ("unit_assertions", top_level_assertion_decls.len()),
                ],
            );
            let retain_all = unit_carrier.as_ref().is_none_or(|name| name == def_name);
            // §3.12.1 / §13.4.3: programs and interfaces share compilation-
            // unit declarations with modules, including constant functions.
            if let Some((ports, params, items)) = match def {
                SourceDefinition::Module(m) => {
                    let m = Rc::make_mut(m);
                    Some((&m.ports, &m.params, &mut m.items))
                }
                SourceDefinition::Program(p) => {
                    let p = Rc::make_mut(p);
                    Some((&p.ports, &p.params, &mut p.items))
                }
                SourceDefinition::Interface(i) => {
                    let i = Rc::make_mut(i);
                    Some((&i.ports, &i.params, &mut i.items))
                }
                _ => None,
            } {
                let needed_unit_subs = if retain_all {
                    None
                } else {
                    let mut refs = unit_usage.references(&(ports, params, &*items));
                    refs.extend(common_unit_refs.iter().cloned());
                    Some(unit_usage.close(refs))
                };
                let needed_unit_storage = if retain_all || retain_all_storage {
                    None
                } else {
                    let mut refs = unit_storage_usage.references(&(ports, params, &*items));
                    refs.extend(common_storage_refs.iter().cloned());
                    for sub in needed_unit_subs.iter().flatten() {
                        if let Some(sub_refs) = unit_sub_storage_refs.get(sub) {
                            refs.extend(sub_refs.iter().cloned());
                        }
                    }
                    Some(unit_storage_usage.close(refs))
                };
                // §3.12.1: with a hierarchy root, the root alone declares the
                // unit's storage (`unit_storage::settle`, once the root is known).
                let storage_needed = |name: &str| {
                    unit_carrier.is_none()
                        && needed_unit_storage
                            .as_ref()
                            .is_none_or(|needed| needed.contains(name))
                };
                // What this module declares ITSELF, captured before anything is
                // injected — a name in here shadows the $unit declaration of
                // the same name (§3.12.1), see the variable injection below.
                let local_decl_names: std::collections::HashSet<String> =
                    design_declared_names(ports, params, items);
                // §3.12.1: a $unit subroutine's body resolves its free names
                // in $UNIT scope. When this module SHADOWS a $unit variable,
                // the shadowed copy is injected under the reserved
                // `$unit::<name>` (see the variable injection below) — rewrite
                // the injected body to reference THAT, or the subroutine would
                // silently read/write the module's shadow instead.
                let mut shadowed_unit_vars: std::collections::HashMap<String, String> =
                    top_level_vars
                        .iter()
                        .flat_map(|d| d.declarators.iter())
                        .filter(|v| local_decl_names.contains(&v.name.name))
                        .map(|v| {
                            (
                                v.name.name.clone(),
                                sv_parser::unit_scope_name(&v.name.name),
                            )
                        })
                        .collect();
                shadowed_unit_vars.extend(
                    top_level_nets
                        .iter()
                        .flat_map(|d| &d.declarators)
                        .filter(|v| local_decl_names.contains(&v.name.name))
                        .map(|v| {
                            (
                                v.name.name.clone(),
                                sv_parser::unit_scope_name(&v.name.name),
                            )
                        }),
                );
                shadowed_unit_vars.extend(top_level_params.iter().flat_map(|p| {
                    match &p.kind {
                        ast::decl::ParameterKind::Data { assignments, .. } => assignments
                            .iter()
                            .filter(|a| local_decl_names.contains(&a.name.name))
                            .map(|a| {
                                (
                                    a.name.name.clone(),
                                    sv_parser::unit_scope_name(&a.name.name),
                                )
                            })
                            .collect::<Vec<_>>(),
                        _ => Vec::new(),
                    }
                }));
                // §3.12.1, §35.5.4 (#1852, #1858): when a `$unit` DPI export
                // shares an SV name with a module-local subroutine, rename the
                // injected `$unit` subroutine, its export's SV target, and any
                // bare return-by-name / self-recursive references in `$unit`
                // subroutine bodies so the module-local subroutine stays intact
                // while C calls the `$unit` export under the original C name.
                let mut unit_dpi_export_renames: crate::hasher::HashMap<String, String> =
                    crate::hasher::HashMap::default();
                for e in top_level_dpi_exports.iter() {
                    let sv = match &e.proto {
                        ast::decl::DPIProto::Function(fd) => &fd.name.name.name,
                        ast::decl::DPIProto::Task(td) => &td.name.name.name,
                    };
                    let module_defines_sub = items.iter().any(|it| match it {
                        ast::decl::ModuleItem::FunctionDeclaration(fd) => fd.name.name.name == *sv,
                        ast::decl::ModuleItem::TaskDeclaration(td) => td.name.name.name == *sv,
                        _ => false,
                    });
                    let unit_defines_sub = top_level_functions
                        .iter()
                        .any(|fd| !fd.name.has_scope() && fd.name.name.name == *sv)
                        || top_level_tasks
                            .iter()
                            .any(|td| !td.name.has_scope() && td.name.name.name == *sv);
                    if module_defines_sub && unit_defines_sub {
                        unit_dpi_export_renames
                            .insert(sv.clone(), format!("__xz_unit_dpi_{sv}"));
                    }
                }
                let subst_body = |items: &[ast::stmt::Statement],
                                  ports: &[ast::decl::FunctionPort]|
                 -> Option<Vec<ast::stmt::Statement>> {
                    if shadowed_unit_vars.is_empty() && unit_dpi_export_renames.is_empty() {
                        return None;
                    }
                    // A formal or body-local of the same name re-shadows —
                    // drop those from the substitution for this subroutine.
                    let mut map = shadowed_unit_vars.clone();
                    for (orig, renamed) in &unit_dpi_export_renames {
                        map.entry(orig.clone()).or_insert_with(|| renamed.clone());
                    }
                    for p in ports {
                        map.remove(&p.name.name);
                    }
                    for it in items {
                        match &it.kind {
                            ast::stmt::StatementKind::VarDecl { declarators, .. }
                            | ast::stmt::StatementKind::ParamDecl { declarators, .. } => {
                                for d in declarators {
                                    map.remove(&d.name.name);
                                }
                            }
                            _ => {}
                        }
                    }
                    if map.is_empty() {
                        return None;
                    }
                    Some(
                        items
                            .iter()
                            .map(|s| elaborate::substitute_bare_idents_stmt(s, &map))
                            .collect(),
                    )
                };
                for f in top_level_functions.iter().rev() {
                    let renamed = unit_dpi_export_renames.get(&f.name.name.name);
                    if renamed.is_none()
                        && needed_unit_subs.as_ref().is_some_and(|needed| {
                            f.name.has_scope() || !needed.contains(&f.name.name.name)
                        })
                    {
                        continue;
                    }
                    let mut f = f.clone();
                    if let Some(items) = subst_body(&f.items, &f.ports) {
                        f.items = items.into();
                    }
                    if let Some(new_name) = renamed {
                        f.name.name.name = new_name.clone();
                    }
                    items.insert(0, ast::decl::ModuleItem::FunctionDeclaration(Box::new(f)));
                }
                for t in top_level_tasks.iter().rev() {
                    let renamed = unit_dpi_export_renames.get(&t.name.name.name);
                    if renamed.is_none()
                        && needed_unit_subs.as_ref().is_some_and(|needed| {
                            t.name.has_scope() || !needed.contains(&t.name.name.name)
                        })
                    {
                        continue;
                    }
                    let mut t = t.clone();
                    if let Some(items) = subst_body(&t.items, &t.ports) {
                        t.items = items.into();
                    }
                    if let Some(new_name) = renamed {
                        t.name.name.name = new_name.clone();
                    }
                    items.insert(0, ast::decl::ModuleItem::TaskDeclaration(Box::new(t)));
                }
                for n in top_level_nettypes.iter().rev() {
                    items.insert(
                        0,
                        ast::decl::ModuleItem::NettypeDeclaration(Box::new(n.clone())),
                    );
                }
                for di in top_level_dpi_imports.iter().rev() {
                    let name = unit_subroutine_usage::dpi_import_name(di);
                    if needed_unit_subs
                        .as_ref()
                        .is_some_and(|needed| !needed.contains(&name))
                    {
                        continue;
                    }
                    // A module's own import of the same name shadows the
                    // $unit one (§3.12.1); do not inject a duplicate.
                    let own = items.iter().any(|it| {
                        matches!(it, ast::decl::ModuleItem::DPIImport(x)
                        if match &x.proto {
                            ast::decl::DPIProto::Function(fd) => fd.name.name.name == name,
                            ast::decl::DPIProto::Task(td) => td.name.name.name == name,
                        })
                    });
                    if !own {
                        let mut di = di.clone();
                        if !unit_typedef_names.is_empty() {
                            match &mut di.proto {
                                ast::decl::DPIProto::Function(fd) => {
                                    fd.return_type =
                                        scope_unit_data_type(&fd.return_type, &unit_typedef_names);
                                    for p in &mut fd.ports {
                                        p.data_type =
                                            scope_unit_data_type(&p.data_type, &unit_typedef_names);
                                    }
                                }
                                ast::decl::DPIProto::Task(td) => {
                                    for p in &mut td.ports {
                                        p.data_type =
                                            scope_unit_data_type(&p.data_type, &unit_typedef_names);
                                    }
                                }
                            }
                        }
                        items.insert(0, ast::decl::ModuleItem::DPIImport(Box::new(di)));
                    }
                }
                for e in top_level_dpi_exports.iter() {
                    let mut ex = e.clone();
                    let sv = match &ex.proto {
                        ast::decl::DPIProto::Function(fd) => fd.name.name.name.clone(),
                        ast::decl::DPIProto::Task(td) => td.name.name.name.clone(),
                    };
                    if let Some(new_name) = unit_dpi_export_renames.get(&sv) {
                        if ex.c_name.is_none() {
                            ex.c_name = Some(sv);
                        }
                        match &mut ex.proto {
                            ast::decl::DPIProto::Function(fd) => {
                                fd.name.name.name = new_name.clone();
                            }
                            ast::decl::DPIProto::Task(td) => {
                                td.name.name.name = new_name.clone();
                            }
                        }
                    }
                    items.push(ast::decl::ModuleItem::DPIExport(Box::new(ex)));
                }
                // A module's own property or sequence of the same name
                // shadows the $unit one.
                let decl_name = |it: &ast::decl::ModuleItem| match it {
                    ast::decl::ModuleItem::PropertyDeclaration(p) => Some(p.name.name.clone()),
                    ast::decl::ModuleItem::SequenceDeclaration(s) => Some(s.name.name.clone()),
                    _ => None,
                };
                for d in top_level_assertion_decls.iter().rev() {
                    let n = decl_name(d);
                    if !retain_all
                        && n.as_ref()
                            .is_some_and(|name| !needed_unit_assertions.contains(name))
                    {
                        continue;
                    }
                    if !items
                        .iter()
                        .any(|it| decl_name(it).is_some() && decl_name(it) == n)
                    {
                        items.insert(0, d.clone());
                    }
                }
                // A module's own covergroup of the same name shadows the
                // $unit one.
                for cg in top_level_covergroups.iter().rev() {
                    let own = items.iter().any(|it| {
                        matches!(it, ast::decl::ModuleItem::CovergroupDeclaration(x)
                            if x.name.name == cg.name.name)
                    });
                    if !own {
                        items.insert(
                            0,
                            ast::decl::ModuleItem::CovergroupDeclaration(Box::new(cg.clone())),
                        );
                    }
                }
                // §3.12.1: keep shadowed constants under their qualified
                // names, and bind dependent initializers/ranges to that copy.
                let own_params = own_unit_params.get(def_name);
                for p in top_level_params.iter().rev() {
                    let needed = |name: &str| {
                        retain_all
                            || needed_unit_params.contains(name)
                            || own_params.is_some_and(|own| own.contains(name))
                    };
                    let keep = match &p.kind {
                        ast::decl::ParameterKind::Data { assignments, .. } => {
                            assignments.iter().any(|a| needed(&a.name.name))
                        }
                        ast::decl::ParameterKind::Type { assignments } => {
                            assignments.iter().any(|a| needed(&a.name.name))
                        }
                    };
                    if !keep {
                        continue;
                    }
                    let mut p = if shadowed_unit_vars.is_empty() {
                        p.clone()
                    } else {
                        elaborate::substitute_bare_idents_param(p, &shadowed_unit_vars)
                    };
                    match &mut p.kind {
                        ast::decl::ParameterKind::Data { assignments, .. } => {
                            assignments.retain(|a| needed(&a.name.name));
                            for assignment in assignments.iter_mut() {
                                if local_decl_names.contains(&assignment.name.name) {
                                    assignment.name.name =
                                        sv_parser::unit_scope_name(&assignment.name.name);
                                }
                            }
                            if assignments.is_empty() {
                                continue;
                            }
                        }
                        ast::decl::ParameterKind::Type { assignments } => {
                            assignments.retain(|a| needed(&a.name.name));
                            if assignments.is_empty() {
                                continue;
                            }
                        }
                    }
                    items.insert(0, ast::decl::ModuleItem::LocalparamDeclaration(p));
                }
                // $unit-scope variables (`string label = "X";`) become module
                // signals so references — including from class methods
                // validated against this module — resolve.
                //
                // §3.12.1: a module-local declaration of the same name SHADOWS
                // the $unit variable — they are two DISTINCT objects. Injecting
                // the $unit copy verbatim collided with the module's own
                // declaration ("duplicate declaration of 'gv'"). A shadowed
                // $unit variable is instead injected under the reserved name
                // `$unit::<name>`, which is what a qualified `$unit::gv`
                // reference resolves to; the module's own `gv` keeps the bare
                // name, so the two no longer share one storage slot.
                for d in top_level_vars.iter().rev() {
                    let retained;
                    let d = if d.declarators.iter().all(|v| storage_needed(&v.name.name)) {
                        d
                    } else if d.declarators.iter().any(|v| storage_needed(&v.name.name)) {
                        let mut kept = d.clone();
                        kept.declarators.retain(|v| storage_needed(&v.name.name));
                        retained = kept;
                        &retained
                    } else {
                        continue;
                    };
                    if !d
                        .declarators
                        .iter()
                        .any(|v| local_decl_names.contains(&v.name.name))
                    {
                        items.insert(0, ast::decl::ModuleItem::DataDeclaration(d.clone()));
                        continue;
                    }
                    // `int a, b;` where only `b` is shadowed: split the
                    // declaration so each declarator lands under the right name.
                    let (shadowed, plain): (Vec<_>, Vec<_>) = d
                        .declarators
                        .iter()
                        .cloned()
                        .partition(|v| local_decl_names.contains(&v.name.name));
                    if !shadowed.is_empty() {
                        let mut dd = d.clone();
                        dd.declarators = shadowed;
                        for v in dd.declarators.iter_mut() {
                            v.name.name = sv_parser::unit_scope_name(&v.name.name);
                        }
                        items.insert(0, ast::decl::ModuleItem::DataDeclaration(dd));
                    }
                    if !plain.is_empty() {
                        let mut dd = d.clone();
                        dd.declarators = plain;
                        items.insert(0, ast::decl::ModuleItem::DataDeclaration(dd));
                    }
                }
                // §3.12.1: unit nets remain distinct from module-local
                // declarations, and their driver expressions use unit scope.
                for net in top_level_nets.iter().rev() {
                    if !net.declarators.iter().any(|v| storage_needed(&v.name.name)) {
                        continue;
                    }
                    let mut net = net.clone();
                    net.declarators.retain(|v| storage_needed(&v.name.name));
                    for decl in &mut net.declarators {
                        if local_decl_names.contains(&decl.name.name) {
                            decl.name.name = sv_parser::unit_scope_name(&decl.name.name);
                        }
                        if let Some(init) = &mut decl.init {
                            let stmt = ast::stmt::Statement::new(
                                ast::stmt::StatementKind::Expr(init.as_ref().clone()),
                                init.span,
                            );
                            if let ast::stmt::StatementKind::Expr(expr) =
                                elaborate::substitute_bare_idents_stmt(&stmt, &shadowed_unit_vars)
                                    .kind
                            {
                                **init = expr;
                            }
                        }
                    }
                    items.insert(0, ast::decl::ModuleItem::NetDeclaration(net));
                }
                oom_trace::checkpoint(
                    "unit declarations injected",
                    &[
                        ("module_items", items.len()),
                    ],
                );
            }
        }
    }
    elab_phase("compilation-unit declarations", &mut unit_phase_t);
    // Capture the definitions that came from the explicitly-provided source
    // files BEFORE pulling in `-y` / `-v` library modules. Library
    // modules satisfy instantiations but must NEVER be candidates for the
    // implicit top: otherwise compiling a self-contained file (e.g. a lone
    // `class`) that shares an include dir with sibling testbenches would let
    // one of those testbenches (`module tb; initial run_test(); …`) get picked
    // as the top and run. An include dir is a search path, not a compile list.
    let explicit_def_names: std::collections::HashSet<String> =
        definitions.keys().cloned().collect();
    if !library_defs.is_empty() {
        for (name, def) in &mut library_defs {
            let (items, params) = match def {
                SourceDefinition::Module(m) => {
                    let m = Rc::make_mut(m);
                    (&mut m.items, &mut m.params)
                }
                SourceDefinition::Interface(i) => {
                    let i = Rc::make_mut(i);
                    (&mut i.items, &mut i.params)
                }
                SourceDefinition::Program(p) => {
                    let p = Rc::make_mut(p);
                    (&mut p.items, &mut p.params)
                }
                _ => continue,
            };
            if let Some(&(unit_s, prec_s)) = eff_ts.get(name) {
                elaborate::rewrite_module_delays_pub(items, unit_s, prec_s, tick_s);
                elaborate::scope_time_param_ports_pub(params, unit_s, prec_s);
            }
        }
        for (name, def) in library_defs {
            if !definitions.contains_key(&name)
                || matches!(definitions.get(&name), Some(SourceDefinition::Typedef(t)) if t.forward)
            {
                definitions.insert(name, def);
            }
        }
        let lib_hits = apply_param_overrides(&mut definitions, Some(&explicit_def_names))?;
        for (h, n) in param_override_hits.iter_mut().zip(lib_hits) {
            *h += n;
        }
    }

    // §29.8, §28.16: the delays of a UDP instance count the time unit of the
    // definition holding the instance. Only now is every primitive known
    // (one may be defined after its first instance, or come from a library).
    {
        let udps: std::collections::HashSet<String> = definitions
            .iter()
            .filter(|(_, d)| matches!(d, SourceDefinition::Udp(_)))
            .map(|(n, _)| n.clone())
            .collect();
        if !udps.is_empty() {
            let is_udp = |n: &str| udps.contains(n);
            for (name, def) in definitions.iter_mut() {
                let (unit_s, prec_s) = module_timescale_exp
                    .get(name)
                    .map(|&(u, p)| (elaborate::exp_to_secs(u), elaborate::exp_to_secs(p)))
                    .unwrap_or((tick_s, tick_s));
                match def {
                    SourceDefinition::Module(rc)
                        if elaborate::instantiates_udp(&rc.items, &is_udp) =>
                    {
                        let m = Rc::make_mut(rc);
                        elaborate::rewrite_udp_instance_delays(
                            &mut m.items, &is_udp, unit_s, prec_s, tick_s,
                        );
                    }
                    SourceDefinition::Interface(rc)
                        if elaborate::instantiates_udp(&rc.items, &is_udp) =>
                    {
                        let i = Rc::make_mut(rc);
                        elaborate::rewrite_udp_instance_delays(
                            &mut i.items, &is_udp, unit_s, prec_s, tick_s,
                        );
                    }
                    _ => {}
                }
            }
        }
    }

    warn_unapplied_param_overrides(&param_override_hits);

    // §6.18 + §3.12.1: a $unit typedef's DIMENSIONS are evaluated in the
    // scope where the typedef is DECLARED — the compilation unit — not where
    // the type is later used. The $unit localparams themselves are injected
    // into each module body (and skipped entirely when the module shadows the
    // name), so by elaboration time the typedef would resolve its dims against
    // the MODULE's table: `localparam A=8; typedef logic [A-1:0] T[1:0];` in
    // a module declaring `localparam A=4` produced 4-bit (or, shadowed, 1-bit)
    // elements. Fold the dims to literals here, against the $unit environment,
    // while both are still in hand. Anything that doesn't const-evaluate in
    // that environment (e.g. `pkg::W`) is left untouched for the existing
    // late resolution.
    {
        let mut unit_params: std::collections::HashMap<
            String,
            Value,
            crate::hasher::DeterministicState,
        > = Default::default();
        {
            type PTable =
                std::collections::HashMap<String, Value, crate::hasher::DeterministicState>;
            // §6.20.2: the $unit parameters, each with its declared type, as
            // a package's are below.
            for pd in &top_level_params {
                eval_params_into(pd, &mut unit_params);
            }
            /// The package an expression belongs to and its own parameters
            /// declared so far (§26.3).
            struct PkgScope<'a> {
                name: &'a str,
                own: &'a crate::hasher::HashSet<String>,
            }
            thread_local! {
                static PKG_SCOPE: std::cell::RefCell<Option<(String, crate::hasher::HashSet<String>)>> =
                    const { std::cell::RefCell::new(None) };
            }
            // A package-qualified name can still be unavailable in this partial
            // table. Defer the expression to typed elaboration (§6.18, §26.3)
            // before an unknown operand becomes a literal typedef bound.
            fn early_integer(expr: &ast::expr::Expression, table: &PTable) -> Option<i64> {
                use ast::expr::ExprKind;
                let mut bound = true;
                elaborate::for_each_sub_expr(expr, &mut |node| match &node.kind {
                    ExprKind::Ident(bx_ident) => { let h = &**bx_ident;
                        bound &= h.root.is_none()
                            && matches!(h.path.as_slice(), [seg]
                                if seg.selects.is_empty() && table.contains_key(&seg.name.name));
                    }
                    ExprKind::MemberAccess(_bx_member_access) => { bound = false },
                    _ => {}
                });
                if bound {
                    elaborate::const_eval_i64_with_params(expr, Some(table))
                } else {
                    None
                }
            }
            fn fold_expr(e: &mut ast::expr::Expression, table: &PTable) {
                if matches!(e.kind, ast::expr::ExprKind::Number(_)) {
                    return;
                }
                if !table.is_empty()
                    && let Some(v) = early_integer(e, table)
                    && v >= 0
                {
                    *e = ast::expr::Expression::new(
                        // UNSIZED literal — a sized one would trip the
                        // §6.19 enum-member width check against narrow
                        // base types.
                        ast::expr::ExprKind::Number(Box::new(ast::expr::NumberLiteral::Integer {
                            size: None,
                            signed: true,
                            base: ast::expr::NumberBase::Decimal,
                            value: v.to_string(),
                            cached_val: crate::ast::cache::LiteralCache::new(None),
                        })),
                        e.span,
                    );
                    return;
                }
                // §26.3, §6.18: a negative value, or one this early fold cannot
                // model, stays an expression; a package typedef names its OWN
                // package's constants, so qualify them (`LO` becomes `pk::LO`)
                // and the later resolution reads that package's typed value,
                // in any scope the type is used from, imported or not.
                PKG_SCOPE.with(|scope| {
                    if let Some((name, own)) = scope.borrow().as_ref() {
                        qualify_package_params(e, &PkgScope { name, own });
                    }
                });
            }
            fn qualify_package_params(e: &mut ast::expr::Expression, scope: &PkgScope<'_>) {
                elaborate::for_each_sub_expr_mut(e, &mut |x| {
                    let ast::expr::ExprKind::Ident(h) = &x.kind else {
                        return;
                    };
                    if h.root.is_some()
                        || h.path.len() != 1
                        || !h.path[0].selects.is_empty()
                        || !scope.own.contains(&h.path[0].name.name)
                    {
                        return;
                    }
                    let member = h.path[0].name.clone();
                    let span = x.span;
                    let pkg = ast::expr::HierarchicalIdentifier {
                        root: None,
                        module_scoped: false,
                        path: vec![ast::expr::HierPathSegment {
                            name: ast::Identifier {
                                name: scope.name.to_string(),
                                span,
                            },
                            selects: Vec::new(),
                            scoped: false,
                        }],
                        span,
                        cached_signal_id: crate::ast::cache::SignalCache::new(None),
                        cached_resolved_name: crate::ast::cache::NameCache::new(),
                        bound: crate::ast::binding::Bound::UNSET,
                    };
                    *x = ast::expr::Expression::new(
                        ast::expr::ExprKind::MemberAccess(Box::new(ast::expr::MemberAccessData {
                            expr: Box::new(ast::expr::Expression::new(
                                ast::expr::ExprKind::Ident(Box::new(pkg)),
                                span,
                            )),
                            member,
                            scoped: true,
                        })),
                        span,
                    );
                });
            }
            fn fold_packed(dims: &mut [ast::types::PackedDimension], table: &PTable) {
                for d in dims.iter_mut() {
                    if let ast::types::PackedDimension::Range { left, right, .. } = d {
                        fold_expr(left, table);
                        fold_expr(right, table);
                    }
                }
            }
            fn fold_unpacked(d: &mut ast::types::UnpackedDimension, table: &PTable) {
                match d {
                    ast::types::UnpackedDimension::Range { left, right, .. } => {
                        fold_expr(left, table);
                        fold_expr(right, table);
                    }
                    ast::types::UnpackedDimension::Expression { expr, .. } => {
                        fold_expr(expr, table)
                    }
                    // `[B]` with B a parameter parses as an ASSOCIATIVE dim
                    // keyed by "type B" — rewrite to a literal size in the
                    // declaring scope, exactly like normalize_unpacked_dims
                    // does later with the (wrong-scope) module table.
                    ast::types::UnpackedDimension::Associative {
                        data_type: Some(dt),
                        span,
                    } => {
                        if let ast::types::DataType::TypeReference { name, .. } = dt.as_ref() {
                            if let Some(v) = table.get(&name.name.name) {
                                if let Some(n) = v.to_u64() {
                                    *d = ast::types::UnpackedDimension::Expression {
                                        expr: Box::new(ast::expr::Expression::new(
                                            ast::expr::ExprKind::Number(Box::new(ast::expr::NumberLiteral::Integer {
                                                    size: None,
                                                    signed: true,
                                                    base: ast::expr::NumberBase::Decimal,
                                                    value: n.to_string(),
                                                    cached_val: crate::ast::cache::LiteralCache::new(None),
                                                })),
                                            *span,
                                        )),
                                        span: *span,
                                    };
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            fn fold_dt(dt: &mut ast::types::DataType, table: &PTable, depth: usize) {
                if depth > 8 {
                    return;
                }
                match dt {
                    ast::types::DataType::IntegerVector { dimensions, .. }
                    | ast::types::DataType::Implicit { dimensions, .. }
                    // `typedef l [A-1:0] T[$];` — packed dims ON a type
                    // reference base.
                    | ast::types::DataType::TypeReference { dimensions, .. } => {
                        fold_packed(dimensions, table)
                    }
                    ast::types::DataType::Enum(et) => {
                        if let Some(bt) = et.base_type.as_mut() {
                            fold_dt(bt.as_mut(), table, depth + 1);
                        }
                        // Member initializers (`B = X`) evaluate in the
                        // DECLARING scope too.
                        for m in et.members.iter_mut() {
                            if let Some(init) = m.init.as_mut() {
                                fold_expr(init, table);
                            }
                        }
                    }
                    // A struct/union base (`typedef struct packed { logic
                    // [A-1:0] x; } T[1:0];`) carries the scope references in
                    // its MEMBER types — recurse.
                    ast::types::DataType::Struct(su) => {
                        for m in su.members.iter_mut() {
                            fold_dt(&mut m.data_type, table, depth + 1);
                            for mdecl in m.declarators.iter_mut() {
                                for d in mdecl.dimensions.iter_mut() {
                                    fold_unpacked(d, table);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            fn eval_params_into(pd: &ast::decl::ParameterDeclaration, table: &mut PTable) {
                if let ast::decl::ParameterKind::Data {
                    data_type,
                    assignments,
                } = &pd.kind
                {
                    for a in assignments {
                        // A later same-named parameter replaces an earlier one.
                        table.remove(&a.name.name);
                        if let Some(init) = &a.init {
                            if let Some(v) = early_integer(init, table)
                                && let Some((width, signed)) = held_shape(data_type, init, v, table)
                            {
                                // §6.20.2: the parameter has its declared
                                // type, so a self-determined use
                                // (`{16'h6e5d, F0}`) sees its own width.
                                let mut val = Value::from_u64(v as u64, 64);
                                val.is_signed = signed;
                                table.insert(a.name.name.clone(), val.resize(width));
                            }
                        }
                    }
                }
            }
            /// §6.20.2: the width and signedness of a parameter of type `dt`
            /// that holds the integer `v` unchanged, so the early fold may use
            /// it: the value fits the declared integer atom or one-dimensional
            /// vector (its range foldable here), or the parameter is untyped
            /// and takes the type of its value `init` (an unsized one is 32
            /// bits). Any other type, or a value the type would truncate or
            /// re-sign (`localparam byte LO = 2147483646`), is left to the
            /// typed evaluation in the package scope.
            fn held_shape(
                dt: &ast::types::DataType,
                init: &ast::expr::Expression,
                v: i64,
                table: &PTable,
            ) -> Option<(u32, bool)> {
                use ast::types::{DataType as D, IntegerAtomType as A, PackedDimension as P};
                let fits = |w: u32, signed: bool| {
                    let held = if w >= 64 {
                        signed || v >= 0
                    } else if signed {
                        let half = 1i64 << (w - 1);
                        (-half..half).contains(&v)
                    } else {
                        (0..(1i128 << w)).contains(&i128::from(v))
                    };
                    held.then_some((w, signed))
                };
                let signed_of = |s: &Option<ast::types::Signing>, default: bool| match s {
                    Some(ast::types::Signing::Signed) => true,
                    Some(ast::types::Signing::Unsigned) => false,
                    None => default,
                };
                let vector = |dims: &[P], signing: &Option<ast::types::Signing>| match dims {
                    [] => fits(1, signed_of(signing, false)),
                    [P::Range { left, right, .. }] => {
                        match (
                            elaborate::const_eval_i64_with_params(left, Some(table)),
                            elaborate::const_eval_i64_with_params(right, Some(table)),
                        ) {
                            (Some(l), Some(r)) => l
                                .abs_diff(r)
                                .checked_add(1)
                                .and_then(|width| u32::try_from(width).ok())
                                .and_then(|w| fits(w, signed_of(signing, false))),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                match dt {
                    D::Implicit {
                        dimensions,
                        signing,
                        ..
                    } => {
                        if dimensions.is_empty() {
                            // `parameter U = 16'hf97d;` is 16 bits wide.
                            let own = elaborate::eval_const_expr_val_env(init, table);
                            if own.is_real || own.is_fill || !(1..=64).contains(&own.width) {
                                fits(32, signed_of(signing, true))
                            } else {
                                fits(own.width, signed_of(signing, own.is_signed))
                            }
                        } else {
                            vector(dimensions, signing)
                        }
                    }
                    D::IntegerVector {
                        dimensions,
                        signing,
                        ..
                    } => vector(dimensions, signing),
                    D::IntegerAtom { kind, signing, .. } => {
                        let (w, default) = match kind {
                            A::Byte => (8, true),
                            A::ShortInt => (16, true),
                            A::Int | A::Integer => (32, true),
                            A::LongInt => (64, true),
                            A::Time => (64, false),
                        };
                        fits(w, signed_of(signing, default))
                    }
                    _ => None,
                }
            }
            // $unit typedefs fold against the $unit params.
            for def in definitions.values_mut() {
                let SourceDefinition::Typedef(t) = def else {
                    continue;
                };
                let td = Rc::make_mut(t);
                fold_dt(&mut td.data_type, &unit_params, 0);
                for d in td.dimensions.iter_mut() {
                    fold_unpacked(d, &unit_params);
                }
            }
            // PACKAGE typedefs fold against ($unit params + that package's own
            // params, in item order) — each package is its own scope, so
            // same-named localparams in different packages (`P1.A=8`,
            // `P2.A=4`) must not bleed into each other the way the flat
            // elaboration table lets them. With the dims already literal, the
            // later flat-table walk stores the right width no matter which
            // package's `A` currently occupies the slot — and a QUALIFIED
            // `P1::T` reference works without any import.
            for def in definitions.values_mut() {
                let SourceDefinition::Package(pkg) = def else {
                    continue;
                };
                let pkg = Rc::make_mut(pkg);
                let mut table = unit_params.clone();
                let pkg_name = pkg.name.name.clone();
                let mut own: crate::hasher::HashSet<String> = Default::default();
                for item in pkg.items.iter_mut() {
                    match item {
                        ast::decl::PackageItem::Parameter(pd) => {
                            eval_params_into(pd, &mut table);
                            if let ast::decl::ParameterKind::Data { assignments, .. } = &pd.kind {
                                own.extend(assignments.iter().map(|a| a.name.name.clone()));
                            }
                        }
                        ast::decl::PackageItem::Typedef(td) => {
                            PKG_SCOPE.with(|scope| {
                                *scope.borrow_mut() = Some((pkg_name.clone(), own.clone()))
                            });
                            fold_dt(&mut td.data_type, &table, 0);
                            for d in td.dimensions.iter_mut() {
                                fold_unpacked(d, &table);
                            }
                            PKG_SCOPE.with(|scope| *scope.borrow_mut() = None);
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    let named_top_found = top_module_name.is_some_and(|n| definitions.contains_key(n));
    if let (Some(name), true) = (top_module_name, named_top_found) {
        top_module = Some(name.to_string());
        // Several tops named on the command line arrive as a wrapper the
        // driver wrote; hoist their module-local declarations as below.
        if name == MULTI_TOP_WRAPPER {
            let mut tops = std::collections::HashSet::new();
            if let Some(w) = definitions.get(name) {
                collect_instantiated_modules(w.items(), &mut tops);
            }
            multi_top_modules = tops.into_iter().collect();
            multi_top_modules.sort();
        }
    } else {
        // No top named, OR the named top wasn't found — auto-detect the
        // hierarchy root (a module instantiated by no other). This recovers
        // from a wrong `:top_module:` in a generated test (e.g. sv-tests'
        // veer-el2 specifies `veer-el2_wrapper`, but the module is
        // `el2_veer_wrapper`).
        if let Some(name) = top_module_name {
            if strict_top() {
                let mut known: Vec<&str> = definitions
                    .iter()
                    .filter(|(n, d)| {
                        explicit_def_names.contains(n.as_str())
                            && !matches!(d, SourceDefinition::Typedef(_) | SourceDefinition::Udp(_))
                    })
                    .map(|(n, _)| n.as_str())
                    .collect();
                known.sort_unstable();
                return Err(format!(
                    "top module '{}' not found; known top-level definitions: {} \
                     (use --no-strict-top to auto-detect the design root instead)",
                    name,
                    if known.is_empty() {
                        "(none)".to_string()
                    } else {
                        known.join(", ")
                    }
                ));
            }
            eprintln!(
                "[xezim][warning] top module '{}' not found; auto-detecting the design root",
                name
            );
        }
        let mut instantiated: std::collections::HashSet<String> = std::collections::HashSet::new();
        for m in definitions.values() {
            collect_instantiated_modules(m.items(), &mut instantiated);
        }
        for bind in &top_level_binds {
            instantiated.insert(bind.instantiation.module_name.name.clone());
        }
        let mut candidates: Vec<String> = definitions
            .keys()
            .filter(|n| {
                !instantiated.contains(n.as_str())
                && explicit_def_names.contains(n.as_str())
                // A top-level (`$unit`-scope) typedef is never a hierarchy
                // root. Without this a file like `typedef enum {...} T;
                // module test; ...` wrongly picked `T`, which then fails
                // elaboration ("not a module or program"). Packages stay
                // eligible: a package-only design (e.g. uvm_pkg) legitimately
                // elaborates the package as the root.
                && !matches!(definitions.get(n.as_str()), Some(SourceDefinition::Typedef(_)))
                // §29: a UDP is never a hierarchy root — exclude it so a
                // trailing/unused primitive can't pin auto-top-detection.
                && !matches!(definitions.get(n.as_str()), Some(SourceDefinition::Udp(_)))
                // §23.4: a nested definition is not a top-level module.
                // Hoisting it into `definitions` made an uninstantiated
                // ported nested module a multi-top candidate, so its
                // processes ran; it shall be ignored instead.
                && !definitions.get(n.as_str()).is_some_and(|d| d.is_nested_definition())
            })
            .cloned()
            .collect();
        // Sort to make top-module selection deterministic when more than one
        // module is uninstantiated. Without this, ahash's random seed picks
        // arbitrarily between, e.g., openc910's `tb` and `top` testbenches —
        // each iteration runs a different testbench's initial blocks, so the
        // sim either fires up clk/rst correctly or silently picks the
        // verilator variant whose forever-counter logic xezim doesn't model.
        candidates.sort();
        // If the source-order parse already picked a top that's a valid
        // candidate (uninstantiated by anything else), prefer it over the
        // candidate-based heuristic. Otherwise fall through to the heuristic
        // and rely on `candidates.sort()` for determinism.
        let parse_pick_valid = top_module
            .as_ref()
            .is_some_and(|n| candidates.iter().any(|c| c == n));
        // IEEE 1800-2017 §23.3.3: every uninstantiated
        // module/interface/program is a top-level instance and its
        // initial/always/continuous-assign blocks ALL execute concurrently.
        // xezim elaborates a single root, so when MORE than one module-like
        // candidate is uninstantiated, wrap them all in a synthetic module and
        // let `inline_instantiations` flatten each as a namespaced child
        // instance (signal/block names are prefixed per instance, avoiding
        // collisions). Packages/classes/typedefs/UDPs are excluded: packages
        // are consumed globally regardless of root choice, and the rest are
        // not hierarchy roots. This fixes multi-top testbenches (e.g. UVM's
        // 35objections/03basic/04module) where the previous heuristic ran only
        // one module's initial blocks.
        let mut module_candidates: Vec<String> = candidates
            .iter()
            .filter(|c| {
                matches!(
                    definitions.get(c.as_str()),
                    Some(SourceDefinition::Module(_))
                        | Some(SourceDefinition::Interface(_))
                        | Some(SourceDefinition::Program(_))
                )
            })
            .cloned()
            .collect();
        // §23.3.3: the tops elaborate (and their time-0 processes start) in
        // source order, not name order; library-adopted ones go last.
        module_candidates.sort_by_key(|c| def_source_pos.get(c).copied().unwrap_or(usize::MAX));
        if module_candidates.len() > 1 {
            // Multi-top design: synthesize `__xezim_multi_top` instantiating
            // every top-level module and elaborate that as the root.
            let mut wrapper = make_multi_top_wrapper(&module_candidates);
            // §6.6.7, §3.12.1: the root elaboration publishes the nettype
            // registry from its own items, and the `$unit` declarations were
            // copied into each source module's items only. Without them the
            // wrapper root registered no `$unit` nettype, so in a design with
            // two tops a net's resolution function never ran and the
            // one-driver rule was never checked.
            for n in top_level_nettypes.iter().rev() {
                wrapper.items.insert(
                    0,
                    ast::decl::ModuleItem::NettypeDeclaration(Box::new(n.clone())),
                );
            }
            let wrapper_name = wrapper.name.name.clone();
            definitions.insert(
                wrapper_name.clone(),
                SourceDefinition::Module(std::rc::Rc::new(wrapper)),
            );
            top_module = Some(wrapper_name);
            multi_top_modules = module_candidates.clone();
        } else if parse_pick_valid {
            // Keep top_module as-is — deterministic via source order.
        } else if candidates.len() == 1 {
            top_module = Some(candidates[0].clone());
        } else if candidates.len() > 1 {
            for c in &candidates {
                if definitions
                    .get(c)
                    .unwrap()
                    .items()
                    .iter()
                    .any(|item| matches!(item, ast::decl::ModuleItem::InitialConstruct(_)))
                {
                    top_module = Some(c.clone());
                    break;
                }
            }
        }
        // No candidate carried an `initial` (e.g. a file of several `class`
        // declarations with no module — common in §18 constrained-random
        // tests). Rather than failing with "No module found", fall back to the
        // first candidate so the design still elaborates: a single-class file
        // already behaved this way, and a multi-class file should too.
        if top_module.is_none() && !candidates.is_empty() {
            top_module = Some(candidates[0].clone());
        }
    }

    elaborate::relaxed_static::normalize(&mut definitions);
    let top_name = top_module.ok_or("No module found")?;
    // §3.12.1: one storage for each compilation-unit variable and net.
    unit_storage::settle(
        &mut definitions,
        unit_carrier.is_some(),
        &top_name,
        &top_level_vars,
        &top_level_nets,
        &top_level_params,
        &mut class_defs,
    );
    let top_def = definitions
        .get(&top_name)
        .ok_or_else(|| format!("Module '{}' not found", top_name))?;
    let params = crate::hasher::HashMap::default();

    let def_refs: crate::hasher::HashMap<String, elaborate::Definition> = definitions
        .iter()
        .filter_map(|(k, v)| {
            let def = match v {
                SourceDefinition::Module(m) => elaborate::Definition::Module(m),
                SourceDefinition::Interface(i) => elaborate::Definition::Interface(i),
                SourceDefinition::Program(p) => elaborate::Definition::Program(p),
                SourceDefinition::Class(c) => elaborate::Definition::Class(c),
                SourceDefinition::Package(p) => elaborate::Definition::Package(p),
                SourceDefinition::Typedef(t) => elaborate::Definition::Typedef(t),
                SourceDefinition::Udp(u) => elaborate::Definition::Udp(u),
            };
            Some((k.clone(), def))
        })
        .collect();

    let elab_def = match top_def {
        SourceDefinition::Module(m) => elaborate::Definition::Module(m),
        SourceDefinition::Interface(i) => elaborate::Definition::Interface(i),
        SourceDefinition::Program(p) => elaborate::Definition::Program(p),
        SourceDefinition::Class(c) => elaborate::Definition::Class(c),
        SourceDefinition::Package(p) => elaborate::Definition::Package(p),
        _ => {
            return Err(format!(
                "Top-level element '{}' is not a module or program",
                top_name
            ));
        }
    };
    // §3.12.1/§6.20/§23.11: evaluate the compilation unit's bind
    // constants with ordinary typed parameter elaboration, before a top's
    // declarations can shadow them.
    let _unit_bind_instances = elaborate::unit_bind_instances_scope(&top_level_binds);
    let unit_bind_params = if top_level_binds.is_empty() {
        crate::hasher::HashMap::default()
    } else {
        let mut unit = make_multi_top_wrapper(&[]);
        unit.name.name = "__xezim_bind_unit".into();
        unit.items.extend(
            top_level_params
                .iter()
                .cloned()
                .map(ast::decl::ModuleItem::ParameterDeclaration),
        );
        unit.items.extend(
            top_level_functions
                .iter()
                .cloned()
                .map(|f| ast::decl::ModuleItem::FunctionDeclaration(Box::new(f))),
        );
        elaborate::elaborate_module_with_defs(
            elaborate::Definition::Module(&unit),
            &params,
            Some(&def_refs),
            &top_level_imports,
            &top_level_lets,
            &[],
        )?
        .parameters
    };
    let mut phase_t = std::time::Instant::now();
    // §20.4 / §11.2.1: while the top module elaborates, its const-eval of
    // `$timeunit`/`$timeprecision` ($20.4, sv-2023) reads its own timescale
    // from `module_timescale_exp` (the `` `timescale ``/`timeunit`/CLI-derived
    // per-design-element table) via `MODULE_TIMESCALE_TLS`. Without the bind, a
    // `localparam int TU = $timeunit;` folded to 0.
    let _ts_guard = elaborate::ModuleTimescaleGuard::new(
        module_timescale_exp.get(elab_def.name()).copied().unwrap_or((-9, -9)),
    );
    let mut elab = elaborate::elaborate_module_with_defs(
        elab_def,
        &params,
        Some(&def_refs),
        &top_level_imports,
        &top_level_lets,
        &top_level_ooc_constraints,
    )?;
    elab_phase("elaborate top", &mut phase_t);
    elab.tick_s = tick_s;
    elab.module_timescale_exp = module_timescale_exp;
    elab.modules_without_timescale = modules_without_ts;
    // The top module's own unit/precision drives the default $time scaling and
    // $printtimescale when no per-scope entry is found.
    if let Some(&(u, p)) = elab.module_timescale_exp.get(&elab.name) {
        elab.timeunit_exp = u;
        elab.timeprecision_exp = p;
    }
    // `-override_timescale` also covers a synthetic multi-top wrapper, which
    // has no entry of its own.
    if let Some((u, p)) = module_timescale_cli().force {
        elab.timeunit_exp = u;
        elab.timeprecision_exp = p;
    }

    // The top's temporary declaration and constant-evaluation indexes are
    // no longer live. Release their pages before root rewriting and its
    // validation tables allocate another view of a large flat design.
    release_free_memory();
    oom_trace::checkpoint("elaborate.memory_released", &[]);

    // §23.11: find every bind target in one walk that elaborates only the
    // newly bound scopes on each step, then elaborate the root once more
    // with all of them, so a bound instance takes its place at the end of
    // its target. A design without resolved binds keeps the single walk.
    let mut bind_resolver = IncrementalBindResolver::new(&top_level_binds, &unit_bind_params);
    let rebuild = elaborate::inline_instantiations_with_binds(
        &mut elab,
        &def_refs,
        &isolated_ports,
        &top_level_binds,
        &mut |elab| bind_resolver.resolve_step(elab),
    )?;
    // §23.10.1: resolve the upward/absolute/self defparams the pass
    // collected at their declaring instances against the now-complete
    // scope tree. Each becomes a root-scope pending defparam the next pass
    // applies where the declaring scope's parameters are known.
    let mut defparam_seeds: Vec<elaborate::PendingDefparam> = Vec::new();
    let defparam_rebuild = elaborate::resolve_collected_defparams(&mut elab, &mut defparam_seeds);
    if !rebuild && !defparam_rebuild {
        for target in &bind_resolver.unresolved {
            log_eprintln(&format!(
                "[elab] no bind target instance '{}'; bind ignored",
                target
            ));
        }
        drop(bind_resolver);
    } else {
        // Release the Pass-1 bind index before rebuilding so it does not stay
        // resident across the second expansion pass (#721).
        drop(bind_resolver);
        for pass in 0..64 {
            for seed in &defparam_seeds {
                if let [param] = seed.path.as_slice() {
                    param_override_lists::check_defparam(
                        &elab, elab_def, param, seed.span, &seed.owner,
                    )?;
                }
            }
            let binds = std::mem::take(&mut elab.resolved_binds);
            let timescales = std::mem::take(&mut elab.module_timescale_exp);
            let without_timescale = std::mem::take(&mut elab.modules_without_timescale);
            let unit = elab.timeunit_exp;
            let precision = elab.timeprecision_exp;
            // Drop the previous elaborated design and return freed pages to the
            // OS BEFORE starting the replacement elaboration so Pass 1 and Pass
            // 2 never overlap in RAM (#721).
            drop(elab);
            release_free_memory();
            oom_trace::checkpoint("bind_rebuild.memory_released", &[("rebuild_pass", pass + 1)]);
            // §23.10.1: a single-segment resolved defparam targets the top's
            // own parameter, so apply it as a header override this pass.
            let mut pass_params = params.clone();
            for seed in &defparam_seeds {
                if seed.path.len() == 1 {
                    pass_params.insert(seed.path[0].clone(), seed.value.clone());
                }
            }
            elab = elaborate::elaborate_module_with_defs(
                elab_def,
                &pass_params,
                Some(&def_refs),
                &top_level_imports,
                &top_level_lets,
                &top_level_ooc_constraints,
            )?;
            elab.resolved_binds = binds;
            elab.tick_s = tick_s;
            elab.module_timescale_exp = timescales;
            elab.modules_without_timescale = without_timescale;
            elab.timeunit_exp = unit;
            elab.timeprecision_exp = precision;
            // §23.10.1: re-seed the resolved defparams so this pass applies
            // them as the root scope's pending defparams. A single-segment
            // seed targets the top's own parameter and is applied as the
            // header override built above, not as a pending defparam.
            elab.seeded_defparams = defparam_seeds
                .iter()
                .filter(|s| s.path.len() > 1)
                .cloned()
                .collect();
            elaborate::inline_instantiations_with_isolation(&mut elab, &def_refs, &isolated_ports)?;
            let mut again =
                resolve_instance_binds(&mut elab, &top_level_binds, &unit_bind_params)?;
            if elaborate::resolve_collected_defparams(&mut elab, &mut defparam_seeds) {
                again = true;
            }
            if !again {
                break;
            }
            if pass == 63 {
                return Err(
                    "bind/defparam hierarchy does not converge (§23.11/§23.10.1)".into(),
                );
            }
        }
    }
    if let Some(e) = elab.illegal_defparam.take() {
        return Err(e);
    }
    // §23.10.1: a pending defparam that still matches no instance after the
    // bind/defparam fixed point names no parameter of the design.
    if let Some((_, dp)) = elab.unmatched_defparams.first() {
        return Err(elaborate::span_error_of(
            &elab,
            dp.span,
            &dp.owner,
            &format!(
                "defparam '{}' names no instance or parameter at this scope; a \
                 defparam target shall name a parameter of an elaborated instance \
                 (IEEE 1800-2023 §23.10.1)",
                dp.path.join("."),
            ),
        ));
    }
    elaborate::validate_inlined_procedural_drivers(&elab)?;
    elaborate::validate_pending_cont_assigns(&elab)?;
    // §14.11/§14.12: cycle delays resolve against the default clocking of
    // their own scope. After inlining, every instance scope, pending
    // block, and scope's clocking blocks are registered.
    elaborate::resolve_default_clocking_scopes(&mut elab)?;
    elab_phase("inline instantiations", &mut phase_t);
    // §26.3: a bare `$unit` enum member that a package also declares reads
    // the `$unit` value at run time, not the last package registered.
    elaborate::reassert_unit_enum_members(&mut elab);
    // Re-register any compilation-unit-scope CLASS whose name a module
    // clobbered in `definitions`/`def_refs` (§3.13 class/module name-space
    // coexistence). `inline_instantiations` could not see it because the
    // module won the name-keyed slot; restore it into `elab.classes` under
    // its real class name so factory/type creation still resolves. Same
    // registration shape as the multi-top hoist below.
    for (cname, cd) in class_defs.iter() {
        if elab.classes.contains_key(cname) {
            continue;
        }
        elaborate::register_class_enum_members(cd, &mut elab);
        elab.classes.insert(
            cname.clone(),
            std::sync::Arc::new(elaborate::elaborate_class_with_params(
                cd,
                Some(&elab.parameters),
            )),
        );
    }
    // Re-register any compilation-unit-scope TYPEDEF whose name a hierarchy
    // kind clobbered in `definitions`/`def_refs` (§3.13/§6.18 data namespace).
    // `ordered_typedefs` never saw it because the module/interface/program/
    // package/UDP won the name-keyed slot; run it through the same
    // `process_typedef` path the normal elaboration uses so a `shared h;`
    // (handle typed via a clobbered typedef) still resolves at runtime.
    for (tname, td) in typedef_defs.iter() {
        if elab.typedef_types.contains_key(tname)
            && !matches!(
                elab.typedef_types.get(tname),
                Some(ast::types::DataType::Void(_))
            )
        {
            continue;
        }
        elaborate::process_typedef(td, &mut elab);
    }
    // §7.2/§23.3: port CONNECTIONS are emitted as continuous assigns during
    // inlining — after the in-module expansion pass — so an unpacked-struct
    // port connection (`assign s = u1.o;`) arrives here whole. Expand those
    // member-wise too, or the parent never sees any member of the value.
    elab_phase("class/typedef re-registration", &mut phase_t);
    elaborate::expand_whole_struct_continuous_assigns(&mut elab);
    elab_phase("whole-struct assign expansion", &mut phase_t);
    // §11.4.11: before any pass that counts or resolves the drivers of an
    // array element.
    elaborate::lower_array_conditionals(&mut elab);
    elab_phase("array conditionals", &mut phase_t);
    // §25.7.4: every connected module's task definitions are in hand.
    elaborate::resolve_exported_tasks(&mut elab)?;
    // §28.8: bidirectional switches need every terminal's drivers in hand.
    elaborate::validate_uwire_drivers(&elab)?;
    // §28.13/§28.14: a MOS output's strength follows its data net, also
    // through the bidirectional switches, which are still in hand here.
    elaborate::resolve_mos_strengths(&mut elab);
    elaborate::resolve_bidirectional_switches(&mut elab);
    // §6.6.7: fold user-defined nettype drivers — after inlining, so drivers
    // arriving from several instances through ports resolve together with any
    // written in the parent. Must precede the bitwise fold below.
    elaborate::stage_vpi_net_drivers(&mut elab);
    elaborate::resolve_user_nettype_drivers(&mut elab)?;
    elab_phase("switches and nettype drivers", &mut phase_t);
    oom_trace::model("switches and nettype drivers.model", &elab, None);
    // §7.2.2: a whole-struct continuous assign that arrived through inlining
    // still needs splitting into per-member assigns.
    elaborate::expand_unpacked_struct_assigns(&mut elab);
    elab_phase("unpacked-struct assign expansion", &mut phase_t);
    // §6.7.1: a net delay delays every driver of the net. Before the fold
    // below, which then resolves the drivers it moves onto a driver-side net.
    elaborate::apply_net_delays(&mut elab);
    // §10.11: the names an `alias` statement names are ONE physical net.
    // The unification renames the group's members onto one name, so their
    // drivers resolve together and every read of any of them sees the
    // resolved value.
    elaborate::unify_alias_nets(&mut elab)?;
    // §10.11 bit-overlay aliases (constant_select / concat members): partition
    // participating nets into cells, reassemble them and retarget their
    // drivers so aliased bits share one wire.
    elaborate::apply_alias_overlays(&mut elab);
    // §6.6.1: a net with several continuous drivers resolves them all.
    elaborate::resolve_multi_driver_nets(&mut elab);
    elab_phase("net delays and multi-driver nets", &mut phase_t);
    oom_trace::model("net delays and multi-driver nets.model", &elab, None);
    // §8.24: with no module/interface/program carrier (a class-only
    // file), compilation-unit out-of-block method definitions were
    // injected nowhere: body-check and link them explicitly, or they
    // are silently dropped. With a carrier they ride its items and
    // must not be attached twice.
    let (unit_fns, unit_tasks): (&[_], &[_]) = if unit_carrier.is_none() {
        (&top_level_functions, &top_level_tasks)
    } else {
        (&[], &[])
    };
    elaborate::validate_unit_method_bodies(&elab, &def_refs, unit_fns, unit_tasks)?;
    // Link `function ClassName::m(); ...` out-of-class bodies into their
    // classes — must run after inline_instantiations repopulates classes.
    elaborate::link_extern_methods(&mut elab, &def_refs, unit_fns, unit_tasks)?;
    elaborate::validate_out_of_block_visibility(&elab)?;
    // Multi-top hoist: a synthetic `__xezim_multi_top` wrapper flattens each
    // top-level module as a child instance (so its signals/initials are
    // namespaced and run), but the child-inline path drops module-LOCAL static
    // declarations (classes/typedefs). When a module is the sole root these
    // are registered globally; to keep multi-top behaviour identical, hoist
    // each top module's classes and typedefs here, exactly as root
    // elaboration does. This is what lets UVM's `class test` + factory
    // (`uvm_component_utils`) resolve when the testbench module is one of
    // several tops.
    if !multi_top_modules.is_empty() {
        for mname in &multi_top_modules {
            let Some(elaborate::Definition::Module(mdef)) = def_refs.get(mname) else {
                continue;
            };
            let extern_bodies = elaborate::ExternBodies::of(&mdef.items);
            for (at, item) in mdef.items.iter().enumerate() {
                match item {
                    ast::decl::ModuleItem::ClassDeclaration(cd) => {
                        elaborate::register_class_enum_members(cd, &mut elab);
                        // §8.24: the hoisted copy has its out-of-block bodies.
                        let cd = extern_bodies.complete(at, cd, &elab.typedef_types)?;
                        elab.classes.insert(
                            cd.name.name.clone(),
                            std::sync::Arc::new(elaborate::elaborate_class_with_params(
                                &cd,
                                Some(&elab.parameters),
                            )),
                        );
                    }
                    ast::decl::ModuleItem::TypedefDeclaration(td) => {
                        elaborate::process_typedef(td, &mut elab);
                    }
                    _ => {}
                }
            }
        }
    }
    // Every class is registered now (the hoists above included).
    elaborate::drop_forward_class_placeholders(&mut elab);
    // §8.24: every extern prototype must have been completed above.
    elaborate::validate_extern_methods_linked(&elab)?;
    elaborate::validate_class_fork_rules(&elab)?;
    // §8.25: a property typed through a specialization, sized now that every
    // class it may name is registered.
    elaborate::size_specialized_scope_properties(&mut elab);
    // Instance-scoped class handles (an interface's `proxy` handle) are only
    // known after inlining; the root pass above never saw them.
    elaborate::null_init_class_handles(&mut elab);
    // `decl_sites` and `seen_instance_paths` are only needed during
    // elaboration; release them before artifact writing or simulator
    // initialization (#721).
    elab.decl_sites = crate::shared_names::SharedNameMap::default();
    elab.seen_instance_paths = crate::hasher::HashSet::default();

    // §6.18/§8.26.4: a forward CLASS typedef (`typedef class Name;` /
    // `typedef interface class Name;`) must resolve to a real class.
    // `drop_forward_class_placeholders` just cleared the placeholder for every
    // defined class, so one still missing from `elab.classes` (and whose Void
    // placeholder remains) is a genuine unresolved forward — diagnose it. See
    // `#1713` item 20 (§8.26.4).
    for name in &elab.forward_class_names {
        let resolved = elab.classes.contains_key(name)
            || name
                .rsplit_once("::")
                .is_some_and(|(_, base)| elab.classes.contains_key(base));
        if !resolved
            && elab
                .typedef_types
                .get(name)
                .is_some_and(|dt| matches!(dt, crate::ast::types::DataType::Void(_)))
        {
            return Err(format!(
                "Forward class typedef '{}' never resolves to a declared class (IEEE 1800-2017 §6.18, §8.26.4)",
                name
            ));
        }
    }
    if std::env::var("XEZIM_ELAB_STATS").is_ok() {
        eprintln!(
            "[elab-stats] always_blocks={} initial_blocks={} cont_assigns={} pending_always={} pending_initial={} pending_cont_assign={} signals={} parameters={} arrays={} arrays_2d={} arrays_nd={} packed_struct_fields={}",
            elab.always_blocks.len(),
            elab.initial_blocks.len(),
            elab.continuous_assigns.len(),
            elab.pending_always.len(),
            elab.pending_initial.len(),
            elab.pending_cont_assign.len(),
            elab.signals.len(),
            elab.parameters.len(),
            elab.arrays.len(),
            elab.arrays_2d.len(),
            elab.arrays_nd.len(),
            elab.packed_struct_fields.len(),
        );
        // Bytewise breakdown via bincode serialize. Approximation only —
        // bincode is more compact than in-memory layout (no Vec capacity
        // slack, no padding, no String header) but the per-section relative
        // sizes correctly identify hot spots. On c910 hello this revealed
        // continuous_assigns at 394 MB, always_blocks at 193 MB, signals at
        // 173 MB — the three to target for memory work.
        let cfg = xez_bincode_config();
        let try_size = |label: &str, bytes: Result<Vec<u8>, _>| match bytes {
            Ok(b) => eprintln!("[elab-bytes-bincode] {}: {:>10} bytes", label, b.len()),
            Err(_) => eprintln!("[elab-bytes-bincode] {}: <serialize failed>", label),
        };
        try_size("always_blocks    ", bincode::serde::encode_to_vec(&elab.always_blocks, cfg));
        try_size("initial_blocks   ", bincode::serde::encode_to_vec(&elab.initial_blocks, cfg));
        try_size(
            "continuous_assigns",
            bincode::serde::encode_to_vec(&elab.continuous_assigns, cfg),
        );
        try_size("signals          ", bincode::serde::encode_to_vec(&elab.signals, cfg));
        try_size("parameters       ", bincode::serde::encode_to_vec(&elab.parameters, cfg));
        try_size("arrays           ", bincode::serde::encode_to_vec(&elab.arrays, cfg));
        try_size("arrays_2d        ", bincode::serde::encode_to_vec(&elab.arrays_2d, cfg));
        try_size("arrays_nd        ", bincode::serde::encode_to_vec(&elab.arrays_nd, cfg));
        try_size("functions        ", bincode::serde::encode_to_vec(&elab.functions, cfg));
        try_size("tasks            ", bincode::serde::encode_to_vec(&elab.tasks, cfg));
        try_size("typedefs         ", bincode::serde::encode_to_vec(&elab.typedefs, cfg));
        try_size("typedef_types    ", bincode::serde::encode_to_vec(&elab.typedef_types, cfg));
        try_size("classes          ", bincode::serde::encode_to_vec(&elab.classes, cfg));
        try_size("specify_delays   ", bincode::serde::encode_to_vec(&elab.specify_delays, cfg));
    }
    elab_phase("post-inline passes", &mut phase_t);
    oom_trace::model("elaboration complete", &elab, None);
    elaborate::check_packed_widths()?;
    Ok((definitions, elab))
}

/// Decode one suffix from legacy §23.11 specialization names. New binds
/// retain their source definitions and use `resolved_binds` instead.
/// Callers must first check for a real declaration with the complete name.
pub fn bind_spec_base(name: &str) -> &str {
    if let Some(pos) = name.rfind("__bind") {
        let tail = &name[pos + 6..];
        if !tail.is_empty() && tail.bytes().all(|b| b.is_ascii_digit()) {
            return &name[..pos];
        }
    }
    name
}

/// §23.11: the constant scope in which the index expressions of bind target
/// paths are evaluated. It is built the first time an index has to be
/// evaluated, once for module-scope directives and once for `$unit` ones,
/// instead of a copy of the design-wide parameter table per directive. The
/// declarations of a directive's own and enclosing scopes are laid over it
/// (found by a range scan of the sorted dotted keys) while that directive's
/// indices are evaluated, and taken off again by `leave`; the scope each
/// evaluation sees is the one formerly built per directive.
struct BindConstants<'a> {
    parameters: &'a crate::hasher::HashMap<String, Value>,
    top: &'a str,
    unit_params: &'a crate::hasher::HashMap<String, Value>,
    dotted: Option<Vec<&'a str>>,
    module: Option<crate::hasher::HashMap<String, Value>>,
    unit: Option<crate::hasher::HashMap<String, Value>>,
    entered: Option<bool>,
    undo: Vec<(&'a str, Option<Value>)>,
}

impl<'a> BindConstants<'a> {
    /// The scope of a directive whose enclosing scopes are `ancestors`
    /// (nearest first); laid over the shared base on the first call.
    fn scope(
        &mut self,
        unit_scope: bool,
        ancestors: &[&str],
    ) -> &crate::hasher::HashMap<String, Value> {
        let (parameters, top, unit_params) = (self.parameters, self.top, self.unit_params);
        let slot = if unit_scope {
            &mut self.unit
        } else {
            &mut self.module
        };
        let constants = slot.get_or_insert_with(|| {
            let mut constants = parameters.clone();
            if unit_scope {
                // §3.12.1/§23.11: $unit declarations cannot inherit a top's
                // same-named localparam when selecting their bind targets.
                constants.retain(|name, _| name.contains('.') || name.contains("::"));
                constants.extend(
                    unit_params
                        .iter()
                        .map(|(name, value)| (name.clone(), value.clone())),
                );
            }
            // Qualified constants remain available; nearer lexical
            // declarations replace bare names from enclosing scopes, never
            // from the target.
            for (key, value) in parameters {
                constants.insert(format!("{top}.{key}"), value.clone());
            }
            constants
        });
        if self.entered.is_none() {
            self.entered = Some(unit_scope);
            let dotted = self.dotted.get_or_insert_with(|| {
                let mut keys: Vec<&str> = parameters
                    .keys()
                    .filter(|key| key.contains('.'))
                    .map(String::as_str)
                    .collect();
                keys.sort_unstable();
                keys
            });
            for parent in ancestors.iter().rev() {
                let prefix = format!("{parent}.");
                let start = dotted.partition_point(|key| *key < prefix.as_str());
                for &key in dotted[start..]
                    .iter()
                    .take_while(|key| key.starts_with(&prefix))
                {
                    let local = &key[prefix.len()..];
                    let previous = constants.insert(local.to_string(), parameters[key].clone());
                    self.undo.push((local, previous));
                }
            }
        }
        constants
    }

    /// Take the scope laid over by `scope` off the base again.
    fn leave(&mut self) {
        let Some(unit_scope) = self.entered.take() else {
            return;
        };
        let constants = if unit_scope {
            self.unit.as_mut()
        } else {
            self.module.as_mut()
        }
        .expect("entered scope has a base");
        for (local, previous) in self.undo.drain(..).rev() {
            match previous {
                Some(value) => {
                    constants.insert(local.to_string(), value);
                }
                None => {
                    constants.remove(local);
                }
            }
        }
    }
}

fn bind_directive_matches(
    previous: &ast::decl::BindDirective,
    b: &ast::decl::BindDirective,
) -> bool {
    previous.span == b.span
        && previous.instantiation.module_name.name == b.instantiation.module_name.name
        && previous.gen_scope == b.gen_scope
        && previous
            .instantiation
            .instances
            .iter()
            .map(|i| &i.name.name)
            .eq(b.instantiation.instances.iter().map(|i| &i.name.name))
}

/// Deduplicate only after lexical instance lookup falls through to a type.
/// This uses the same directive identity as the per-target deduplication,
/// with the target type added to keep different host lists separate.
struct TypeBind<'a>(&'a ast::decl::BindDirective);

impl PartialEq for TypeBind<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0.target_module.name == other.0.target_module.name
            && bind_directive_matches(self.0, other.0)
    }
}

impl Eq for TypeBind<'_> {}

impl std::hash::Hash for TypeBind<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let b = self.0;
        b.target_module.name.hash(state);
        b.span.start.hash(state);
        b.span.end.hash(state);
        b.gen_scope.hash(state);
        b.instantiation.module_name.name.hash(state);
        for inst in &b.instantiation.instances {
            inst.name.name.hash(state);
        }
    }
}

fn unvisited_bind_hosts<'a, 'h, T>(
    seen: &mut crate::hasher::HashMap<TypeBind<'a>, usize>,
    bind: &'a ast::decl::BindDirective,
    hosts: &'h [T],
    start: usize,
) -> &'h [T] {
    // Each visit requests a suffix of this round's host list. An old site
    // can visit the new hosts before a new site requests the whole list.
    // Keep the first directive seen at each target and visit only the gap.
    let visited_from = seen.entry(TypeBind(bind)).or_insert(hosts.len());
    let end = *visited_from;
    *visited_from = end.min(start);
    &hosts[*visited_from..end]
}

fn collect_bind_ancestors<'a>(scope: &'a str) -> Vec<&'a str> {
    let mut ancestors = vec![scope];
    let mut ancestor = scope;
    while let Some((parent, _)) = ancestor.rsplit_once('.') {
        ancestors.push(parent);
        ancestor = parent;
    }
    ancestors
}

fn find_lexical_bind_target<T: std::borrow::Borrow<str> + Eq + std::hash::Hash>(
    ancestors: &[&str],
    target_module: &str,
    host_paths: &crate::hasher::HashSet<T>,
) -> Option<String> {
    ancestors
        .iter()
        .filter(|parent| !parent.is_empty())
        .map(|parent| format!("{parent}.{target_module}"))
        .chain(std::iter::once(target_module.to_string()))
        .find(|candidate| host_paths.contains(candidate.as_str()))
}

fn eval_bind_path_target<T: std::borrow::Borrow<str> + Eq + std::hash::Hash>(
    path: &[ast::expr::HierPathSegment],
    target_module_name: &str,
    top_name: &str,
    unit_scope: bool,
    ancestors: &[&str],
    host_paths: &crate::hasher::HashSet<T>,
    constants: &mut BindConstants<'_>,
) -> Result<Option<String>, String> {
    let mut joined = String::new();
    for segment in path {
        if !joined.is_empty() {
            joined.push('.');
        }
        joined.push_str(&segment.name.name);
        for select in &segment.selects {
            let constants = constants.scope(unit_scope, ancestors);
            let value = elaborate::const_eval_i64_with_params(select, Some(constants))
                .ok_or_else(|| {
                    format!(
                        "nonconstant bind target index in '{}' (§23.11)",
                        target_module_name
                    )
                })?;
            use std::fmt::Write as _;
            let _ = write!(joined, "[{value}]");
        }
    }
    let absolute = joined.strip_prefix("$root.").unwrap_or(&joined);
    let rooted = absolute.strip_prefix(&format!("{}.", top_name));
    let mut candidates = Vec::new();
    if absolute == top_name {
        candidates.push(String::new());
    }
    if let Some(p) = rooted {
        candidates.push(p.to_string());
    }
    if joined.starts_with("$root.") {
        candidates.push(absolute.to_string());
    } else {
        for parent in ancestors {
            if !parent.is_empty() {
                candidates.push(format!("{parent}.{joined}"));
            }
        }
        candidates.push(joined);
    }
    Ok(candidates
        .into_iter()
        .find(|p| host_paths.contains(p.as_str())))
}

/// Incremental §23.11 target resolver: indexes only newly instantiated
/// hierarchy per round and returns newly matched `(target_path, directives)`
/// pairs as a worklist.
struct IncrementalBindResolver<'a> {
    unit_binds: &'a [ast::decl::BindDirective],
    unit_params: &'a crate::hasher::HashMap<String, Value>,
    host_paths: crate::hasher::HashSet<crate::shared_names::SharedName>,
    hosts_of: crate::hasher::HashMap<
        crate::shared_names::SharedName,
        Vec<crate::shared_names::SharedName>,
    >,
    indexed_instances: usize,
    top_indexed: bool,
    scanned_bind_sites: usize,
    scanned_unit_binds: bool,
    path_site_resolved: crate::hasher::HashSet<usize>,
    path_site_complete: crate::hasher::HashSet<usize>,
    /// Path targets no pass resolved, as the last step found them.
    unresolved: Vec<String>,
}

impl<'a> IncrementalBindResolver<'a> {
    fn new(
        unit_binds: &'a [ast::decl::BindDirective],
        unit_params: &'a crate::hasher::HashMap<String, Value>,
    ) -> Self {
        Self {
            unit_binds,
            unit_params,
            host_paths: crate::hasher::HashSet::default(),
            hosts_of: crate::hasher::HashMap::default(),
            indexed_instances: 0,
            top_indexed: false,
            scanned_bind_sites: 0,
            scanned_unit_binds: false,
            path_site_resolved: crate::hasher::HashSet::default(),
            path_site_complete: crate::hasher::HashSet::default(),
            unresolved: Vec::new(),
        }
    }

    fn resolve_step(
        &mut self,
        elab: &mut elaborate::ElaboratedModule,
    ) -> Result<Vec<(String, Vec<ast::decl::BindDirective>)>, String> {
        let mut new_hosts_start: crate::hasher::HashMap<&str, usize> =
            crate::hasher::HashMap::default();
        if !self.top_indexed {
            self.top_indexed = true;
            let empty = crate::shared_names::SharedName::from("");
            self.host_paths.insert(empty.clone());
            let list = self
                .hosts_of
                .entry(crate::shared_names::SharedName::from(elab.name.as_str()))
                .or_default();
            new_hosts_start
                .entry(elab.name.as_str())
                .or_insert(list.len());
            list.push(empty);
        }
        for inst in &elab.instances[self.indexed_instances..] {
            self.host_paths.insert(inst.path.clone());
            let list = self.hosts_of.entry(inst.def_name.clone()).or_default();
            new_hosts_start
                .entry(inst.def_name.as_str())
                .or_insert(list.len());
            list.push(inst.path.clone());
        }
        self.indexed_instances = elab.instances.len();

        if elab.bind_sites.is_empty() && self.unit_binds.is_empty() {
            return Ok(Vec::new());
        }

        let mut order: Vec<String> = Vec::new();
        let mut by_target: crate::hasher::HashMap<String, Vec<ast::decl::BindDirective>> =
            crate::hasher::HashMap::default();
        let mut type_candidates = 0;
        {
            let mut seen_types = crate::hasher::HashMap::default();
            let mut constants = BindConstants {
                parameters: &elab.parameters,
                top: &elab.name,
                unit_params: self.unit_params,
                dotted: None,
                module: None,
                unit: None,
                entered: None,
                undo: Vec::new(),
            };

            let mod_site_count = elab.bind_sites.len();
            let unit_count = self.unit_binds.len();
            for idx in 0..(mod_site_count + unit_count) {
                let (scope, b, unit_scope, site_id, is_new) = if idx < mod_site_count {
                    let (ref sc, ref bd) = elab.bind_sites[idx];
                    (
                        sc.as_str(),
                        bd,
                        false,
                        unit_count + idx,
                        idx >= self.scanned_bind_sites,
                    )
                } else {
                    let u_idx = idx - mod_site_count;
                    (
                        "",
                        &self.unit_binds[u_idx],
                        true,
                        u_idx,
                        !self.scanned_unit_binds,
                    )
                };

                if !is_new && new_hosts_start.is_empty() {
                    continue;
                }
                if !b.target_path.is_empty() && self.path_site_complete.contains(&site_id) {
                    continue;
                }

                let ancestors = collect_bind_ancestors(scope);
                let mut targets = Vec::new();
                if b.target_path.is_empty() {
                    if let Some(instance) = find_lexical_bind_target(
                        &ancestors,
                        &b.target_module.name,
                        &self.host_paths,
                    ) {
                        targets.push(instance);
                    } else if let Some(all_hosts) = self.hosts_of.get(b.target_module.name.as_str())
                    {
                        let start = if is_new {
                            0
                        } else if let Some(&s) = new_hosts_start.get(b.target_module.name.as_str())
                        {
                            s
                        } else {
                            all_hosts.len()
                        };
                        let hosts = unvisited_bind_hosts(&mut seen_types, b, all_hosts, start);
                        type_candidates += hosts.len();
                        targets.extend(hosts.iter().map(|p| p.to_string()));
                    }
                } else {
                    let mut total_paths = 0usize;
                    let mut matched_paths = 0usize;
                    for path in std::iter::once(&b.target_path).chain(b.extra_paths.iter()) {
                        total_paths += 1;
                        if let Some(target) = eval_bind_path_target(
                            path,
                            &b.target_module.name,
                            &elab.name,
                            unit_scope,
                            &ancestors,
                            &self.host_paths,
                            &mut constants,
                        )? {
                            matched_paths += 1;
                            targets.push(target);
                        }
                    }
                    constants.leave();
                    if matched_paths > 0 {
                        self.path_site_resolved.insert(site_id);
                    }
                    if matched_paths == total_paths {
                        self.path_site_complete.insert(site_id);
                    }
                }
                targets.sort();
                targets.dedup();
                for target in targets {
                    let bound = elab.resolved_binds.entry(target.clone()).or_default();
                    if !bound.iter().any(|prev| bind_directive_matches(prev, b)) {
                        bound.push(b.clone());
                        let entry = by_target.entry(target.clone()).or_insert_with(|| {
                            order.push(target);
                            Vec::new()
                        });
                        entry.push(b.clone());
                    }
                }
            }
        }

        self.scanned_bind_sites = elab.bind_sites.len();
        self.scanned_unit_binds = true;

        oom_trace::note(
            "bind.target_resolution",
            &[("recheck", 0), ("type_candidates", type_candidates)],
        );

        if order.is_empty() {
            let mut unresolved = Vec::new();
            let unit_count = self.unit_binds.len();
            for (idx, (_, b)) in elab.bind_sites.iter().enumerate() {
                let site_id = unit_count + idx;
                if !b.target_path.is_empty() && !self.path_site_resolved.contains(&site_id) {
                    unresolved.push(
                        b.target_path
                            .iter()
                            .map(|s| s.name.name.as_str())
                            .collect::<Vec<_>>()
                            .join("."),
                    );
                }
            }
            for (idx, b) in self.unit_binds.iter().enumerate() {
                if !b.target_path.is_empty() && !self.path_site_resolved.contains(&idx) {
                    unresolved.push(
                        b.target_path
                            .iter()
                            .map(|s| s.name.name.as_str())
                            .collect::<Vec<_>>()
                            .join("."),
                    );
                }
            }
            unresolved.sort();
            unresolved.dedup();
            // Reported once by whichever pass ends the fixed point: here
            // when no bind resolved, else the final root elaboration.
            self.unresolved = unresolved;
            return Ok(Vec::new());
        }

        Ok(order
            .into_iter()
            .map(|t| {
                let list = by_target.remove(&t).expect("target in by_target");
                (t, list)
            })
            .collect())
    }
}

/// §23.11: select targets using effective hierarchy and lexical constants.
fn resolve_instance_binds(
    elab: &mut elaborate::ElaboratedModule,
    unit_binds: &[ast::decl::BindDirective],
    unit_params: &crate::hasher::HashMap<String, Value>,
) -> Result<bool, String> {
    let sites = elab
        .bind_sites
        .iter()
        .map(|(scope, b)| (scope.as_str(), b, false))
        .chain(unit_binds.iter().map(|b| ("", b, true)));
    if elab.bind_sites.is_empty() && unit_binds.is_empty() {
        return Ok(false);
    }
    // A target names an instance by path or a module by name: index both
    // once, so selecting a target is a lookup rather than a scan.
    let mut host_paths: crate::hasher::HashSet<&str> = crate::hasher::HashSet::default();
    let mut hosts_of = crate::hasher::HashMap::<&str, Vec<&str>>::default();
    host_paths.insert("");
    hosts_of.entry(elab.name.as_str()).or_default().push("");
    for i in &elab.instances {
        host_paths.insert(i.path.as_str());
        hosts_of
            .entry(i.def_name.as_str())
            .or_default()
            .push(i.path.as_str());
    }
    let mut constants = BindConstants {
        parameters: &elab.parameters,
        top: &elab.name,
        unit_params,
        dotted: None,
        module: None,
        unit: None,
        entered: None,
        undo: Vec::new(),
    };
    let mut changed = false;
    let mut unresolved = Vec::new();
    let mut seen_types = crate::hasher::HashMap::default();
    let mut type_candidates = 0;
    for (scope, b, unit_scope) in sites {
        let ancestors = collect_bind_ancestors(scope);
        let mut targets = Vec::new();
        if b.target_path.is_empty() {
            // §23.11: a single identifier can name an instance as well as a
            // module/interface type. Lexical instance lookup takes priority,
            // including when an unrelated type has the same spelling.
            if let Some(instance) =
                find_lexical_bind_target(&ancestors, &b.target_module.name, &host_paths)
            {
                targets.push(instance);
            } else if let Some(all_hosts) = hosts_of.get(b.target_module.name.as_str()) {
                let hosts = unvisited_bind_hosts(&mut seen_types, b, all_hosts, 0);
                type_candidates += hosts.len();
                targets.extend(hosts.iter().map(|p| p.to_string()));
            }
        } else {
            for path in std::iter::once(&b.target_path).chain(b.extra_paths.iter()) {
                if let Some(target) = eval_bind_path_target(
                    path,
                    &b.target_module.name,
                    &elab.name,
                    unit_scope,
                    &ancestors,
                    &host_paths,
                    &mut constants,
                )? {
                    targets.push(target);
                }
            }
            constants.leave();
        }
        if targets.is_empty() && !b.target_path.is_empty() {
            unresolved.push(
                b.target_path
                    .iter()
                    .map(|s| s.name.name.as_str())
                    .collect::<Vec<_>>()
                    .join("."),
            );
        }
        targets.sort();
        targets.dedup();
        for target in targets {
            let bound = elab.resolved_binds.entry(target).or_default();
            if !bound.iter().any(|previous| bind_directive_matches(previous, b)) {
                bound.push(b.clone());
                changed = true;
            }
        }
    }
    oom_trace::note(
        "bind.target_resolution",
        &[("recheck", 1), ("type_candidates", type_candidates)],
    );
    if !changed {
        unresolved.sort();
        unresolved.dedup();
        for target in unresolved {
            log_eprintln(&format!(
                "[elab] no bind target instance '{}'; bind ignored",
                target
            ));
        }
    }
    Ok(changed)
}

pub(crate) fn collect_instantiated_modules(
    items: &[ast::decl::ModuleItem],
    set: &mut std::collections::HashSet<String>,
) {
    for item in items {
        match item {
            ast::decl::ModuleItem::Bind(b) => {
                set.insert(b.instantiation.module_name.name.clone());
            }
            ast::decl::ModuleItem::ModuleInstantiation(mi) => {
                set.insert(mi.module_name.name.clone());
            }
            ast::decl::ModuleItem::GenerateIf(gi) => {
                for (_cond, items) in &gi.branches {
                    collect_instantiated_modules(items, set);
                }
            }
            ast::decl::ModuleItem::GenerateFor(gf) => collect_instantiated_modules(&gf.items, set),
            // A stdcell netlist routinely instantiates cells inside generate
            // regions, named generate blocks, and generate-case arms — these
            // were invisible to the library resolver, so `-v`/`-y` never
            // adopted the cell and elaboration failed with
            // "Module 'X' instantiated but not found".
            ast::decl::ModuleItem::GenerateRegion(gr) => {
                collect_instantiated_modules(&gr.items, set)
            }
            ast::decl::ModuleItem::GenerateCase(gc) => {
                for arm in &gc.arms {
                    collect_instantiated_modules(&arm.items, set);
                }
            }
            _ => {}
        }
    }
}

/// Build a synthetic wrapper module that instantiates each uninstantiated
/// top-level module once, with no port connections (top-level ports are left
/// unconnected, matching how simulators elaborate a module with unused ports).
/// Used as the single elaboration root for multi-top designs
/// (IEEE 1800-2017 §23.3.3). Each instance is named after its module so `%m`
/// reads `__xezim_multi_top.<module>`.
fn make_multi_top_wrapper(modules: &[String]) -> ast::module::ModuleDeclaration {
    use ast::decl::{HierarchicalInstance, ModuleInstantiation};
    let items: Vec<ast::decl::ModuleItem> = modules
        .iter()
        .map(|name| {
            ast::decl::ModuleItem::ModuleInstantiation(ModuleInstantiation {
                strength: None,
                module_name: ast::Identifier {
                    name: name.clone(),
                    span: ast::Span::dummy(),
                },
                params: None,
                instances: vec![HierarchicalInstance {
                    decl: crate::ast::binding::Bound::UNSET,
                    name: ast::Identifier {
                        name: name.clone(),
                        span: ast::Span::dummy(),
                    },
                    dimensions: vec![],
                    connections: vec![],
                    gen_indices: vec![],
                    span: ast::Span::dummy(),
                }],
                scope: None,
                span: ast::Span::dummy(),
            })
        })
        .collect();
    ast::module::ModuleDeclaration {
        default_net_type: Some(ast::types::NetType::Wire),
        lexical_parent: None,
        attrs: vec![],
        kind: ast::module::ModuleKind::Module,
        lifetime: None,
        name: ast::Identifier {
            name: MULTI_TOP_WRAPPER.to_string(),
            span: ast::Span::dummy(),
        },
        params: vec![],
        ports: ast::module::PortList::Empty,
        items,
        let_sampled_usage_spans: Vec::new(),
        endlabel: None,
        span: ast::Span::dummy(),
    }
}

fn resolve_library_modules(
    primary: &[ast::Description],
    include_dirs: &[String],
    mut lib_macros: LibraryMacros,
    lib_cli: &LibraryCli,
) -> Result<(
    crate::hasher::HashMap<String, SourceDefinition>,
    crate::hasher::HashMap<String, (i32, i32)>,
), String> {
    let mut definitions = crate::hasher::HashMap::default();
    let mut timescales = crate::hasher::HashMap::default();
    fn collect_sv_files(
        dir: &std::path::Path,
        exts: &[String],
        out: &mut Vec<std::path::PathBuf>,
    ) -> Result<(), String> {
        let entries =
            std::fs::read_dir(dir).map_err(|e| format!("read_dir '{}': {}", dir.display(), e))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("read_dir '{}': {}", dir.display(), e))?;
            let path = entry.path();
            if path.is_dir() {
                collect_sv_files(&path, exts, out)?;
                continue;
            }
            let Some(ext) = path.extension().and_then(|s| s.to_str()) else {
                continue;
            };
            if exts.iter().any(|e| e == ext) {
                out.push(path);
            }
        }
        Ok(())
    }

    // `+libext+<ext>` REPLACES the default extension list (commercial
    // semantics); without it, `-y` searches .v/.sv/.V as before.
    let exts: Vec<String> = match &lib_cli.lib_exts {
        Some(list) => list.clone(),
        None => vec!["v".into(), "sv".into(), "V".into()],
    };

    let mut files: Vec<(std::path::PathBuf, bool)> = Vec::new();
    // `-y` semantics are ON-DEMAND (§33.3 / every commercial tool and
    // iverilog): a directory supplies `<module>.<ext>` when `module` is
    // unresolved — nothing else in it is ever read. Eager-parsing the whole
    // directory both poisoned runs with unrelated files' parse errors
    // (Verilator's test_regress `t/` holds ~9400 files, many deliberately
    // broken) and cost multi-GB RSS on big trees. Collect candidates only;
    // parsing happens lazily in the adoption loop below, with a one-time
    // full-scan fallback for libraries whose file names do not match their
    // module names (the historical xezim behavior).
    let mut pending: Vec<std::path::PathBuf> = Vec::new();
    for dir in &lib_cli.lib_dirs {
        let path = std::path::Path::new(dir);
        if path.is_dir() {
            let mut found = Vec::new();
            collect_sv_files(path, &exts, &mut found)?;
            // Directory order is the filesystem's; the files are read, and
            // their macros defined, in a fixed order instead.
            found.sort();
            pending.extend(found);
        }
    }
    // `-v <file>`: an explicit library FILE (any extension). Indexed like a
    // `-y` hit — its modules are adopted only when needed, never tops.
    for f in &lib_cli.lib_files {
        let path = std::path::PathBuf::from(f);
        if !path.is_file() {
            return Err(format!("-v library file not found: {}", f));
        }
        files.push((path, true));
    }

    // Index every library file's module/interface/program definitions (and
    // non-forward typedefs) by name WITHOUT adopting them yet. §23.3.2: a
    // library directory supplies definitions only to satisfy *unresolved*
    // instantiations. Adopting everything poisons the primary design's global
    // scope — sv-tests points `-I` at ivltests/ (~1000 unrelated single-file
    // tests), whose modules carry internal typedefs/enums (e.g. an unrelated
    // `typedef word word_darray[];`) that then fail the §6.18 base-type check
    // in a test that never mentions them.
    let mut lib: crate::hasher::HashMap<String, SourceDefinition> = Default::default();
    // A library file's typedefs, each with its file and the compilation-unit
    // imports that precede it there (§3.12.1, §26.3).
    #[allow(clippy::type_complexity)]
    let mut lib_typedefs: Vec<(
        Rc<ast::decl::TypedefDeclaration>,
        u32,
        Vec<ast::decl::ImportDeclaration>,
    )> = Vec::new();
    // §3.12.1, §26.3: the compilation-unit imports of a library file that
    // precede each of its definitions, for the colliding-name qualification
    // of an adopted definition.
    let mut lib_imports: crate::hasher::HashMap<String, Vec<ast::decl::ImportDeclaration>> =
        Default::default();
    let mut scanned_paths: Vec<std::path::PathBuf> = Vec::new();
    let mut parse_issue_files: Vec<std::path::PathBuf> = Vec::new();
    let mut lib_origins: crate::hasher::HashMap<String, (std::path::PathBuf, bool, &'static str)> =
        Default::default();
    // Every indexed file's preprocessed text and line map (by definition
    // name), so a diagnostic inside an ADOPTED definition names its own file;
    // and the packages library files declared, which are never compiled.
    let mut lib_sources = elaborate::LibrarySources::default();
    // Per entry of `lib_sources.files`: its file, and whether it preprocessed
    // without errors (see `preprocess_adopted_lib`).
    let mut indexed: Vec<(std::path::PathBuf, bool)> = Vec::new();
    fn library_unit_name(file: u32) -> String {
        format!("$__xz_lib_unit_{file}")
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum LibraryIndexOrigin {
        ExplicitV,
        DirectYHit,
        SpeculativeYScan,
    }

    /// Fast pre-parse check for speculative `-y` directory scans (#1863):
    /// returns true iff `preprocessed` (comments already stripped) contains a
    /// standalone design-unit keyword outside string literals. Files that are
    /// purely `` `include `` fragments (case-item bodies, parameter-port lists,
    /// etc.) lack any such keyword and are skipped without parsing or emitting
    /// spurious standalone parse errors.
    fn has_standalone_design_keyword(preprocessed: &str) -> bool {
        let bytes = preprocessed.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            let b = bytes[i];
            if b == b'"' {
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' {
                        i += 2;
                    } else if bytes[i] == b'"' {
                        i += 1;
                        break;
                    } else {
                        i += 1;
                    }
                }
                continue;
            }
            if b.is_ascii_alphabetic() || b == b'_' {
                let start = i;
                i += 1;
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'$')
                {
                    i += 1;
                }
                if matches!(
                    &preprocessed[start..i],
                    "module"
                        | "macromodule"
                        | "interface"
                        | "program"
                        | "primitive"
                        | "typedef"
                        | "package"
                ) {
                    return true;
                }
                continue;
            }
            i += 1;
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    fn index_library_file(
        path: std::path::PathBuf,
        origin: LibraryIndexOrigin,
        include_dirs: &[String],
        lib_macros: &mut LibraryMacros,
        lib_cli: &LibraryCli,
        lib: &mut crate::hasher::HashMap<String, SourceDefinition>,
        lib_typedefs: &mut Vec<(
            Rc<ast::decl::TypedefDeclaration>,
            u32,
            Vec<ast::decl::ImportDeclaration>,
        )>,
        lib_imports: &mut crate::hasher::HashMap<String, Vec<ast::decl::ImportDeclaration>>,
        scanned_paths: &mut Vec<std::path::PathBuf>,
        parse_issue_files: &mut Vec<std::path::PathBuf>,
        lib_origins: &mut crate::hasher::HashMap<String, (std::path::PathBuf, bool, &'static str)>,
        lib_sources: &mut elaborate::LibrarySources,
        indexed: &mut Vec<(std::path::PathBuf, bool)>,
        timescales: &mut crate::hasher::HashMap<String, (i32, i32)>,
    ) {
        let explicit_v = origin == LibraryIndexOrigin::ExplicitV;
        let speculative = origin == LibraryIndexOrigin::SpeculativeYScan;
        let source = match read_library_file(&path) {
            Ok(s) => s,
            Err(e) => {
                if !speculative {
                    eprintln!(
                        "Warning: library file '{}' unreadable: {}",
                        path.display(),
                        e
                    );
                }
                return;
            }
        };
        let mut pp = preprocessor::Preprocessor::new();
        for dir in include_dirs {
            pp.add_include_dir(std::path::PathBuf::from(dir));
        }
        pp.inherit_defines(&lib_macros.next, &lib_macros.command_line);
        let preprocessed = pp.preprocess_file(&source, Some(&path));
        if speculative && !has_standalone_design_keyword(&preprocessed) {
            return;
        }
        scanned_paths.push(path.clone());
        // §22.5.1, §3.12.1: under `--carry-lib-macros` the library files
        // share one compilation unit, so a macro this file defines (or an
        // `include` of the design's headers defines) stays defined for every
        // library file read after it, and one it undefines is gone. Otherwise
        // each file starts from the same macros again.
        if !speculative {
            lib_macros.after_file(lib_cli.macro_carry, &pp, &path);
        }
        let line_map = pp.take_line_map();
        // A missing `include or illegal directive in a library file: nothing
        // else reports the preprocessor's list on this path.
        if !speculative {
            for e in pp.errors() {
                eprintln!("{}", e);
            }
        }
        let preprocessed_cleanly = pp.errors().is_empty();
        let mut result = sv_parser::parse_for_file(&preprocessed, Some(&path));
        // Spans index the re-parsed text; it is the preprocessed text again
        // (nothing is left to expand), so the map applies to it.
        let line_map = line_map.filter(|_| result.source_text == preprocessed);
        let file_label = path.display().to_string();
        let render = |d: &diagnostics::Diagnostic| {
            diagnostics::render_diagnostic(d, &result.source_text, line_map.as_ref(), &file_label)
        };
        if explicit_v && lib_cli.primitive_verbose {
            let mut modules = 0usize;
            let mut primitives = 0usize;
            for desc in &result.source.descriptions {
                match desc {
                    ast::Description::Module(m) => {
                        modules += 1;
                        eprintln!(
                            "[primitive-verbose] parsed module '{}' from -v '{}'",
                            m.name.name,
                            path.display()
                        );
                    }
                    ast::Description::Udp(u) => {
                        primitives += 1;
                        eprintln!(
                            "[primitive-verbose] parsed UDP '{}' from -v '{}': ports={} rows={} sequential={} init={:?}",
                            u.name.name,
                            path.display(),
                            u.ports.len(),
                            u.rows.len(),
                            u.is_sequential,
                            u.init
                        );
                    }
                    ast::Description::Interface(i) => eprintln!(
                        "[primitive-verbose] parsed interface '{}' from -v '{}'",
                        i.name.name,
                        path.display()
                    ),
                    ast::Description::Program(p) => eprintln!(
                        "[primitive-verbose] parsed program '{}' from -v '{}'",
                        p.name.name,
                        path.display()
                    ),
                    _ => {}
                }
            }
            eprintln!(
                "[primitive-verbose] -v parse summary '{}': bytes={} descriptions={} modules={} primitives={} errors={} warnings={}",
                path.display(),
                source.len(),
                result.source.descriptions.len(),
                modules,
                primitives,
                result.errors.len(),
                result.warnings.len()
            );
            if !result.errors.is_empty() || !result.warnings.is_empty() {
                eprintln!(
                    "[primitive-verbose] detailed parser diagnostics for -v '{}':",
                    path.display()
                );
                for diagnostic in result.errors.iter().chain(result.warnings.iter()).take(16) {
                    eprintln!("{}", render(diagnostic));
                }
            }
        }
        // A half-parsed library file silently loses every definition after the
        // point of failure — the classic "-v vendor.v then Module 'X' not
        // found". Surface it: file:line:col per error (first three), located
        // through the line map in the original (possibly `include`d) file.
        if !result.errors.is_empty() && !speculative {
            eprintln!(
                "Warning: library file '{}': {} parse error(s) — definitions after the first error may be lost:",
                path.display(),
                result.errors.len()
            );
            for e in result.errors.iter().take(3) {
                eprintln!("{}", render(e));
            }
            if result.errors.len() > 3 {
                eprintln!("  ... and {} more", result.errors.len() - 3);
            }
            parse_issue_files.push(path.clone());
        }
        // §3.12.1: a library file has its own compilation unit. Put its
        // types and constants in a private scope, then import it into the
        // definitions from that file so ANSI ports and bodies see the same
        // declarations. Only adoption publishes the scope.
        let file_index = lib_sources.files.len() as u32;
        let has_unit_types = result.source.descriptions.iter().any(|desc| {
            matches!(desc,
                ast::Description::TypedefDecl(_)
                    | ast::Description::PackageItem(
                        ast::decl::PackageItem::Typedef(_) | ast::decl::PackageItem::Parameter(_)
                    ))
        });
        let unit_subroutines = || -> Vec<ast::decl::ModuleItem> {
            result
                .source
                .descriptions
                .iter()
                .filter_map(|desc| match desc {
                    ast::Description::PackageItem(ast::decl::PackageItem::Function(f)) => {
                        Some(ast::decl::ModuleItem::FunctionDeclaration(f.clone()))
                    }
                    ast::Description::PackageItem(ast::decl::PackageItem::Task(t)) => {
                        Some(ast::decl::ModuleItem::TaskDeclaration(t.clone()))
                    }
                    _ => None,
                })
                .collect()
        };
        let mut unit_package = None;
        let unit_items = if has_unit_types {
            use ast::decl::{ImportDeclaration, ImportItem, ModuleItem, PackageItem};
            let span = ast::Span::dummy();
            let name = ast::Identifier {
                name: library_unit_name(file_index),
                span,
            };
            let items = result
                .source
                .descriptions
                .iter()
                .filter_map(|desc| match desc {
                    ast::Description::TypedefDecl(td) => {
                        Some(PackageItem::Typedef(Box::new(td.clone())))
                    }
                    ast::Description::ImportDecl(import) => Some(PackageItem::Import(import.clone())),
                    ast::Description::PackageItem(
                        item @ (PackageItem::Typedef(_)
                        | PackageItem::Parameter(_)
                        | PackageItem::Function(_)
                        | PackageItem::Task(_)
                        | PackageItem::Import(_)),
                    ) => Some(item.clone()),
                    _ => None,
                })
                .collect();
            unit_package = Some(ast::module::PackageDeclaration {
                attrs: vec![],
                lifetime: None,
                name: name.clone(),
                items,
                endlabel: None,
                span,
            });
            vec![ModuleItem::ImportDeclaration(ImportDeclaration {
                items: vec![ImportItem {
                    package: name,
                    item: None,
                    span,
                }],
                span,
            })]
        } else {
            unit_subroutines()
        };
        elaborate::lower_verilog_2005_initializers(Some(&path), &mut result.source.descriptions);
        let mut defined: Vec<String> = Vec::new();
        let mut unit_imports: Vec<ast::decl::ImportDeclaration> = Vec::new();
        let mut has_typedef = false;
        for desc in result.source.descriptions {
            let name = match &desc {
                ast::Description::Module(m) => Some(&m.name.name),
                ast::Description::Interface(i) => Some(&i.name.name),
                ast::Description::Program(p) => Some(&p.name.name),
                _ => None,
            };
            if let Some(name) = name
                && !unit_imports.is_empty()
                && !lib.contains_key(name)
            {
                lib_imports.insert(name.clone(), unit_imports.clone());
            }
            match desc {
                ast::Description::ImportDecl(imp)
                | ast::Description::PackageItem(ast::decl::PackageItem::Import(imp)) => {
                    unit_imports.push(imp);
                }
                ast::Description::Module(mut m) => {
                    let name = m.name.name.clone();
                    if !lib.contains_key(&name) {
                        m.items.splice(..0, unit_items.iter().cloned());
                        lib.insert(name.clone(), SourceDefinition::Module(Rc::new(m)));
                        defined.push(name.clone());
                        lib_origins.insert(name, (path.clone(), explicit_v, "module"));
                    }
                }
                ast::Description::Interface(mut i) => {
                    let name = i.name.name.clone();
                    if !lib.contains_key(&name) {
                        if has_unit_types {
                            i.items.splice(..0, unit_items.iter().cloned());
                        }
                        lib.insert(name.clone(), SourceDefinition::Interface(Rc::new(i)));
                        defined.push(name.clone());
                        lib_origins.insert(name, (path.clone(), explicit_v, "interface"));
                    }
                }
                ast::Description::Program(mut p) => {
                    let name = p.name.name.clone();
                    if !lib.contains_key(&name) {
                        if has_unit_types {
                            p.items.splice(..0, unit_items.iter().cloned());
                        }
                        lib.insert(name.clone(), SourceDefinition::Program(Rc::new(p)));
                        defined.push(name.clone());
                        lib_origins.insert(name, (path.clone(), explicit_v, "program"));
                    }
                }
                // A non-forward typedef may fill a forward typedef the primary
                // design actually declared; adopted below, never blanket. A
                // forward typedef, class or package is never pulled from a
                // library dir (that is the scope-poisoning we avoid).
                ast::Description::TypedefDecl(t) if !t.forward => {
                    lib_typedefs.push((Rc::new(t), file_index, unit_imports.clone()));
                    has_typedef = true;
                }
                // A library file supplies definitions to unresolved
                // instantiations only; its packages are not compiled. Keep
                // where one was declared, for the "not found" error of an
                // import that expected it.
                ast::Description::Package(p)
                    if !(explicit_v && sv_parser::RELAX_LIBRARY_PACKAGES.get()) =>
                {
                    let at = line_map
                        .as_ref()
                        .and_then(|m| m.location_string(&result.source_text, p.name.span))
                        .unwrap_or_else(|| file_label.clone());
                    lib_sources
                        .ignored_packages
                        .entry(p.name.name.clone())
                        .or_insert((at, file_label.clone()));
                }
                // §29: a UDP defined in a `-v`/`-y` library file (vendor
                // stdcell). Adopted on demand like a library module.
                ast::Description::Udp(u) => {
                    let name = u.name.name.clone();
                    if !lib.contains_key(&name) {
                        lib.insert(name.clone(), SourceDefinition::Udp(Rc::new(u)));
                        defined.push(name.clone());
                        lib_origins.insert(name, (path.clone(), explicit_v, "UDP"));
                    }
                }
                _ => {}
            }
        }
        if !defined.is_empty() || has_typedef {
            if let Some(package) = unit_package {
                let name = package.name.name.clone();
                lib.insert(name.clone(), SourceDefinition::Package(Rc::new(package)));
                defined.push(name);
            }
            for name in defined {
                if let Some(&(u, p)) = pp.module_timescales.get(&name) {
                    timescales.insert(name.clone(), (elaborate::secs_to_exp(u), elaborate::secs_to_exp(p)));
                }
                lib_sources.def_file.insert(name, file_index);
            }
            lib_sources
                .files
                .push((file_label, result.source_text.into(), line_map));
            indexed.push((path, preprocessed_cleanly));
        }
    }

    for (path, explicit_v) in files {
        index_library_file(
            path,
            if explicit_v {
                LibraryIndexOrigin::ExplicitV
            } else {
                LibraryIndexOrigin::DirectYHit
            },
            include_dirs,
            &mut lib_macros,
            lib_cli,
            &mut lib,
            &mut lib_typedefs,
            &mut lib_imports,
            &mut scanned_paths,
            &mut parse_issue_files,
            &mut lib_origins,
            &mut lib_sources,
            &mut indexed,
            &mut timescales,
        );
    }

    // Instantiated module/interface/program names inside a definition's body.    // Instantiated module/interface/program names inside a definition's body.
    fn instantiations(def: &SourceDefinition, out: &mut std::collections::HashSet<String>) {
        let items = match def {
            SourceDefinition::Module(m) => &m.items,
            SourceDefinition::Interface(i) => &i.items,
            SourceDefinition::Program(p) => &p.items,
            _ => return,
        };
        collect_instantiated_modules(items, out);
    }

    // Adopt only library modules that satisfy an unresolved instantiation
    // reachable from the explicitly-compiled design, transitively (a pulled-in
    // library module may itself instantiate further library modules).
    let mut known = std::collections::HashSet::new();
    let mut forward_types = std::collections::HashSet::new();
    let mut referrers = std::collections::HashMap::<String, std::collections::BTreeSet<String>>::new();
    let mut seed = std::collections::HashSet::new();
    for desc in primary {
        let (name, items) = match desc {
            ast::Description::Module(m) => (&m.name.name, m.items.as_slice()),
            ast::Description::Interface(i) => (&i.name.name, i.items.as_slice()),
            ast::Description::Program(p) => (&p.name.name, p.items.as_slice()),
            ast::Description::Package(p) => (&p.name.name, &[][..]),
            ast::Description::Class(c) => (&c.name.name, &[][..]),
            ast::Description::Udp(u) => (&u.name.name, &[][..]),
            ast::Description::TypedefDecl(t) => {
                if t.forward {
                    forward_types.insert(t.name.name.clone());
                } else {
                    forward_types.remove(&t.name.name);
                }
                (&t.name.name, &[][..])
            }
            ast::Description::Bind(b) => {
                seed.insert(b.instantiation.module_name.name.clone());
                continue;
            }
            _ => continue,
        };
        known.insert(name.clone());
        let mut nested = vec![(name.as_str(), items)];
        while let Some((scope, items)) = nested.pop() {
            let mut refs = std::collections::HashSet::new();
            collect_instantiated_modules(items, &mut refs);
            for n in &refs {
                referrers.entry(n.clone()).or_default().insert(scope.to_owned());
            }
            seed.extend(refs);
            for item in items {
                if let ast::decl::ModuleItem::NestedModule(m) = item {
                    known.insert(m.name.name.clone());
                    nested.push((&m.name.name, &m.items));
                }
            }
        }
    }
    // Resolved in a fixed order: library files are read, and under
    // `--carry-lib-macros` their macros defined (§22.5.1), in the order
    // their modules are resolved.
    let mut work: Vec<String> = seed.into_iter().collect();
    work.sort_unstable_by(|a, b| b.cmp(a));
    let mut unresolved: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut adopted_from_v = 0usize;
    let mut adopted: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut full_scan_done = false;
    // §26.3 (#300): adopted definitions need the primary design's colliding-name
    // qualification before `scope_tree::adopt` reads their declaration names.
    let adopted_qual = pkg_scope::prepare_adopted_qualification();
    while let Some(name) = work.pop() {
        if known.contains(&name) || definitions.contains_key(&name) {
            continue;
        }
        // Lazy `-y` resolution: try `<dir>/<name>.<ext>` first — the one
        // file the flag's contract says may define this module. Only when
        // that misses does the (one-time) full directory scan run, which
        // keeps name-mismatched libraries working at the old cost.
        if !lib.contains_key(&name) && !pending.is_empty() {
            let mut hit: Vec<std::path::PathBuf> = Vec::new();
            for dir in &lib_cli.lib_dirs {
                for ext in &exts {
                    let cand = std::path::Path::new(dir).join(format!("{name}.{ext}"));
                    if let Some(pos) = pending.iter().position(|p| p == &cand) {
                        hit.push(pending.remove(pos));
                    }
                }
            }
            for path in hit {
                index_library_file(
                    path,
                    LibraryIndexOrigin::DirectYHit,
                    include_dirs,
                    &mut lib_macros,
                    lib_cli,
                    &mut lib,
                    &mut lib_typedefs,
                    &mut lib_imports,
                    &mut scanned_paths,
                    &mut parse_issue_files,
                    &mut lib_origins,
                    &mut lib_sources,
                    &mut indexed,
                    &mut timescales,
                );
            }
            if !lib.contains_key(&name) && !full_scan_done {
                full_scan_done = true;
                for path in std::mem::take(&mut pending) {
                    index_library_file(
                        path,
                        LibraryIndexOrigin::SpeculativeYScan,
                        include_dirs,
                        &mut lib_macros,
                        lib_cli,
                        &mut lib,
                        &mut lib_typedefs,
                        &mut lib_imports,
                        &mut scanned_paths,
                        &mut parse_issue_files,
                        &mut lib_origins,
                        &mut lib_sources,
                        &mut indexed,
                        &mut timescales,
                    );
                }
            }
        }
        if let Some(def) = lib.get(&name) {
            if let Some((path, from_v, kind)) = lib_origins.get(&name) {
                // Record every adoption (both -v and -y) so `--dump-merged-sv`
                // can append the library files the design actually needed and
                // produce a standalone-rebuildable artifact.
                record_adopted_lib_file(path.clone(), &name);
                if *from_v {
                    adopted_from_v += 1;
                    if lib_cli.primitive_verbose {
                        eprintln!(
                            "[primitive-verbose] adopting {} '{}' from -v '{}' to resolve an instantiation",
                            kind,
                            name,
                            path.display()
                        );
                    }
                }
            }
            let mut more = std::collections::HashSet::new();
            instantiations(def, &mut more);
            let mut more: Vec<String> = more.into_iter().collect();
            more.sort_unstable_by(|a, b| b.cmp(a));
            // §3.12.1: the library file's own compilation unit, as written.
            let mut lib_unit = None;
            if let Some(&file) = lib_sources.def_file.get(&name) {
                let unit = library_unit_name(file);
                if let Some(decl @ SourceDefinition::Package(p)) = lib.get(&unit) {
                    lib_unit = Some(&**p);
                    if adopted.insert(unit.clone()) {
                        let mut decl = decl.clone();
                        if let Some(q) = &adopted_qual {
                            pkg_scope::qualify_adopted_definition(q, &mut decl, None, &[])?;
                        }
                        scope_tree::adopt(&mut decl);
                        definitions.insert(unit, decl);
                    }
                }
            }
            let mut def = def.clone();
            if let Some(q) = &adopted_qual {
                let imports = lib_imports.get(&name).map_or(&[][..], Vec::as_slice);
                pkg_scope::qualify_adopted_definition(q, &mut def, lib_unit, imports)?;
            }
            scope_tree::adopt(&mut def);
            definitions.insert(name.clone(), def);
            adopted.insert(name.clone());
            for n in more {
                referrers.entry(n.clone()).or_default().insert(name.clone());
                if !known.contains(&n) && !definitions.contains_key(&n) {
                    work.push(n);
                }
            }
        } else {
            unresolved.insert(name);
        }
    }
    if lib_cli.primitive_verbose && !lib_cli.lib_files.is_empty() {
        let indexed_from_v = lib_origins
            .values()
            .filter(|(_, from_v, _)| *from_v)
            .count();
        eprintln!(
            "[primitive-verbose] -v resolution summary: files={} indexed_definitions={} adopted={} unresolved={}",
            lib_cli.lib_files.len(),
            indexed_from_v,
            adopted_from_v,
            unresolved.len()
        );
        for name in &unresolved {
            eprintln!(
                "[primitive-verbose] unresolved definition '{}' after scanning explicit -v files",
                name
            );
        }
    }
    // Detailed context for names the libraries could not supply — printed here,
    // where the library scan is in scope, so the eventual "instantiated but not
    // found" elaboration error arrives with its cause already on the terminal.
    if !unresolved.is_empty() && (!lib.is_empty() || !lib_cli.lib_files.is_empty()) {
        // Print EVERY unresolved name — a truncated list once hid 2 of a
        // customer design's 10 missing vendor cells.
        for name in unresolved.iter() {
            let mut line = format!(
                "note: module '{}' not defined in the design and not found among {} definition(s) indexed from {} library file(s)",
                name,
                lib.len(),
                scanned_paths.len()
            );
            // WHO references it — so the user can judge whether the reference
            // is live (a real missing cell) or sits in a branch elaboration
            // never enters (in which case this note is advisory only; the
            // textual scan cannot evaluate generate/parameter conditions).
            if let Some(refs) = referrers.get(name) {
                let shown: Vec<String> = refs
                    .iter()
                    .take(4)
                    .map(|r| match lib_origins.get(r) {
                        Some((path, _, _)) => format!("'{}' ({})", r, path.display()),
                        None => format!("'{}'", r),
                    })
                    .collect();
                line.push_str(&format!(" — instantiated in: {}", shown.join(", ")));
                if refs.len() > 4 {
                    line.push_str(&format!(" and {} more", refs.len() - 4));
                }
                line.push_str(
                    "; if that reference sits in a generate/`ifdef branch that never elaborates, this note is advisory and no model is needed",
                );
            }
            // Case mismatch is a classic netlist/lib mismatch.
            if let Some(close) = lib
                .keys()
                .find(|k| k.eq_ignore_ascii_case(name) && k.as_str() != name.as_str())
            {
                line.push_str(&format!(
                    " — did you mean '{}'? (module names are case-sensitive)",
                    close
                ));
            }
            // Primitive-looking text without an indexed UDP usually means the
            // parser lost the declaration after an earlier syntax error.
            let prim_pat = format!("primitive {}", name);
            let prim_pat2 = format!("primitive  {}", name);
            if let Some(f) = scanned_paths.iter().find(|p| {
                read_library_file(p)
                    .map(|s| s.contains(&prim_pat) || s.contains(&prim_pat2))
                    .unwrap_or(false)
            }) {
                line.push_str(&format!(
                    " — '{}' contains a UDP `primitive` with this name, but parsing did not recover its definition; rerun with --primitive-verbose",
                    f.display()
                ));
            }
            elab_diag(line);
        }
        for f in parse_issue_files.iter().take(3) {
            eprintln!(
                "note: '{}' had parse errors (see warnings above) — its definitions may be incomplete",
                f.display()
            );
        }
    }

    // §6.18: fill a forward typedef the primary design declared (`typedef
    // name;`) from a library file's real typedef — only those, never blanket.
    // A forward typedef in the design may be filled by a `-y` file that no
    // unresolved module ever pulled in. If any remain unfilled and unscanned
    // candidates exist, do the full scan now — old behavior, but only paid
    // when this actually matters.
    if !pending.is_empty() && !forward_types.is_empty() {
        for path in std::mem::take(&mut pending) {
            index_library_file(
                path,
                LibraryIndexOrigin::SpeculativeYScan,
                include_dirs,
                &mut lib_macros,
                lib_cli,
                &mut lib,
                &mut lib_typedefs,
                &mut lib_imports,
                &mut scanned_paths,
                &mut parse_issue_files,
                &mut lib_origins,
                &mut lib_sources,
                &mut indexed,
                &mut timescales,
            );
        }
    }
    // `definitions` holds only adopted definitions here: the forward
    // typedefs to fill are the primary design's (`forward_types`). The first
    // library typedef of a name fills it, in the meaning it has in its own
    // file: its file's compilation unit is adopted with it, and it is
    // qualified with the unit-scope imports that precede it there (§3.12.1,
    // §26.3).
    for (t, file, imports) in lib_typedefs {
        let name = t.name.name.clone();
        let replace_forward = forward_types.contains(&name)
            && match definitions.get(&name) {
                None => true,
                Some(SourceDefinition::Typedef(e)) => e.forward,
                Some(_) => false,
            };
        if replace_forward {
            let unit = library_unit_name(file);
            let mut lib_unit = None;
            if let Some(decl @ SourceDefinition::Package(p)) = lib.get(&unit) {
                lib_unit = Some(&**p);
                if adopted.insert(unit.clone()) {
                    let mut decl = decl.clone();
                    if let Some(q) = &adopted_qual {
                        pkg_scope::qualify_adopted_definition(q, &mut decl, None, &[])?;
                    }
                    scope_tree::adopt(&mut decl);
                    definitions.insert(unit, decl);
                }
            }
            let mut def = SourceDefinition::Typedef(t);
            if let Some(q) = &adopted_qual {
                pkg_scope::qualify_adopted_definition(q, &mut def, lib_unit, &imports)?;
            }
            definitions.insert(name, def);
        }
    }
    // Publish only the files an adopted definition came from.
    #[allow(clippy::type_complexity)]
    let mut slots: Vec<
        Option<(String, std::sync::Arc<str>, Option<sv_parser::source_map::LineMap>)>,
    > = std::mem::take(&mut lib_sources.files)
        .into_iter()
        .map(Some)
        .collect();
    let mut renumber: crate::hasher::HashMap<u32, u32> = Default::default();
    let mut def_file: crate::hasher::HashMap<String, u32> = Default::default();
    #[allow(clippy::type_complexity)]
    let mut adopted_texts: std::collections::HashMap<
        std::path::PathBuf,
        (u32, Option<std::sync::Arc<str>>),
    > = Default::default();
    for (name, i) in std::mem::take(&mut lib_sources.def_file) {
        if !adopted.contains(&name) {
            continue;
        }
        let j = match renumber.get(&i) {
            Some(&j) => j,
            None => {
                let Some(file) = slots.get_mut(i as usize).and_then(Option::take) else {
                    continue;
                };
                // `preprocess_adopted_lib`'s text: of the first read that an
                // adopted definition came from, for a file named twice.
                if let Some((path, clean)) = indexed.get(i as usize) {
                    let text = clean.then(|| file.1.clone());
                    match adopted_texts.entry(path.clone()) {
                        std::collections::hash_map::Entry::Occupied(mut e) => {
                            if i < e.get().0 {
                                e.insert((i, text));
                            }
                        }
                        std::collections::hash_map::Entry::Vacant(e) => {
                            e.insert((i, text));
                        }
                    }
                }
                let j = lib_sources.files.len() as u32;
                lib_sources.files.push(file);
                renumber.insert(i, j);
                j
            }
        };
        def_file.insert(name, j);
    }
    lib_sources.def_file = def_file;
    if let Ok(mut g) = adopted_lib_texts_cell().lock() {
        g.extend(adopted_texts.into_iter().map(|(p, (_, t))| (p, t)));
    }
    elaborate::set_elab_library_sources(lib_sources);
    timescales.retain(|name, _| adopted.contains(name));
    Ok((definitions, timescales))
}

/// Set the log file for simulation output. Placeholder.
pub fn log_println(s: &str) {
    println!("{}", s);
}
pub fn log_eprintln(s: &str) {
    eprintln!("{}", s);
}
