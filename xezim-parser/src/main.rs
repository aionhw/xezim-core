//! sv-parse: SystemVerilog parser CLI
//!
//! Usage: sv-parse [OPTIONS] <files...>
//!
//! Options:
//!   --ena-vhd       Enable VHDL inputs (default off)
//!   --dump-tokens   Print token stream
//!   --dump-ast      Print parsed AST (Rust Debug format)
//!   --dump-json     Print parsed AST as JSON — one object per file
//!                   (fields: file, source_text, ast, errors, warnings)
//!   --check         Parse only, report errors (default)
//!   -I <dir>        Add include directory
//!   -D <name=val>   Define preprocessor macro
//!   --help          Show this help

use std::process;
use sv_parser::diagnostics::render_diagnostic;
use sv_parser::*;

fn main() {
    let args: Vec<String> = std::env::args().collect();

    if args.len() < 2 || args.contains(&"--help".to_string()) {
        eprintln!("sv-parse: SystemVerilog parser (IEEE 1800-2017/2023)");
        eprintln!();
        eprintln!("Usage: sv-parse [OPTIONS] <files...>");
        eprintln!();
        eprintln!("Options:");
        eprintln!("  --ena-vhd       Enable VHDL source checks (default off)");
        eprintln!("  --std=08|19     VHDL revision with --ena-vhd");
        eprintln!("  --dump-tokens   Print token stream");
        eprintln!("  --dump-ast      Print parsed AST (Rust Debug format)");
        eprintln!("  --dump-json     Print parsed AST as JSON");
        eprintln!("  --check         Parse and report errors (default)");
        eprintln!("  -I <dir>        Add include directory");
        eprintln!("  -D <name=val>   Define preprocessor macro");
        eprintln!("  --help          Show this help");
        process::exit(0);
    }

    let mut files = Vec::new();
    let mut include_dirs = Vec::new();
    let mut defines = Vec::new();
    let mut dump_tokens = false;
    let mut dump_ast = false;
    let mut dump_json = false;

    let mut ena_vhd = false;
    let mut std = None;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--dump-tokens" => dump_tokens = true,
            "--dump-ast" => dump_ast = true,
            "--dump-json" => dump_json = true,
            "--check" => {}
            "--ena-vhd" => ena_vhd = true,
            arg if arg.starts_with("--std=") => {
                std = Some(vhdl::VhdlStd::from_arg(&arg[6..]).unwrap_or_else(|| {
                    eprintln!("Error: expected --std=08 or --std=19 with --ena-vhd");
                    process::exit(2)
                }));
            }
            "-I" => {
                i += 1;
                if i < args.len() {
                    include_dirs.push(args[i].clone());
                }
            }
            "-D" => {
                i += 1;
                if i < args.len() {
                    let def = &args[i];
                    if let Some(eq) = def.find('=') {
                        defines.push((def[..eq].to_string(), def[eq + 1..].to_string()));
                    } else {
                        defines.push((def.clone(), "1".to_string()));
                    }
                }
            }
            _ if args[i].starts_with("-I") => {
                include_dirs.push(args[i][2..].to_string());
            }
            _ if args[i].starts_with("-D") => {
                let def = &args[i][2..];
                if let Some(eq) = def.find('=') {
                    defines.push((def[..eq].to_string(), def[eq + 1..].to_string()));
                } else {
                    defines.push((def.to_string(), "1".to_string()));
                }
            }
            _ => files.push(args[i].clone()),
        }
        i += 1;
    }

    if !ena_vhd && (std.is_some() || files.iter().any(|f| vhdl::is_vhdl_path(f))) {
        eprintln!("Error: VHDL inputs and options require --ena-vhd");
        process::exit(2);
    }
    if files.is_empty() {
        eprintln!("Error: no input files");
        process::exit(1);
    }

    let inc_refs: Vec<&str> = include_dirs.iter().map(|s| s.as_str()).collect();
    let def_refs: Vec<(&str, &str)> = defines
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();

    let mut total_errors = 0;
    let mut total_warnings = 0;
    let mut total_modules = 0;

    for file in &files {
        if ena_vhd && vhdl::is_vhdl_path(file) {
            use vhdl_lang::{Severity, SeverityMap, Source, VHDLParser, VHDLStandard};
            let bytes = std::fs::read(file).unwrap_or_else(|e| {
                eprintln!("Error: {file}: {e}");
                process::exit(1)
            });
            let text: String = bytes.into_iter().map(char::from).collect();
            let source = Source::inline(std::path::Path::new(file), &text);
            let parser = VHDLParser::new(match std.unwrap_or_default() {
                vhdl::VhdlStd::V2008 => VHDLStandard::VHDL2008,
                vhdl::VhdlStd::V2019 => VHDLStandard::VHDL2019,
            });
            let mut diagnostics = Vec::new();
            let design = parser.parse_design_source(&source, &mut diagnostics);
            let severity = SeverityMap::default();
            total_modules += design.design_units.len();
            let mut errors = Vec::new();
            let mut warnings = Vec::new();
            for d in diagnostics {
                let pos = d.pos.range().start;
                let msg = format!(
                    "{file}:{}:{}: {}",
                    pos.line + 1,
                    pos.character + 1,
                    d.message
                );
                match severity[d.code] {
                    Some(Severity::Error) => errors.push(msg),
                    Some(Severity::Warning) => warnings.push(msg),
                    _ => continue,
                }
            }
            total_errors += errors.len();
            total_warnings += warnings.len();
            for msg in errors.iter().chain(&warnings) {
                eprintln!("{msg}");
            }
            if dump_ast {
                println!("{design:#?}");
            }
            if dump_tokens {
                for (tokens, _) in &design.design_units {
                    for token in tokens {
                        println!("{token:?}");
                    }
                }
            }
            if dump_json {
                eprintln!("Error: --dump-json supports SystemVerilog inputs only");
                process::exit(2);
            }
            continue;
        }
        if dump_tokens {
            let content = match std::fs::read_to_string(file) {
                Ok(c) => c,
                Err(e) => {
                    eprintln!("Error: {}: {}", file, e);
                    total_errors += 1;
                    continue;
                }
            };
            let tokens = tokenize_for_file(&content, Some(file));
            for tok in &tokens {
                println!(
                    "{:?} {:?} @ {}..{}",
                    tok.kind, tok.text, tok.span.start, tok.span.end
                );
            }
            continue;
        }

        let result = match parse_file(file, &inc_refs, &def_refs) {
            Ok(r) => r,
            Err(e) => {
                eprintln!("Error: {}", e);
                total_errors += 1;
                continue;
            }
        };

        for err in &result.preprocess_errors {
            eprintln!("{}", err);
        }
        let map = result.line_map.as_ref();
        for diag in result.errors.iter().chain(&result.warnings) {
            eprintln!(
                "{}",
                render_diagnostic(diag, &result.source_text, map, file)
            );
        }

        total_errors += result.errors.len() + result.preprocess_errors.len();
        total_warnings += result.warnings.len();
        total_modules += result.source.descriptions.len();

        if dump_ast {
            println!("{:#?}", result.source);
        }

        #[cfg(feature = "json-cli")]
        if dump_json {
            let envelope = serde_json::json!({
                "file": file,
                "source_text": result.source_text,
                "ast": result.source,
                "errors": result.errors,
                "warnings": result.warnings,
            });
            // JSONL: one object per file, single line — ready for
            // line-buffered consumers (xevdb's sv.py reads one per file).
            println!(
                "{}",
                serde_json::to_string(&envelope).expect("ast serialization")
            );
        }

        #[cfg(not(feature = "json-cli"))]
        if dump_json {
            eprintln!("--dump-json requires the `json-cli` cargo feature");
            process::exit(2);
        }
    }

    eprintln!(
        "Parsed {} file(s): {} module(s), {} error(s), {} warning(s)",
        files.len(),
        total_modules,
        total_errors,
        total_warnings,
    );

    if total_errors > 0 {
        process::exit(1);
    }
}
