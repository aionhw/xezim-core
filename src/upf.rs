//! IEEE 1801 (Unified Power Format) — a simulation subset.
//!
//! What is modelled, and where the standard says so (IEEE 1801-2015):
//! * supply nets / ports / `connect_supply_net` / `set_domain_supply_net`
//!   (§6.23, §6.24, §6.10, §6.39): a supply net is a 1-bit state signal
//!   (1 = FULL_ON, 0 = OFF, x = UNDETERMINED) plus a voltage; the testbench
//!   drives the top-level supply ports through the `UPF` package functions
//!   `supply_on` / `supply_off` / `supply_partial_on` and reads them back with
//!   `get_supply_on_state` / `get_supply_voltage` (§B.2 UPF package).
//! * `create_power_switch` (§6.20): the output supply follows the input
//!   supply while an `-on_state` boolean over the control ports holds and is
//!   OFF otherwise; an x control gives UNDETERMINED.
//! * `create_power_domain` (§6.11) with `-elements`: the domain is powered
//!   when its primary power AND ground nets are on (§4.4 simulation
//!   semantics). While it is not, every variable, net and output of the
//!   domain's elements (recursively) is corrupted to x and holds x until the
//!   next write after power-up — modelled with `force`/`release`.
//! * `set_isolation` (§6.41) / `set_isolation_control`: while the isolation
//!   control is active the receiver reads the clamp value at the domain
//!   boundary. Element-specific strategies take precedence over domain-wide
//!   strategies. A domain switching OFF with
//!   its isolation control inactive is reported (the classic missing-
//!   isolation-enable check).
//! * `set_retention` (§6.49): the retention elements are exempt from
//!   corruption (their value survives power-down).
//! * `set_level_shifter`, `add_port_state`, `create_pst`, `add_pst_state`,
//!   `add_power_state`, supply sets: parsed and reported, no simulation
//!   effect (level shifters are functionally transparent; PST analysis is a
//!   static check).
//! * `load_upf` (relative to the including file), `set_design_top`,
//!   `set_scope`, `set`/`$var`, `puts`, comments, brace lists, backslash
//!   continuations.
//!
//! Implementation: the UPF files are read before elaboration and turned into
//! SystemVerilog glue — a `UPF` package (supply functions writing the top
//! module's supply state hierarchically) and processes appended to the TOP
//! module (switch/domain state, corruption, isolation, messages). Everything
//! downstream is ordinary elaboration and simulation.
use std::collections::HashMap;
use std::sync::Mutex;

use crate::ast::Description;
use crate::ast::decl::{
    ImportDeclaration, ModuleItem, PackageItem, ParamConnection, ParamValue, ParameterKind,
    PortConnection, TypedefDeclaration,
};
use crate::ast::expr::ExprKind;
use crate::ast::module::{ModuleDeclaration, PackageDeclaration, PortList};
use crate::ast::types::PortDirection;
use crate::ast::types::{DataType, SimpleType, TypeName, UnpackedDimension};

#[derive(Default)]
struct Config {
    files: Vec<String>,
    top: Option<String>,
}

static CONFIG: Mutex<Option<Config>> = Mutex::new(None);

/// `--upf <file>` (repeatable).
pub fn add_upf_file(path: String) {
    CONFIG
        .lock()
        .unwrap()
        .get_or_insert_with(Config::default)
        .files
        .push(path);
}

/// `--upf-top </path/to/instance>`: the design instance the UPF scope refers
/// to (else the first instance of the `set_design_top` module is used).
pub fn set_upf_top(path: String) {
    CONFIG
        .lock()
        .unwrap()
        .get_or_insert_with(Config::default)
        .top = Some(path);
}

pub fn upf_configured() -> bool {
    CONFIG
        .lock()
        .unwrap()
        .as_ref()
        .is_some_and(|c| !c.files.is_empty())
}

// ---------------------------------------------------------------------------
// Tcl-subset reader
// ---------------------------------------------------------------------------

/// Incremental Tcl-subset reader. One command is tokenized at a time so that
/// a `set` executed by an earlier command is visible to `$var` in the next.
/// Handles `#` comments, `;` and newline separators, backslash continuations,
/// `{...}` (nested), `"..."` words, and `$var` substitution from `set`.
struct CommandReader {
    chars: Vec<char>,
    pos: usize,
}

impl CommandReader {
    fn new(text: &str) -> Self {
        let joined = text.replace("\\\r\n", " ").replace("\\\n", " ");
        Self {
            chars: joined.chars().collect(),
            pos: 0,
        }
    }

    /// Read the next command, substituting `$var` with the *current* `vars`.
    /// Returns `None` once the input is exhausted.
    fn next_command(&mut self, vars: &HashMap<String, String>) -> Option<Vec<String>> {
        let chars = &self.chars;
        let n = chars.len();
        let mut cur: Vec<String> = Vec::new();
        while self.pos < n {
            let c = chars[self.pos];
            if c == '\n' || c == ';' {
                self.pos += 1;
                if !cur.is_empty() {
                    return Some(cur);
                }
                continue;
            }
            if c.is_whitespace() {
                self.pos += 1;
                continue;
            }
            if c == '#' && cur.is_empty() {
                while self.pos < n && chars[self.pos] != '\n' {
                    self.pos += 1;
                }
                continue;
            }
            if c == '{' {
                let mut depth = 0;
                let start = self.pos + 1;
                let mut j = self.pos;
                while j < n {
                    match chars[j] {
                        '{' => depth += 1,
                        '}' => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        _ => {}
                    }
                    j += 1;
                }
                let word: String = chars[start..j.min(n)].iter().collect();
                cur.push(word);
                self.pos = j + 1;
                continue;
            }
            if c == '"' {
                let mut j = self.pos + 1;
                let mut word = String::new();
                while j < n && chars[j] != '"' {
                    if chars[j] == '\\' && j + 1 < n {
                        j += 1;
                    }
                    word.push(chars[j]);
                    j += 1;
                }
                cur.push(substitute_vars(&word, vars));
                self.pos = j + 1;
                continue;
            }
            if c == '[' {
                let mut depth = 0;
                let start = self.pos;
                let mut j = self.pos;
                while j < n {
                    match chars[j] {
                        '[' => depth += 1,
                        ']' => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        _ => {}
                    }
                    j += 1;
                }
                let word: String = chars[start..(j + 1).min(n)].iter().collect();
                cur.push(word);
                self.pos = j + 1;
                continue;
            }
            let mut j = self.pos;
            let mut word = String::new();
            while j < n && !chars[j].is_whitespace() && chars[j] != ';' {
                word.push(chars[j]);
                j += 1;
            }
            cur.push(substitute_vars(&word, vars));
            self.pos = j;
        }
        if cur.is_empty() {
            None
        } else {
            Some(cur)
        }
    }
}

/// Tokenize the whole file at once with a fixed `vars` snapshot. Used by
/// `list()` for option values; `parse_upf_file` drives `CommandReader`
/// directly so each command sees the variables set so far.
fn read_commands(text: &str, vars: &HashMap<String, String>) -> Vec<Vec<String>> {
    let mut reader = CommandReader::new(text);
    let mut out = Vec::new();
    while let Some(words) = reader.next_command(vars) {
        out.push(words);
    }
    out
}

fn substitute_vars(word: &str, vars: &HashMap<String, String>) -> String {
    if !word.contains('$') {
        return word.to_string();
    }
    let mut out = String::new();
    let chars: Vec<char> = word.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '$' {
            let mut j = i + 1;
            let braced = j < chars.len() && chars[j] == '{';
            if braced {
                j += 1;
            }
            let start = j;
            while j < chars.len() && (chars[j].is_alphanumeric() || chars[j] == '_') {
                j += 1;
            }
            let name: String = chars[start..j].iter().collect();
            if braced && j < chars.len() && chars[j] == '}' {
                j += 1;
            }
            match vars.get(&name) {
                Some(v) if !name.is_empty() => out.push_str(v),
                _ => out.push_str(&chars[i..j].iter().collect::<String>()),
            }
            i = j;
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out
}

fn list(word: &str) -> Vec<String> {
    read_commands(word, &HashMap::new())
        .into_iter()
        .flatten()
        .collect()
}

/// `-opt value` / `-flag` parsing: options with a following non-dash word
/// take it as their value; the rest are flags. Positional words are kept.
struct Args {
    positional: Vec<String>,
    opts: HashMap<String, String>,
    flags: Vec<String>,
}

fn parse_args(words: &[String]) -> Args {
    let mut a = Args {
        positional: Vec::new(),
        opts: HashMap::new(),
        flags: Vec::new(),
    };
    let mut i = 0;
    while i < words.len() {
        let w = &words[i];
        if let Some(opt) = w.strip_prefix('-') {
            if !opt.is_empty() && !opt.chars().next().unwrap().is_ascii_digit() {
                if i + 1 < words.len() && !is_option_word(&words[i + 1]) {
                    a.opts.insert(opt.to_string(), words[i + 1].clone());
                    i += 2;
                    continue;
                }
                a.flags.push(opt.to_string());
                i += 1;
                continue;
            }
        }
        a.positional.push(w.clone());
        i += 1;
    }
    a
}

fn is_option_word(w: &str) -> bool {
    w.starts_with('-') && w.len() > 1 && !w.as_bytes()[1].is_ascii_digit()
}

// ---------------------------------------------------------------------------
// Model
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct Domain {
    name: String,
    elements: Vec<String>,
    exclude_elements: Vec<String>,
    power: Option<String>,
    ground: Option<String>,
    primary_supply_set: Option<String>,
    #[expect(dead_code, reason = "retain parsed UPF metadata for model extensions")]
    scope: String,
    #[expect(dead_code, reason = "retain parsed UPF metadata for model extensions")]
    file: String,
}

#[derive(Debug, Clone, Default)]
struct SupplySet {
    power: Option<String>,
    ground: Option<String>,
}

#[derive(Debug, Clone)]
struct Switch {
    name: String,
    #[expect(dead_code, reason = "retain parsed UPF metadata for model extensions")]
    domain: Option<String>,
    input: (String, String),
    output: (String, String),
    controls: Vec<(String, String)>,
    on_states: Vec<(String, String, String)>,
    off_states: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
struct Isolation {
    name: String,
    domain: String,
    applies_to: Option<String>,
    elements: Vec<String>,
    exclude_elements: Vec<String>,
    clamp: String,
    signal: Option<String>,
    sense: String,
    power: Option<String>,
    ground: Option<String>,
}

#[derive(Debug, Clone)]
struct Retention {
    name: String,
    domain: String,
    elements: Vec<String>,
    exclude_elements: Vec<String>,
}

#[derive(Debug, Clone)]
struct Pst {
    name: String,
    supplies: Vec<String>,
    states: Vec<(String, Vec<String>)>,
}

#[derive(Default, Debug)]
struct Model {
    design_top: Option<String>,
    scope: String,
    /// Instance path of the current design top relative to the original
    /// design top (non-empty only while a `load_upf -scope` file is parsed,
    /// IEEE 1801 §6.28).
    design_top_prefix: String,
    domains: Vec<Domain>,
    supply_sets: HashMap<String, SupplySet>,
    nets: Vec<String>,
    ports: Vec<(String, String)>,
    net_of_port: HashMap<String, String>,
    switches: Vec<Switch>,
    isolations: Vec<Isolation>,
    retentions: Vec<Retention>,
    level_shifters: Vec<(String, String)>,
    port_states: Vec<(String, Vec<(String, String)>)>,
    psts: Vec<Pst>,
    warnings: Vec<String>,
}

impl Model {
    /// Resolve a name written in a UPF command. A simple or scope-relative
    /// name is rooted in the current scope; a name with a leading `/` is
    /// design-relative, i.e. rooted in the design top instance regardless of
    /// the current scope (IEEE 1801 §5.3.3.3).
    fn scoped(&self, name: &str) -> String {
        self.scoped_in(&self.scope, name)
    }

    /// Resolve a name relative to an explicit scope instead of the current
    /// one. Used by commands whose `-domain` option places the object in the
    /// scope of that domain (IEEE 1801 §6.20/§6.21: `create_supply_net` and
    /// `create_supply_port`).
    fn scoped_in(&self, base_scope: &str, name: &str) -> String {
        if name == "." {
            return base_scope.to_string();
        }
        if let Some(rest) = name.strip_prefix('/') {
            let rest = rest.trim_start_matches('/');
            if self.design_top_prefix.is_empty() {
                return rest.to_string();
            }
            if rest.is_empty() {
                return self.design_top_prefix.clone();
            }
            return format!("{}/{}", self.design_top_prefix, rest);
        }
        if base_scope.is_empty() {
            name.to_string()
        } else {
            format!("{}/{}", base_scope, name)
        }
    }

    /// Resolve a command's optional `-domain` option into the key of an
    /// existing power domain. Reports a warning and returns `None` when the
    /// named domain does not exist.
    fn domain_scope(&mut self, domain_opt: Option<&String>) -> Option<String> {
        let opt = domain_opt?;
        let key = self.scoped(opt);
        match self.domains.iter().find(|d| d.name == key) {
            Some(dom) => Some(dom.scope.clone()),
            None => {
                self.warnings
                    .push(format!("-domain '{}' is not a previously created power domain", opt));
                None
            }
        }
    }
}

fn parse_upf_file(
    path: &str,
    model: &mut Model,
    vars: &mut HashMap<String, String>,
    depth: usize,
) -> Result<(), String> {
    if depth > 16 {
        return Err(format!("UPF: load_upf nesting too deep at '{}'", path));
    }
    let text =
        std::fs::read_to_string(path).map_err(|e| format!("UPF: cannot read '{}': {}", path, e))?;
    let dir = std::path::Path::new(path).parent().map(|p| p.to_path_buf());
    let file_label = path.to_string();
    // Tokenize one command at a time: a `set` executed by an earlier command
    // must be visible to `$var` in the commands that follow (IEEE 1801 §8.1).
    let mut reader = CommandReader::new(&text);
    while let Some(words) = reader.next_command(vars) {
        let Some(cmd) = words.first() else { continue };
        let a = parse_args(&words[1..]);
        let name = a.positional.first().cloned().unwrap_or_default();
        let lst = |k: &str| a.opts.get(k).map(|v| list(v)).unwrap_or_default();
        match cmd.as_str() {
            "set" => {
                if a.positional.len() >= 2 {
                    vars.insert(a.positional[0].clone(), a.positional[1].clone());
                }
            }
            "puts" => eprintln!("[UPF] {}", a.positional.last().cloned().unwrap_or_default()),
            "load_upf" => {
                let p = std::path::Path::new(&name);
                let full = if p.is_absolute() {
                    p.to_path_buf()
                } else {
                    dir.clone().unwrap_or_default().join(p)
                };
                let full = full.to_string_lossy().to_string();
                // `-scope <inst>`: the nested file's commands apply below that
                // instance (its own `set_design_top` names that instance's
                // module, not a new root). `-implementation`/`-version` flags
                // carry no simulation meaning.
                let saved_scope = model.scope.clone();
                let saved_top = model.design_top.clone();
                let saved_top_prefix = model.design_top_prefix.clone();
                if let Some(sc) = a.opts.get("scope") {
                    let prefix = model.design_top_prefix.clone();
                    model.scope = if sc == "." {
                        model.scope.clone()
                    } else if sc.starts_with('/') {
                        // IEEE 1801 §6.52: a leading `/` is relative to the
                        // design top instance, which for a -scope file is the
                        // scoped instance itself.
                        model.scoped_in(&prefix, sc)
                    } else {
                        model.scoped(sc)
                    };
                    model.design_top_prefix = model.scope.clone();
                }
                parse_upf_file(&full, model, vars, depth + 1)?;
                model.scope = saved_scope;
                model.design_top_prefix = saved_top_prefix;
                if saved_top.is_some() {
                    model.design_top = saved_top;
                }
            }
            "set_design_top" => {
                // Only the outermost file names the design root; a
                // `set_design_top` inside a `load_upf -scope` file names the
                // sub-instance's module and is checked, not adopted.
                if model.scope.is_empty() && model.design_top.is_none() {
                    model.design_top = Some(name.clone());
                }
            }
            "set_scope" => {
                // IEEE 1801 §6.52: "." leaves the current scope unchanged,
                // ".." moves to the parent, "/" returns to the design top,
                // and a leading "/name" is design-relative. The current
                // design top instance is `design_top_prefix` (the instance a
                // `load_upf -scope` file is rooted at), not necessarily the
                // outermost design root.
                if name == "." {
                    // unchanged
                } else if name == ".." {
                    if model.scope == model.design_top_prefix {
                        model.warnings.push(
                            "set_scope ..: already at the design top scope".to_string(),
                        );
                    } else if let Some((h, _)) = model.scope.rsplit_once('/') {
                        model.scope = h.to_string();
                    } else {
                        model.scope.clear();
                    }
                } else if name.starts_with('/') {
                    let prefix = model.design_top_prefix.clone();
                    model.scope = model.scoped_in(&prefix, &name);
                } else if !name.is_empty() {
                    model.scope = model.scoped(&name);
                }
            }
            "create_power_domain" => {
                let mut elements: Vec<String> =
                    lst("elements").iter().map(|e| model.scoped(e)).collect();
                if a.flags.iter().any(|f| f == "include_scope") {
                    elements.push(model.scope.clone());
                }
                let exclude_elements: Vec<String> = lst("exclude_elements")
                    .iter()
                    .map(|e| model.scoped(e))
                    .collect();
                // IEEE 1801 §6.11: `-supply {handle set_name}` may appear
                // multiple times; capture `primary` handle's supply set.
                let mut primary_supply_set: Option<String> = None;
                let mut i = 1;
                while i + 1 < words.len() {
                    if words[i] == "-supply" {
                        let pair = list(&words[i + 1]);
                        if pair.first().map(|s| s.as_str()) == Some("primary")
                            && let Some(ss) = pair.get(1)
                        {
                            primary_supply_set = Some(model.scoped(ss));
                        }
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                let dom_key = model.scoped(&name);
                // IEEE 1801 §6.17: -update adds elements/supplies to a domain
                // already defined in this scope; it is an error during the
                // initial creation.
                if a.flags.iter().any(|f| f == "update") {
                    if let Some(existing) = model.domains.iter_mut().find(|d| d.name == dom_key) {
                        for e in elements {
                            if !existing.elements.contains(&e) {
                                existing.elements.push(e);
                            }
                        }
                        for e in exclude_elements {
                            if !existing.exclude_elements.contains(&e) {
                                existing.exclude_elements.push(e);
                            }
                        }
                        if primary_supply_set.is_some() {
                            existing.primary_supply_set = primary_supply_set;
                        }
                    } else {
                        model.warnings.push(format!(
                            "create_power_domain -update: unknown power domain '{}'",
                            dom_key
                        ));
                    }
                    continue;
                }
                model.domains.push(Domain {
                    name: dom_key,
                    elements,
                    exclude_elements,
                    power: None,
                    ground: None,
                    primary_supply_set,
                    scope: model.scope.clone(),
                    file: file_label.clone(),
                });
            }
            "create_supply_net" => {
                // IEEE 1801 §6.20: with -domain the net is created in the
                // scope of that domain instead of the current scope.
                let domain = a.opts.get("domain").cloned();
                let n = match model.domain_scope(domain.as_ref()) {
                    Some(scope) => model.scoped_in(&scope, &name),
                    None => model.scoped(&name),
                };
                if !model.nets.contains(&n) {
                    model.nets.push(n);
                }
            }
            "create_supply_port" => {
                let dir = a
                    .opts
                    .get("direction")
                    .cloned()
                    .unwrap_or_else(|| "in".into());
                // IEEE 1801 §6.21: with -domain the port is defined at the
                // scope of that power domain instead of the current scope.
                let domain = a.opts.get("domain").cloned();
                let port = match model.domain_scope(domain.as_ref()) {
                    Some(scope) => model.scoped_in(&scope, &name),
                    None => model.scoped(&name),
                };
                model.ports.push((port, dir));
            }
            "connect_supply_net" => {
                for p in lst("ports") {
                    model
                        .net_of_port
                        .insert(model.scoped(&p), model.scoped(&name));
                }
            }
            "connect_logic_net" => {
                // IEEE 1801 §6.13: connects a logic net to logic ports. For
                // power-switch control ports this supplies the control signal
                // that an omitted `-control_port {port}` requires.
                for p in lst("ports") {
                    model
                        .net_of_port
                        .insert(model.scoped(&p), model.scoped(&name));
                }
            }
            "set_domain_supply_net" => {
                let pw = a.opts.get("primary_power_net").map(|s| model.scoped(s));
                let gd = a.opts.get("primary_ground_net").map(|s| model.scoped(s));
                let dom_key = model.scoped(&name);
                match model.domains.iter_mut().find(|d| d.name == dom_key) {
                    Some(d) => {
                        d.power = pw;
                        d.ground = gd;
                    }
                    None => model.warnings.push(format!(
                        "set_domain_supply_net: unknown power domain '{}'",
                        name
                    )),
                }
            }
            "create_supply_set" => {
                // IEEE 1801 §6.17: `create_supply_set <name> -function {power <net>} -function {ground <net>}`
                // Scan raw words because `-function` repeats.
                let ss_key = model.scoped(&name);
                let mut power = None;
                let mut ground = None;
                let mut i = 1;
                while i + 1 < words.len() {
                    if words[i] == "-function" {
                        let pair = list(&words[i + 1]);
                        if let (Some(role), Some(net)) = (pair.first(), pair.get(1)) {
                            let scoped_net = model.scoped(net);
                            if !model.nets.contains(&scoped_net) {
                                model.nets.push(scoped_net.clone());
                            }
                            match role.as_str() {
                                "power" => power = Some(scoped_net),
                                "ground" => ground = Some(scoped_net),
                                _ => {}
                            }
                        }
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                let entry = model.supply_sets.entry(ss_key).or_default();
                if let Some(p) = power {
                    entry.power = Some(p);
                }
                if let Some(g) = ground {
                    entry.ground = Some(g);
                }
            }
            "associate_supply_set" => {
                // IEEE 1801 §6.7: `associate_supply_set <supply_set> -handle <domain>.primary`
                if let Some(handle) = a.opts.get("handle")
                    && let Some((dom_name, slot)) = handle.rsplit_once('.')
                    && slot == "primary"
                {
                    let ss_key = model.scoped(&name);
                    let dom_key = model.scoped(dom_name);
                    if let Some(d) = model.domains.iter_mut().find(|d| d.name == dom_key) {
                        d.primary_supply_set = Some(ss_key);
                    }
                }
            }
            "add_power_state"
            | "set_port_attributes"
            | "set_design_attributes"
            | "upf_version"
            | "create_logic_net"
            | "create_logic_port"
            | "set_partial_on_translation"
            | "set_simstate_behavior" => {
                model
                    .warnings
                    .push(format!("'{}' parsed but not simulated", cmd));
            }
            "create_power_switch" => {
                let pair = |k: &str| -> (String, String) {
                    let l = lst(k);
                    (
                        l.first().cloned().unwrap_or_default(),
                        l.get(1).map(|s| model.scoped(s)).unwrap_or_default(),
                    )
                };
                let mut controls = Vec::new();
                let mut on_states = Vec::new();
                let mut off_states = Vec::new();
                // Repeated -control_port/-on_state/-off_state may appear:
                // parse_args keeps only the last value per key, so rescan the
                // raw words to collect every one (IEEE 1801 §6.22).
                let mut i = 0;
                while i + 1 < words.len() {
                    match words[i].as_str() {
                        "-control_port" => {
                            // IEEE 1801 §6.22: net_name is optional; when
                            // omitted the port is connected separately via
                            // connect_logic_net (resolved in generate).
                            let l = list(&words[i + 1]);
                            if let Some(p) = l.first() {
                                controls.push((
                                    p.clone(),
                                    l.get(1).map(|s| model.scoped(s)).unwrap_or_default(),
                                ));
                            }
                            i += 2;
                        }
                        "-on_state" => {
                            let l = list(&words[i + 1]);
                            on_states.push((
                                l.first().cloned().unwrap_or_default(),
                                l.get(1).cloned().unwrap_or_default(),
                                l.get(2).cloned().unwrap_or_default(),
                            ));
                            i += 2;
                        }
                        "-off_state" => {
                            let l = list(&words[i + 1]);
                            off_states.push((
                                l.first().cloned().unwrap_or_default(),
                                l.get(1).cloned().unwrap_or_default(),
                            ));
                            i += 2;
                        }
                        _ => i += 1,
                    }
                }
                model.switches.push(Switch {
                    name: model.scoped(&name),
                    domain: a.opts.get("domain").map(|d| model.scoped(d)),
                    input: pair("input_supply_port"),
                    output: pair("output_supply_port"),
                    controls,
                    on_states,
                    off_states,
                });
            }
            "set_isolation" => {
                let strat = model.scoped(&name);
                let domain = a.opts.get("domain").map(|d| model.scoped(d)).unwrap_or_default();
                let elements: Vec<String> =
                    lst("elements").iter().map(|e| model.scoped(e)).collect();
                let exclude_elements: Vec<String> = lst("exclude_elements")
                    .iter()
                    .map(|e| model.scoped(e))
                    .collect();
                if a.flags.iter().any(|f| f == "no_isolation") {
                    model
                        .warnings
                        .push(format!("set_isolation {}: -no_isolation, ignored", name));
                    continue;
                }
                let opt_signal = a.opts.get("isolation_signal").map(|v| model.scoped(v));
                let opt_power = a.opts.get("isolation_power_net").map(|v| model.scoped(v));
                let opt_ground = a.opts.get("isolation_ground_net").map(|v| model.scoped(v));
                if a.flags.iter().any(|f| f == "update") {
                    if let Some(st) = model
                        .isolations
                        .iter_mut()
                        .find(|st| st.name == strat && (domain.is_empty() || st.domain == domain))
                    {
                        if let Some(v) = a.opts.get("applies_to") {
                            st.applies_to = Some(v.clone());
                        }
                        // IEEE 1801 §6.41: -update adds to the selection.
                        for element in elements {
                            if !st.elements.contains(&element) {
                                st.elements.push(element);
                            }
                        }
                        for element in exclude_elements {
                            if !st.exclude_elements.contains(&element) {
                                st.exclude_elements.push(element);
                            }
                        }
                        if let Some(v) = a.opts.get("clamp_value") {
                            st.clamp = v.clone();
                        }
                        if let Some(v) = &opt_signal {
                            st.signal = Some(v.clone());
                        }
                        if let Some(v) = a.opts.get("isolation_sense") {
                            st.sense = v.clone();
                        }
                        if let Some(v) = &opt_power {
                            st.power = Some(v.clone());
                        }
                        if let Some(v) = &opt_ground {
                            st.ground = Some(v.clone());
                        }
                        continue;
                    }
                }
                model.isolations.push(Isolation {
                    name: strat,
                    domain,
                    applies_to: a.opts.get("applies_to").cloned(),
                    elements,
                    exclude_elements,
                    clamp: a
                        .opts
                        .get("clamp_value")
                        .cloned()
                        .unwrap_or_else(|| "0".into()),
                    signal: opt_signal,
                    sense: a
                        .opts
                        .get("isolation_sense")
                        .cloned()
                        .unwrap_or_else(|| "high".into()),
                    power: opt_power,
                    ground: opt_ground,
                });
            }
            "set_isolation_control" => {
                let strat = model.scoped(&name);
                let domain = a.opts.get("domain").map(|d| model.scoped(d)).unwrap_or_default();
                let sig = a.opts.get("isolation_signal").map(|v| model.scoped(v));
                match model
                    .isolations
                    .iter_mut()
                    .find(|s| s.name == strat && (domain.is_empty() || s.domain == domain))
                {
                    Some(s) => {
                        if let Some(sig) = sig {
                            s.signal = Some(sig);
                        }
                        if let Some(sense) = a.opts.get("isolation_sense") {
                            s.sense = sense.clone();
                        }
                    }
                    None => model.warnings.push(format!(
                        "set_isolation_control: unknown isolation strategy '{}'",
                        name
                    )),
                }
            }
            "set_retention" => {
                let mut strategy = Retention {
                    name: model.scoped(&name),
                    domain: a.opts.get("domain").map(|d| model.scoped(d)).unwrap_or_default(),
                    elements: lst("elements").iter().map(|e| model.scoped(e)).collect(),
                    exclude_elements: lst("exclude_elements").iter().map(|e| model.scoped(e)).collect(),
                };
                if a.flags.iter().any(|f| f == "update")
                    && let Some(existing) = model.retentions.iter_mut().find(|r| {
                        r.name == strategy.name
                            && (strategy.domain.is_empty() || r.domain == strategy.domain)
                    })
                {
                    existing.elements.append(&mut strategy.elements);
                    existing.exclude_elements.append(&mut strategy.exclude_elements);
                } else {
                    model.retentions.push(strategy);
                }
            }
            "set_retention_control" => {}
            "set_level_shifter" => {
                model.level_shifters.push((
                    model.scoped(&name),
                    a.opts.get("domain").map(|d| model.scoped(d)).unwrap_or_default(),
                ));
            }
            "add_port_state" => {
                let mut states = Vec::new();
                let mut i = 0;
                while i + 1 < words.len() {
                    if words[i] == "-state" {
                        let l = list(&words[i + 1]);
                        states.push((
                            l.first().cloned().unwrap_or_default(),
                            l.get(1).cloned().unwrap_or_default(),
                        ));
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                model.port_states.push((model.scoped(&name), states));
            }
            "create_pst" => {
                model.psts.push(Pst {
                    name: model.scoped(&name),
                    supplies: lst("supplies").iter().map(|s| model.scoped(s)).collect(),
                    states: Vec::new(),
                });
            }
            "add_pst_state" => {
                let pst = a.opts.get("pst").map(|p| model.scoped(p)).unwrap_or_default();
                let st = lst("state");
                match model.psts.iter_mut().find(|p| p.name == pst) {
                    Some(p) => p.states.push((name.clone(), st)),
                    None => model
                        .warnings
                        .push(format!("add_pst_state: unknown PST '{}'", pst)),
                }
            }
            other => {
                if !other.starts_with("query_") {
                    model
                        .warnings
                        .push(format!("unsupported UPF command '{}' ignored", other));
                }
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Design resolution
// ---------------------------------------------------------------------------

/// Expand a declaration's unpacked dimensions into element names:
/// `arr[0]`, `arr[1]`, or `arr[0][0]` for a 2-D array. `None` when a
/// dimension is not statically bounded (queue, associative, dynamic array)
/// or the expansion would be unreasonably large.
fn unpacked_elem_names(name: &str, dims: &[UnpackedDimension]) -> Option<Vec<String>> {
    unpacked_elem_names_with_params(name, dims, None)
}

fn unpacked_elem_names_with_params(
    name: &str,
    dims: &[UnpackedDimension],
    params: Option<&UpfParams>,
) -> Option<Vec<String>> {
    const MAX_ELEMS: usize = 4096;
    let mut names = vec![name.to_string()];
    for d in dims {
        let (lo, hi) = match d {
            UnpackedDimension::Range { left, right, .. } => {
                let l = crate::elaborate::const_eval_i64_with_params(left, params)?;
                let r = crate::elaborate::const_eval_i64_with_params(right, params)?;
                (l.min(r), l.max(r))
            }
            UnpackedDimension::Expression { expr, .. } => {
                let n = crate::elaborate::const_eval_i64_with_params(expr, params)?;
                if n <= 0 {
                    return None;
                }
                (0, n - 1)
            }
            _ => return None,
        };
        let span = hi.checked_sub(lo)?.checked_add(1)?;
        if span <= 0 || (span as usize).saturating_mul(names.len()) > MAX_ELEMS {
            return None;
        }
        let mut next = Vec::with_capacity(span as usize * names.len());
        for nm in &names {
            for i in lo..=hi {
                next.push(format!("{}[{}]", nm, i));
            }
        }
        names = next;
    }
    Some(names)
}

struct CorruptSignal {
    path: String,
    value: CorruptValue,
    indices: Vec<ArrayIndex>,
}

enum CorruptValue {
    Scalar(&'static str),
    Sequence,
    Associative,
}

#[derive(Clone)]
struct ArrayIndex {
    name: String,
    array: String,
    dimension: usize,
}

impl CorruptSignal {
    fn corruption_statement(&self, guard: Option<&str>) -> String {
        let operation = match self.value {
            CorruptValue::Scalar(value) => format!("force {} = {value}", self.path),
            // IEEE 1801 §4.4: delete the stored elements on each transition.
            // Forcing an empty value failed on selected rows and after a release.
            CorruptValue::Sequence | CorruptValue::Associative => format!("{}.delete()", self.path),
        };
        self.statement(&operation, guard)
    }

    fn isolation_statement(&self, clamp: Option<&str>) -> String {
        let operation = match (&self.value, clamp) {
            (CorruptValue::Associative, Some(_)) => format!("{}.delete()", self.path),
            (CorruptValue::Associative, None) => return String::new(),
            (_, Some(value)) => format!("force {} = {value}", self.path),
            (_, None) => format!("release {}", self.path),
        };
        self.statement(&operation, None)
    }

    fn statement(&self, operation: &str, guard: Option<&str>) -> String {
        let mut text = String::new();
        if !self.indices.is_empty() {
            text.push_str("      begin\n");
            for index in &self.indices {
                text.push_str(&format!("        longint {};\n", index.name));
            }
            for ArrayIndex { name, array, dimension } in &self.indices {
                text.push_str(&format!(
                    "        for ({name} = $low({array}, {dimension}); {name} <= $high({array}, {dimension}); {name} = {name} + 1)\n"
                ));
            }
        }
        if let Some(guard) = guard {
            text.push_str(&format!("        if ({guard})\n"));
        }
        text.push_str(&format!("        {operation};\n"));
        if !self.indices.is_empty() {
            text.push_str("      end\n");
        }
        text
    }

    /// An UPF selector can name one element of an array whose bounds are
    /// only known after elaboration. Compare the loop indices against the
    /// selector's literal indices without formatting paths in simulation.
    fn matches(&self, element: &str) -> Option<String> {
        if within_element(&self.path, element) {
            return Some("1'b1".into());
        }
        let mut path = self.path.as_str();
        let mut element = element;
        let mut checks = Vec::new();
        for index in &self.indices {
            let marker = format!("[{}]", index.name);
            let (prefix, rest) = path.split_once(&marker)?;
            if within_element(prefix, element) {
                return Some(checks.join(" && "));
            }
            let (value, tail) = element.strip_prefix(prefix)?.strip_prefix('[')?.split_once(']')?;
            let value = value.parse::<i64>().ok()?;
            checks.push(format!("({} == {})", index.name, value));
            element = tail;
            path = rest;
        }
        within_element(path, element).then(|| checks.join(" && "))
    }

    fn matches_any(&self, elements: &[String]) -> Option<String> {
        let mut checks = Vec::new();
        for check in elements.iter().filter_map(|element| self.matches(element)) {
            if check == "1'b1" {
                return Some(check);
            }
            checks.push(format!("({check})"));
        }
        (!checks.is_empty()).then(|| checks.join(" || "))
    }
}

/// IEEE 1801 §4.4: corrupt each storage element using the HDL default for
/// its type. Unpacked arrays and structs have independent element storage.
fn corrupt_decl<'a>(
    design: &Design<'a>,
    scope: TypedefScope<'a>,
    path: &str,
    dims: &'a [UnpackedDimension],
    dt: Option<&'a DataType>,
    skip: &[String],
    indices: &[ArrayIndex],
    out: &mut Vec<CorruptSignal>,
    depth: usize,
) {
    if depth > 32 || skip.iter().any(|element| within_element(path, element)) {
        return;
    }
    // IEEE 1800 §7.6/§7.8/§7.10: the default value of a dynamic array, a
    // queue or an associative array is an empty array. Only stop expanding
    // when the outermost remaining dimension is dynamic/queue/associative so
    // leading fixed dimensions (e.g. `logic [3:0] q[2][$]`, `int aa[2][int]`)
    // expand element-wise first.
    if let Some(first) = dims.first()
        && matches!(
            first,
            UnpackedDimension::Queue { .. }
                | UnpackedDimension::Unsized(..)
                | UnpackedDimension::Associative { .. }
        )
    {
        let value = if matches!(first, UnpackedDimension::Associative { .. }) {
            CorruptValue::Associative
        } else {
            CorruptValue::Sequence
        };
        if !out.iter().any(|signal| signal.path == path) {
            out.push(CorruptSignal {
                path: path.to_string(),
                value,
                indices: indices.to_vec(),
            });
        }
        return;
    }
    if !dims.is_empty() {
        let fixed_len = dims
            .iter()
            .take_while(|dim| {
                matches!(
                    dim,
                    UnpackedDimension::Range { .. } | UnpackedDimension::Expression { .. }
                )
            })
            .count();
        let (fixed_dims, rest_dims) = dims.split_at(fixed_len);
        if let Some(elements) = unpacked_elem_names(path, fixed_dims) {
            for element in elements {
                corrupt_decl(
                    design,
                    scope,
                    &element,
                    rest_dims,
                    dt,
                    skip,
                    indices,
                    out,
                    depth + 1,
                );
            }
        } else if !fixed_dims.is_empty() {
            let mut resolved_path = path.to_owned();
            let mut indices = indices.to_vec();
            for dimension in 1..=fixed_dims.len() {
                let name = format!("__upf_index_{}", indices.len());
                resolved_path.push_str(&format!("[{name}]"));
                indices.push(ArrayIndex { name, array: path.to_owned(), dimension });
            }
            corrupt_decl(
                design,
                scope,
                &resolved_path,
                rest_dims,
                dt,
                skip,
                &indices,
                out,
                depth + 1,
            );
        }
        return;
    }
    let value = match dt {
        Some(DataType::TypeReference { name, .. }) => {
            if let Some((td, declaring_scope)) = design.resolve_typedef(scope, name) {
                corrupt_decl(
                    design,
                    declaring_scope,
                    path,
                    &td.dimensions,
                    Some(&td.data_type),
                    skip,
                    indices,
                    out,
                    depth + 1,
                );
                return;
            }
            "'x"
        }
        Some(DataType::Struct(su)) => {
            if !su.packed {
                for member in &su.members {
                    for decl in &member.declarators {
                        let field = format!("{path}.{}", decl.name.name);
                        corrupt_decl(
                            design,
                            scope,
                            &field,
                            &decl.dimensions,
                            Some(&member.data_type),
                            skip,
                            indices,
                            out,
                            depth + 1,
                        );
                    }
                }
                return;
            }
            "'x"
        }
        Some(DataType::Real { .. }) => "0.0",
        Some(DataType::Simple { kind: SimpleType::String, .. }) => "\"\"",
        Some(DataType::Simple { kind: SimpleType::Event | SimpleType::Chandle, .. }) => return,
        _ => "'x",
    };
    if !out.iter().any(|signal| signal.path == path) {
        out.push(CorruptSignal {
            path: path.to_string(),
            value: CorruptValue::Scalar(value),
            indices: indices.to_vec(),
        });
    }
}

fn within_element(signal: &str, element: &str) -> bool {
    element.is_empty()
        || signal == element
        || signal.strip_prefix(element).is_some_and(|tail| tail.starts_with(['.', '[']))
}

/// Whether `child` is a strict hierarchical descendant of `parent` in the
/// slash-separated scope-relative path form used for domain elements.
fn hierarchical_descendant(child: &str, parent: &str) -> bool {
    if parent.is_empty() {
        return !child.is_empty();
    }
    child
        .strip_prefix(parent)
        .is_some_and(|tail| tail.starts_with('/'))
}

#[derive(Clone, Copy)]
enum TypedefScope<'a> {
    Module(&'a ModuleDeclaration),
    Package(&'a PackageDeclaration),
    Unit,
}

type UpfParams = crate::hasher::HashMap<String, crate::Value>;

fn signed_value(raw: i64, width: u32) -> crate::Value {
    let mut value = crate::Value::from_u64(raw as u64, width);
    value.is_signed = true;
    value
}

fn upf_parameter_value(
    data_type: &crate::ast::types::DataType,
    init: &crate::ast::expr::Expression,
    expression_scope: &UpfParams,
    declaration_scope: &UpfParams,
) -> Option<crate::Value> {
    use crate::ast::types::DataType;
    use crate::elaborate::{const_eval_i64_with_params, eval_param_init, resolve_type_width};
    let raw = const_eval_i64_with_params(init, Some(expression_scope))?;
    // §6.20.2: generate conditions see a typed parameter after assignment
    // conversion. The instance's scope still determines the declared width.
    let integral_type = matches!(
        data_type,
        DataType::IntegerAtom { .. } | DataType::IntegerVector { .. }
    ) || matches!(data_type, DataType::Implicit { dimensions, .. } if !dimensions.is_empty());
    if !integral_type {
        return Some(signed_value(raw, 64));
    }
    let width = resolve_type_width(data_type, Some(declaration_scope), None).max(1);
    Some(eval_param_init(
        data_type,
        init,
        expression_scope,
        &Default::default(),
        width,
    ))
}

struct UpfInstance<'a> {
    owner: &'a ModuleDeclaration,
    module: &'a ModuleDeclaration,
    ast: &'a crate::ast::decl::HierarchicalInstance,
    path: String,
    params: UpfParams,
}

struct Design<'a> {
    modules: HashMap<String, &'a ModuleDeclaration>,
    packages: HashMap<String, &'a PackageDeclaration>,
    unit_imports: Vec<&'a ImportDeclaration>,
    unit_typedefs: Vec<&'a TypedefDeclaration>,
}

fn module_typedef<'a>(m: &'a ModuleDeclaration, name: &str) -> Option<&'a TypedefDeclaration> {
    m.items.iter().find_map(|item| match item {
        ModuleItem::TypedefDeclaration(td) if !td.forward && td.name.name == name => {
            Some(td.as_ref())
        }
        _ => None,
    })
}

fn package_typedef<'a>(p: &'a PackageDeclaration, name: &str) -> Option<&'a TypedefDeclaration> {
    p.items.iter().find_map(|item| match item {
        PackageItem::Typedef(td) if !td.forward && td.name.name == name => Some(td.as_ref()),
        _ => None,
    })
}

impl<'a> Design<'a> {
    fn new(descriptions: &'a [Description]) -> Self {
        let mut design = Self {
            modules: HashMap::new(),
            packages: HashMap::new(),
            unit_imports: Vec::new(),
            unit_typedefs: Vec::new(),
        };
        for description in descriptions {
            match description {
                Description::Module(m) => {
                    design.modules.entry(m.name.name.clone()).or_insert(m);
                }
                Description::Package(p) => {
                    design.packages.entry(p.name.name.clone()).or_insert(p);
                }
                Description::ImportDecl(imp) => design.unit_imports.push(imp),
                Description::TypedefDecl(td) => design.unit_typedefs.push(td),
                _ => {}
            }
        }
        design
    }

    fn resolve_from_imports<'b>(
        &self,
        imports: impl Iterator<Item = &'b ImportDeclaration>,
        name: &str,
    ) -> Option<(&'a TypedefDeclaration, TypedefScope<'a>)> {
        let mut wildcard = None;
        for imp in imports {
            for item in &imp.items {
                if item.item.as_ref().is_none_or(|i| i.name == name)
                    && let Some(p) = self.packages.get(&item.package.name)
                    && let Some(td) = package_typedef(p, name)
                {
                    let resolved = (td, TypedefScope::Package(p));
                    if item.item.is_some() {
                        return Some(resolved);
                    }
                    wildcard.get_or_insert(resolved);
                }
            }
        }
        wildcard
    }

    /// §26.3: an imported type's own members and aliases use the scope that
    /// declared the type. The importing module can declare the same names.
    fn resolve_typedef(
        &self,
        scope: TypedefScope<'a>,
        name: &TypeName,
    ) -> Option<(&'a TypedefDeclaration, TypedefScope<'a>)> {
        let name_scope = match name.scopes.as_slice() {
            [] => scope,
            [part] if part.name.name == "$unit" => TypedefScope::Unit,
            [part] => {
                let p = self.packages.get(&part.name.name)?;
                return package_typedef(p, &name.name.name).map(|td| (td, TypedefScope::Package(p)));
            }
            _ => return None,
        };
        let name = &name.name.name;
        match name_scope {
            TypedefScope::Module(m) => {
                if let Some(td) = module_typedef(m, name) {
                    return Some((td, name_scope));
                }
                let imports = m.items.iter().filter_map(|it| match it {
                    ModuleItem::ImportDeclaration(imp) => Some(imp),
                    _ => None,
                });
                if let Some(td) = self.resolve_from_imports(imports, name) {
                    return Some(td);
                }
            }
            TypedefScope::Package(p) => {
                if let Some(td) = package_typedef(p, name) {
                    return Some((td, name_scope));
                }
                let imports = p.items.iter().filter_map(|it| match it {
                    PackageItem::Import(imp) => Some(imp),
                    _ => None,
                });
                return self.resolve_from_imports(imports, name);
            }
            TypedefScope::Unit => {}
        }
        if let Some(td) = self
            .unit_typedefs
            .iter()
            .copied()
            .find(|td| !td.forward && td.name.name == *name)
        {
            return Some((td, TypedefScope::Unit));
        }
        self.resolve_from_imports(self.unit_imports.iter().copied(), name)
    }
    fn scoped_items(
        items: &'a [ModuleItem],
        scope: &str,
        inherited: &UpfParams,
        module_scope: bool,
        visit: &mut impl FnMut(&'a ModuleItem, &str, &UpfParams),
    ) {
        use crate::elaborate::{const_eval_i64_with_params as fold, generate_for_next};
        let mut locals = None;
        for item in items {
            let params = locals.as_ref().unwrap_or(inherited);
            match item {
                ModuleItem::ParameterDeclaration(decl) | ModuleItem::LocalparamDeclaration(decl) => {
                    if let ParameterKind::Data { data_type, assignments } = &decl.kind {
                        let params = locals.get_or_insert_with(|| inherited.clone());
                        for assignment in assignments {
                            // §23.9, §27.4: a nested declaration shadows a
                            // parent parameter. Module defaults, on the other
                            // hand, must preserve resolved instance overrides.
                            if (!module_scope || !params.contains_key(&assignment.name.name))
                                && let Some(init) = &assignment.init
                                && let Some(value) = upf_parameter_value(data_type, init, params, params)
                            {
                                params.insert(assignment.name.name.clone(), value);
                            }
                        }
                    }
                }
                ModuleItem::GenerateRegion(region) => {
                    Self::scoped_items(&region.items, scope, params, module_scope, visit);
                }
                ModuleItem::GenerateIf(gi) => {
                    for (i, (condition, body)) in gi.branches.iter().enumerate() {
                        if let Some(condition) = condition {
                            match fold(condition, Some(params)) {
                                Some(0) => continue,
                                Some(_) => {}
                                None => break,
                            }
                        }
                        let direct = gi.branch_direct.get(i) == Some(&true);
                        let label = gi.branch_labels.get(i).and_then(Option::as_deref);
                        let name = label.unwrap_or(&gi.implicit_name);
                        let nested = if direct {
                            scope.to_owned()
                        } else {
                            Self::child_path(scope, name)
                        };
                        Self::scoped_items(body, &nested, params, false, visit);
                        break;
                    }
                }
                ModuleItem::GenerateFor(gf) => {
                    let mut iteration = params.clone();
                    let mut index = match &gf.init {
                        Some(init) => match fold(init, Some(params)) {
                            Some(index) => index,
                            None => continue,
                        },
                        None => gf.init_val,
                    };
                    let name = gf.name.as_deref().unwrap_or(&gf.implicit_name);
                    for _ in 0..10_000 {
                        iteration.insert(gf.var.clone(), signed_value(index, 32));
                        if !fold(&gf.cond, Some(&iteration)).is_some_and(|v| v != 0) {
                            break;
                        }
                        let nested = Self::child_path(scope, &format!("{name}[{index}]"));
                        Self::scoped_items(&gf.items, &nested, &iteration, false, visit);
                        index = generate_for_next(gf, index, &iteration);
                    }
                }
                ModuleItem::GenerateCase(gc) => {
                    let Some(selector) = fold(&gc.selector, Some(params)) else {
                        continue;
                    };
                    let mut chosen = None;
                    let mut fallback = None;
                    let mut unresolved = false;
                    'arms: for arm in &gc.arms {
                        if arm.values.is_empty() {
                            fallback = Some(arm);
                            continue;
                        }
                        for value in &arm.values {
                            match fold(value, Some(params)) {
                                Some(v) if v == selector => {
                                    chosen = Some(arm);
                                    break 'arms;
                                }
                                Some(_) => {}
                                None => {
                                    unresolved = true;
                                    break 'arms;
                                }
                            }
                        }
                    }
                    if !unresolved && let Some(arm) = chosen.or(fallback) {
                        let name = arm.label.as_deref().unwrap_or(&gc.implicit_name);
                        let nested = if arm.direct {
                            scope.to_owned()
                        } else {
                            Self::child_path(scope, name)
                        };
                        Self::scoped_items(&arm.items, &nested, params, false, visit);
                    }
                }
                _ => visit(item, scope, params),
            }
        }
    }

    fn module_params(
        m: &ModuleDeclaration,
        connections: &[ParamConnection],
        outer: &UpfParams,
    ) -> UpfParams {
        let mut params = UpfParams::default();
        let mut ordered = 0;
        let body = m.items.iter().filter_map(|item| {
            match item {
                ModuleItem::ParameterDeclaration(p) | ModuleItem::LocalparamDeclaration(p) => Some(p),
                _ => None,
            }
        });
        for decl in m.params.iter().chain(body) {
            if let ParameterKind::Data { data_type, assignments } = &decl.kind {
                for assignment in assignments {
                    let name = &assignment.name.name;
                    let actual = if decl.local {
                        None
                    } else {
                        let actual = connections
                            .iter()
                            .find_map(|connection| match connection {
                                ParamConnection::Named {
                                    name: key,
                                    value: Some(ParamValue::Expr(expr)),
                                } if key.name == *name => Some(expr),
                                _ => None,
                            })
                            .or_else(|| match connections.get(ordered) {
                                Some(ParamConnection::Ordered(Some(ParamValue::Expr(expr)))) => {
                                    Some(expr)
                                }
                                _ => None,
                            });
                        ordered += 1;
                        actual
                    };
                    let resolved = match actual {
                        Some(actual) => upf_parameter_value(data_type, actual, outer, &params),
                        None => assignment
                            .init
                            .as_ref()
                            .and_then(|init| upf_parameter_value(data_type, init, &params, &params)),
                    };
                    if let Some(value) = resolved {
                        params.insert(name.clone(), value);
                    }
                }
            } else if let ParameterKind::Type { assignments } = &decl.kind
                && !decl.local
            {
                ordered += assignments.len();
            }
        }
        params
    }

    fn find_instance(
        &self,
        top: &'a ModuleDeclaration,
        params: &UpfParams,
        target: &str,
    ) -> Option<UpfInstance<'a>> {
        let mut found = None;
        Self::scoped_items(&top.items, "", params, true, &mut |item, scope, params| {
            if found.is_some() {
                return;
            }
            if let ModuleItem::ModuleInstantiation(mi) = item
                && let Some(&module) = self.modules.get(&mi.module_name.name)
            {
                for instance in &mi.instances {
                    let base = Self::child_path(scope, &instance.name.name);
                    if target != base
                        && !target
                            .strip_prefix(&base)
                            .is_some_and(|suffix| suffix.starts_with(['.', '[']))
                    {
                        continue;
                    }
                    let Some(elements) =
                        unpacked_elem_names_with_params(&base, &instance.dimensions, Some(params))
                    else {
                        continue;
                    };
                    for path in elements {
                        if target == path
                            || target
                                .strip_prefix(&path)
                                .is_some_and(|suffix| suffix.starts_with('.'))
                        {
                            found = Some(UpfInstance {
                                owner: top,
                                module,
                                ast: instance,
                                path,
                                params: Self::module_params(
                                    module,
                                    mi.params.as_deref().unwrap_or_default(),
                                    params,
                                ),
                            });
                            return;
                        }
                    }
                }
            }
        });
        found
    }

    fn module_at(
        &self,
        from: &'a ModuleDeclaration,
        path: &[String],
    ) -> Option<(&'a ModuleDeclaration, UpfParams)> {
        self.module_at_with_params(
            from,
            Self::module_params(from, &[], &UpfParams::default()),
            path,
        )
    }

    fn module_at_with_params(
        &self,
        mut module: &'a ModuleDeclaration,
        mut params: UpfParams,
        path: &[String],
    ) -> Option<(&'a ModuleDeclaration, UpfParams)> {
        let mut remaining = path.join(".");
        while !remaining.is_empty() {
            let instance = self.find_instance(module, &params, &remaining)?;
            remaining = remaining[instance.path.len()..]
                .trim_start_matches('.')
                .to_string();
            module = instance.module;
            params = instance.params;
        }
        Some((module, params))
    }

    fn instance_at(
        &self,
        top: &'a ModuleDeclaration,
        path: &[String],
    ) -> Option<(UpfInstance<'a>, String, UpfParams)> {
        let mut module = top;
        let mut params = Self::module_params(top, &[], &UpfParams::default());
        let target = path.join(".");
        let mut remaining = target.as_str();
        loop {
            let instance = self.find_instance(module, &params, remaining)?;
            let consumed = instance.path.len();
            if consumed == remaining.len() {
                let owner_path = target[..target.len() - remaining.len()].trim_end_matches('.');
                return Some((instance, owner_path.to_owned(), params));
            }
            remaining = remaining.get(consumed + 1..)?;
            module = instance.module;
            params = instance.params;
        }
    }

    /// First selected instance path whose module type is `target`.
    fn find_by_type(
        &self,
        top: &'a ModuleDeclaration,
        params: &UpfParams,
        target: &str,
        depth: usize,
    ) -> Option<Vec<String>> {
        if depth > 32 {
            return None;
        }
        let mut found = None;
        Self::scoped_items(&top.items, "", params, true, &mut |item, scope, params| {
            if found.is_some() {
                return;
            }
            if let ModuleItem::ModuleInstantiation(mi) = item
                && let Some(&module) = self.modules.get(&mi.module_name.name)
            {
                let child_params =
                    Self::module_params(module, mi.params.as_deref().unwrap_or_default(), params);
                for instance in &mi.instances {
                    let base = Self::child_path(scope, &instance.name.name);
                    let Some(paths) =
                        unpacked_elem_names_with_params(&base, &instance.dimensions, Some(params))
                    else {
                        continue;
                    };
                    // All elements of the array have the same module and
                    // parameters. The first path suffices for type lookup.
                    let Some(path) = paths.first() else { continue };
                    let mut steps: Vec<String> = path.split('.').map(str::to_owned).collect();
                    if module.name.name == target {
                        found = Some(steps);
                        return;
                    }
                    if let Some(rest) = self.find_by_type(module, &child_params, target, depth + 1)
                    {
                        steps.extend(rest);
                        found = Some(steps);
                        return;
                    }
                }
            }
        });
        found
    }

    fn port_order(m: &ModuleDeclaration) -> Vec<String> {
        match &m.ports {
            PortList::Ansi(ps) => ps.iter().map(|p| p.name.name.clone()).collect(),
            PortList::NonAnsi(ids) => ids.iter().map(|i| i.name.clone()).collect(),
            PortList::Empty => Vec::new(),
        }
    }

    fn output_ports(m: &ModuleDeclaration) -> Vec<String> {
        let mut out = Vec::new();
        if let PortList::Ansi(ps) = &m.ports {
            let mut last = None;
            for p in ps {
                if p.direction.is_some() {
                    last = p.direction;
                }
                if matches!(last, Some(PortDirection::Output)) {
                    out.push(p.name.name.clone());
                }
            }
        }
        for it in &m.items {
            if let ModuleItem::PortDeclaration(pd) = it {
                if pd.direction == PortDirection::Output {
                    for d in &pd.declarators {
                        if !out.contains(&d.name.name) {
                            out.push(d.name.name.clone());
                        }
                    }
                }
            }
        }
        out
    }

    fn input_ports(m: &ModuleDeclaration) -> Vec<String> {
        Self::non_output_ports(m, false)
    }

    fn non_output_ports(m: &ModuleDeclaration, inputs_only: bool) -> Vec<String> {
        let mut out = Vec::new();
        let selected = |dir| {
            if inputs_only {
                matches!(dir, None | Some(PortDirection::Input))
            } else {
                dir != Some(PortDirection::Output)
            }
        };
        if let PortList::Ansi(ps) = &m.ports {
            let mut last = None;
            for p in ps {
                if p.direction.is_some() {
                    last = p.direction;
                }
                if selected(last) {
                    out.push(p.name.name.clone());
                }
            }
        }
        for it in &m.items {
            if let ModuleItem::PortDeclaration(pd) = it {
                if selected(Some(pd.direction)) {
                    for d in &pd.declarators {
                        out.push(d.name.name.clone());
                    }
                }
            }
        }
        out
    }

    /// The isolation force targets independent storage lanes. An unpacked
    /// port or actual may carry its shape in a declaration or a typedef.
    fn isolation_targets(
        &self,
        m: &'a ModuleDeclaration,
        name: &str,
        path: &str,
    ) -> Vec<CorruptSignal> {
        let mut shape = None;
        if let PortList::Ansi(ports) = &m.ports {
            let mut dt = None;
            for port in ports {
                if port.direction.is_some() || port.data_type.is_some() {
                    dt = port.data_type.as_ref();
                }
                if port.name.name == name {
                    shape = Some((port.dimensions.as_slice(), dt));
                    break;
                }
            }
        }
        let shape = shape.or_else(|| {
            m.items.iter().find_map(|item| {
                if let ModuleItem::NetDeclaration(d) = item {
                    let decl = d.declarators.iter().find(|decl| decl.name.name == name)?;
                    return Some((decl.dimensions.as_slice(), Some(&d.data_type)));
                }
                let (declarators, dt) = match item {
                    ModuleItem::PortDeclaration(d) => (&d.declarators, &d.data_type),
                    ModuleItem::DataDeclaration(d) => (&d.declarators, &d.data_type),
                    _ => return None,
                };
                let decl = declarators.iter().find(|decl| decl.name.name == name)?;
                Some((decl.dimensions.as_slice(), Some(dt)))
            })
        });
        let (dims, dt) = shape.unwrap_or((&[], None));
        let mut targets = Vec::new();
        corrupt_decl(self, TypedefScope::Module(m), path, dims, dt, &[], &[], &mut targets, 0);
        targets
    }

    fn generated_actual(
        &self,
        module: &'a ModuleDeclaration,
        params: &UpfParams,
        instance: &str,
        owner_path: &str,
        actual: &str,
    ) -> Vec<CorruptSignal> {
        let Some((instance_scope, _)) = instance.rsplit_once('.') else {
            return self.isolation_targets(module, actual, &Self::child_path(owner_path, actual));
        };
        let mut local = None;
        Self::scoped_items(&module.items, "", params, true, &mut |item, scope, _| {
            if scope.is_empty()
                || !(instance_scope == scope
                    || instance_scope
                        .strip_prefix(scope)
                        .is_some_and(|tail| tail.starts_with('.')))
                || local
                    .as_ref()
                    .is_some_and(|(found, _, _): &(String, _, _)| found.len() >= scope.len())
            {
                return;
            }
            let shape = match item {
                ModuleItem::NetDeclaration(decl) => decl
                    .declarators
                    .iter()
                    .find(|d| d.name.name == actual)
                    .map(|d| (d.dimensions.as_slice(), &decl.data_type)),
                ModuleItem::DataDeclaration(decl) => decl
                    .declarators
                    .iter()
                    .find(|d| d.name.name == actual)
                    .map(|d| (d.dimensions.as_slice(), &decl.data_type)),
                _ => None,
            };
            if let Some((dims, data_type)) = shape {
                local = Some((scope.to_owned(), dims, data_type));
            }
        });
        if let Some((scope, dims, data_type)) = local {
            let path = Self::child_path(&Self::child_path(owner_path, &scope), actual);
            let mut targets = Vec::new();
            corrupt_decl(
                self,
                TypedefScope::Module(module),
                &path,
                dims,
                Some(data_type),
                &[],
                &[],
                &mut targets,
                0,
            );
            targets
        } else {
            self.isolation_targets(module, actual, &Self::child_path(owner_path, actual))
        }
    }

    /// `prefix.name`, or `name` when `prefix` is empty. The glue sits in the
    /// root module, so with the root as the UPF scope (`-elements {.}`) a
    /// signal is named by itself; joining the empty prefix gave `.clk`, which
    /// the glue parse rejected (IEEE 1801 §6.11).
    fn child_path(prefix: &str, name: &str) -> String {
        if prefix.is_empty() {
            name.to_string()
        } else if name.is_empty() {
            prefix.to_string()
        } else {
            format!("{}.{}", prefix, name)
        }
    }

    /// Storage in this instance and its descendants. An input remains
    /// driven by the enclosing power domain.
    fn corruptible(
        &self,
        m: &'a ModuleDeclaration,
        params: &UpfParams,
        prefix: &str,
        skip: &[String],
        out: &mut Vec<CorruptSignal>,
        depth: usize,
    ) {
        if depth > 32 || skip.iter().any(|element| within_element(prefix, element)) {
            return;
        }
        let inputs = Self::input_ports(m);
        let push_decl = |scope: &str, name: &str, dims: &'a [UnpackedDimension], dt: Option<&'a DataType>, out: &mut Vec<CorruptSignal>| {
            if !scope.is_empty() || !inputs.iter().any(|i| i == name) {
                corrupt_decl(self, TypedefScope::Module(m), &Self::child_path(&Self::child_path(prefix, scope), name), dims, dt, skip, &[], out, 0);
            }
        };
        if let PortList::Ansi(ps) = &m.ports {
            let mut last = None;
            for p in ps {
                if p.direction.is_some() {
                    last = p.direction;
                }
                if matches!(last, Some(PortDirection::Output)) {
                    push_decl("", &p.name.name, &p.dimensions, p.data_type.as_ref(), out);
                }
            }
        }
        Self::scoped_items(&m.items, "", params, true, &mut |it, scope, params| {
            match it {
                ModuleItem::NetDeclaration(nd) => {
                    for d in &nd.declarators {
                        push_decl(scope, &d.name.name, &d.dimensions, Some(&nd.data_type), out);
                    }
                }
                ModuleItem::DataDeclaration(dd) => {
                    for d in &dd.declarators {
                        push_decl(scope, &d.name.name, &d.dimensions, Some(&dd.data_type), out);
                    }
                }
                ModuleItem::PortDeclaration(pd) if pd.direction == PortDirection::Output => {
                    for d in &pd.declarators {
                        push_decl(scope, &d.name.name, &d.dimensions, Some(&pd.data_type), out);
                    }
                }
                ModuleItem::ModuleInstantiation(mi) => {
                    if let Some(&sub) = self.modules.get(&mi.module_name.name) {
                        let sub_params = Self::module_params(sub, mi.params.as_deref().unwrap_or_default(), params);
                        for instance in &mi.instances {
                            let path = Self::child_path(scope, &instance.name.name);
                            if let Some(elements) = unpacked_elem_names_with_params(&path, &instance.dimensions, Some(params)) {
                                for name in elements {
                                    self.corruptible(sub, &sub_params, &Self::child_path(prefix, &name), skip, out, depth + 1);
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        });
    }

    /// Parent-side net connected to an instance port.
    fn port_actual(
        m: &ModuleDeclaration,
        hi: &crate::ast::decl::HierarchicalInstance,
        sub: &ModuleDeclaration,
        port: &str,
    ) -> Option<String> {
        let _ = m;
        let order = Self::port_order(sub);
        let wildcard = hi
            .connections
            .iter()
            .any(|c| matches!(c, PortConnection::Wildcard));
        for (idx, c) in hi.connections.iter().enumerate() {
            let (pname, expr) = match c {
                PortConnection::Wildcard => continue,
                PortConnection::Named {
                    name,
                    expr,
                    implicit,
                } => {
                    if name.name != port {
                        continue;
                    }
                    if *implicit {
                        return Some(port.to_string());
                    }
                    (name.name.clone(), expr.as_deref()?)
                }
                PortConnection::NamedIdent { name, actual, .. } => {
                    if name.name != port {
                        continue;
                    }
                    return Some(actual.name.clone());
                }
                PortConnection::Ordered(e) => {
                    if order.get(idx).map(|s| s.as_str()) != Some(port) {
                        continue;
                    }
                    (port.to_string(), e.as_deref()?)
                }
            };
            let _ = pname;
            if let ExprKind::Ident(h) = &expr.kind {
                if h.root.is_none() && h.path.len() == 1 && h.path[0].selects.is_empty() {
                    return Some(h.path[0].name.name.clone());
                }
            }
            return None;
        }
        if wildcard {
            return Some(port.to_string());
        }
        None
    }
}

// ---------------------------------------------------------------------------
// Generation
// ---------------------------------------------------------------------------

fn mangle(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_alphanumeric() { c } else { '_' })
        .collect()
}

fn sv_str(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

/// Translate a UPF `-on_state` boolean (`!ctrl_alu_sd`, `a && !b`) into SV,
/// mapping control port names to their hierarchical signals.
fn bool_expr(expr: &str, ctrl: &HashMap<String, String>, warnings: &mut Vec<String>) -> String {
    let mut out = String::new();
    let chars: Vec<char> = expr.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_alphanumeric() || c == '_' {
            let mut j = i;
            while j < chars.len() && (chars[j].is_alphanumeric() || chars[j] == '_') {
                j += 1;
            }
            let word: String = chars[i..j].iter().collect();
            match ctrl.get(&word) {
                Some(sig) => out.push_str(sig),
                None => {
                    if word.chars().all(|c| c.is_ascii_digit()) {
                        out.push_str(&word);
                    } else {
                        warnings.push(format!(
                            "power switch state uses unknown control port '{}'",
                            word
                        ));
                        out.push_str("1'bx");
                    }
                }
            }
            i = j;
        } else {
            out.push(c);
            i += 1;
        }
    }
    out
}

struct Glue {
    package: String,
    items: String,
    report: Vec<String>,
    isolated_ports: crate::hasher::HashSet<String>,
}

fn generate(
    model: &Model,
    design: &Design,
    top_name: &str,
    top: &ModuleDeclaration,
    top_override: Option<&str>,
) -> Result<Glue, String> {
    let mut warnings: Vec<String> = model.warnings.clone();
    // Scope instance path (segments below the top module).
    let scope_path: Vec<String> = if let Some(p) = top_override {
        let mut segs: Vec<String> = p
            .trim_start_matches('/')
            .split(['/', '.'])
            .filter(|s| !s.is_empty())
            .map(|s| s.to_string())
            .collect();
        if segs.first().map(|s| s.as_str()) == Some(top_name) {
            segs.remove(0);
        }
        segs
    } else if let Some(dt) = &model.design_top {
        if dt == top_name {
            Vec::new()
        } else {
            design.find_by_type(top, &Design::module_params(top, &[], &UpfParams::default()), dt, 0).ok_or_else(|| {
                format!(
                    "UPF: no instance of design top '{}' found below '{}'",
                    dt, top_name
                )
            })?
        }
    } else {
        Vec::new()
    };
    let (scope_mod, scope_params) = design
        .module_at(top, &scope_path)
        .ok_or_else(|| format!("UPF: scope path '{}' does not exist", scope_path.join(".")))?;
    let scope_dot = if scope_path.is_empty() {
        String::new()
    } else {
        format!("{}.", scope_path.join("."))
    };
    let hier = |rel: &str| -> String {
        // rel is scope-relative with '/' separators
        let r = rel.replace('/', ".");
        if r.is_empty() {
            scope_dot.trim_end_matches('.').to_string()
        } else {
            format!("{}{}", scope_dot, r)
        }
    };
    let slash_path = |rel: &str| -> String {
        let mut p = format!("/{}", top_name);
        for s in &scope_path {
            p.push('/');
            p.push_str(s);
        }
        if !rel.is_empty() {
            p.push('/');
            p.push_str(rel);
        }
        p
    };
    let sup = |net: &str| format!("upf__{}", mangle(net));
    // IEEE 1801 §6.22: a switch supply/control port may omit its net name.
    // The port then lives in the switch's scope and is connected separately
    // with connect_supply_net/connect_logic_net; resolve it from that map.
    let switch_port_net = |sw: &Switch, port: &str, net: &str| -> String {
        if !net.is_empty() {
            net.to_string()
        } else {
            model
                .net_of_port
                .get(&format!("{}/{}", sw.name, port))
                .cloned()
                .unwrap_or_default()
        }
    };

    let mut nets: Vec<String> = model.nets.clone();
    for (p, _) in &model.ports {
        let n = model
            .net_of_port
            .get(p)
            .cloned()
            .unwrap_or_else(|| p.clone());
        if !nets.contains(&n) {
            nets.push(n);
        }
    }
    // Switch input/output ports are supply objects too (add_port_state names
    // them), whether their net was named inline or connected later.
    for sw in &model.switches {
        for (port, net) in [(&sw.input.0, &sw.input.1), (&sw.output.0, &sw.output.1)] {
            let n = switch_port_net(sw, port, net);
            if !n.is_empty() && !nets.contains(&n) {
                nets.push(n);
            }
        }
    }

    let mut items = String::new();
    let mut report = Vec::new();
    items.push_str("  // ---- IEEE 1801 power intent (generated by xezim from UPF) ----\n");
    let switched: std::collections::HashSet<String> = model
        .switches
        .iter()
        .map(|switch| switch_port_net(switch, &switch.output.0, &switch.output.1))
        .filter(|n| !n.is_empty())
        .collect();
    for n in &nets {
        // A switch output is driven by its continuous assignment. A
        // declaration initializer would add a procedural driver (§6.5).
        let initial = if switched.contains(n) {
            ""
        } else {
            " = 1'b0"
        };
        items.push_str(&format!(
            "  logic {name}{initial};\n  real {name}_v = 0.0;\n",
            name = sup(n)
        ));
        items.push_str(&format!(
            "  always @({s}) begin\n    if ({s} === 1'b1) $display(\"[UPF] Time: %0t, Supply net '{p}' toggled to '{{FULL_ON %0.2f V}}'\", $time, {s}_v);\n    else if ({s} === 1'b0) $display(\"[UPF] Time: %0t, Supply net '{p}' toggled to '{{OFF 0 V}}'\", $time);\n    else $display(\"[UPF] Time: %0t, Supply net '{p}' toggled to '{{UNDETERMINED}}'\", $time);\n  end\n",
            s = sup(n),
            p = slash_path(n)
        ));
    }

    // Power switches.
    for sw in &model.switches {
        let in_net = switch_port_net(sw, &sw.input.0, &sw.input.1);
        let out_net = switch_port_net(sw, &sw.output.0, &sw.output.1);
        if in_net.is_empty() || out_net.is_empty() {
            warnings.push(format!(
                "power switch '{}': supply port '{}' is not connected",
                sw.name,
                if in_net.is_empty() { &sw.input.0 } else { &sw.output.0 }
            ));
            continue;
        }
        let mut ctrl: HashMap<String, String> = HashMap::new();
        let mut ctrl_refs: Vec<(String, String)> = Vec::new();
        for (port, sig) in &sw.controls {
            let resolved = switch_port_net(sw, port, sig);
            if resolved.is_empty() {
                warnings.push(format!(
                    "power switch '{}': control port '{}' is not connected",
                    sw.name, port
                ));
                ctrl.insert(port.clone(), "1'bx".to_string());
            } else {
                let h = hier(&resolved);
                ctrl.insert(port.clone(), h.clone());
                ctrl_refs.push((port.clone(), h));
            }
        }
        let mut conds: Vec<String> = Vec::new();
        for (_, in_port, b) in &sw.on_states {
            if in_port != &sw.input.0 {
                warnings.push(format!(
                    "power switch '{}': on_state uses input port '{}' (expected '{}')",
                    sw.name, in_port, sw.input.0
                ));
            }
            conds.push(format!("({})", bool_expr(b, &ctrl, &mut warnings)));
        }
        let cond = if conds.is_empty() {
            "1'b0".to_string()
        } else {
            conds.join(" || ")
        };
        // IEEE 1801 §6.22 / §4.4: when an off_state is explicitly declared it
        // shall be an error for it to evaluate True while any on_state is also
        // True, and the output is {UNDETERMINED, unspecified}. When neither an
        // on_state nor the explicit off_state holds, the control combination
        // is an anonymous error state and the output is likewise UNDETERMINED
        // (the explicit off_state no longer covers the complement of on_state).
        // Without an explicit off_state the output is OFF whenever no on_state
        // holds — the default off_state is the complement of all on_states.
        let off_conds: Vec<String> = sw
            .off_states
            .iter()
            .map(|(_, b)| format!("({})", bool_expr(b, &ctrl, &mut warnings)))
            .collect();
        let has_off = !off_conds.is_empty();
        let off = off_conds.join(" || ");
        if has_off {
            items.push_str(&format!(
                "  always @* begin\n    if (({on}) === 1'b1 && ({off}) === 1'b1) $error(\"[UPF] Time: %0t, power switch '{n}': off_state is True while an on_state is also True (IEEE 1801-2018 6.22)\", $time);\n  end\n",
                on = cond, off = off, n = sw.name
            ));
        }
        // `det` is True whenever the output supply is UNDETERMINED:
        //  - on/off conflict, or neither holds (explicit off_state case), or
        //  - an unknown control value makes the on_state condition unknown,
        //    but only while the input supply port's net state is not OFF
        //    (IEEE 1801-2018 §6.22: the contributed value is UNDETERMINED only
        //    when that input is other than OFF; an OFF input yields OFF).
        let (i, o) = (sup(&in_net), sup(&out_net));
        let on_unknown = format!("(({on}) !== 1'b1 && ({on}) !== 1'b0) && ({i}) !== 1'b0", on = cond, i = i);
        let det = if has_off {
            format!(
                "(({on}) === 1'b1 && ({off}) === 1'b1) || (({on}) === 1'b0 && ({off}) === 1'b0) || {on_unknown}",
                on = cond, off = off, on_unknown = on_unknown
            )
        } else {
            on_unknown
        };
        items.push_str(&format!(
            "  assign {o} = ({det}) ? 1'bx : (({c}) ? {i} : 1'b0);\n  always @* {o}_v = ({det}) ? 0.0 : (({c}) ? {i}_v : 0.0);\n",
            o = o, i = i, det = det, c = cond
        ));
        let st = format!("upf_swst__{}", mangle(&sw.name));
        items.push_str(&format!("  logic [1:0] {st} = 2'd3;\n"));
        for (port, h) in &ctrl_refs {
            items.push_str(&format!(
                "  always @({h}) begin\n    if (({det}) === 1'b1) begin if ({st} != 2'd2) $display(\"[UPF] Time: %0t, Power switch '{n}': control '{p}' = %b, state UNDETERMINED\", $time, {h}); {st} = 2'd2; end\n    else if (({c}) === 1'b1) begin if ({st} != 2'd1) $display(\"[UPF] Time: %0t, Power switch '{n}': control '{p}' = %b, state FULL_ON\", $time, {h}); {st} = 2'd1; end\n    else begin if ({st} != 2'd0) $display(\"[UPF] Time: %0t, Power switch '{n}': control '{p}' = %b, state OFF\", $time, {h}); {st} = 2'd0; end\n  end\n",
                h = h, det = det, c = cond, n = sw.name, p = port, st = st
            ));
        }
        report.push(format!(
            "power switch {}: {} -> {} controlled by {}",
            sw.name,
            in_net,
            out_net,
            sw.controls
                .iter()
                .map(|(p, s)| format!(
                    "{}={}",
                    p,
                    if s.is_empty() {
                        ctrl.get(p).map(String::as_str).unwrap_or("")
                    } else {
                        s
                    }
                ))
                .collect::<Vec<_>>()
                .join(",")
        ));
    }

    // Each strategy subtracts its own exclusions from its selected storage.
    // IEEE 1801 §6.49/§6.50: when -elements is omitted the strategy targets
    // the elements list that defines the referenced power domain. Any
    // explicitly named element outside the extent of that domain is excluded
    // (§6.49: only elements in the list that are part of the domain are
    // included; names outside the extent of the domain are excluded).
    let within_element_path = |child: &str, parent: &str| -> bool {
        if parent.is_empty() {
            return !child.is_empty();
        }
        child == parent
            || child
                .strip_prefix(parent)
                .is_some_and(|tail| tail.starts_with('/') || tail.starts_with('.'))
    };
    // Strict descendant (same separators as above): `child` lies below `parent`.
    let strictly_within = |child: &str, parent: &str| -> bool {
        if parent.is_empty() {
            return !child.is_empty();
        }
        child
            .strip_prefix(parent)
            .is_some_and(|tail| tail.starts_with('/') || tail.starts_with('.'))
    };
    let within_domain_extent = |d: &Domain, e: &str| -> bool {
        let inside = d.elements.iter().any(|own| within_element_path(e, own));
        let excluded = d
            .exclude_elements
            .iter()
            .any(|ex| within_element_path(e, ex));
        // IEEE 1801 §6.17: an element owned by a domain nested strictly inside
        // this one is not part of this domain's extent. A domain that merely
        // encloses this one (e.g. a root `-elements {.}` domain) does not
        // exclude our own elements.
        let nested_other = model.domains.iter().any(|other| {
            other.name != d.name
                && other.elements.iter().any(|oe| {
                    d.elements.iter().any(|own| strictly_within(oe, own))
                        && within_element_path(e, oe)
                })
        });
        inside && !excluded && !nested_other
    };
    let retention: Vec<_> = model.retentions.iter().map(|r| {
        let dom = model.domains.iter().find(|d| d.name == r.domain);
        let selected: Vec<String> = if r.elements.is_empty() {
            dom.map(|d| d.elements.clone()).unwrap_or_default()
        } else {
            r.elements
                .iter()
                .filter(|e| dom.is_some_and(|d| within_domain_extent(d, e)))
                .cloned()
                .collect()
        };
        let includes: Vec<_> = selected.iter().map(|e| hier(e)).collect();
        let excludes: Vec<_> = r.exclude_elements.iter().map(|e| hier(e)).collect();
        (&r.domain, includes, excludes)
    }).collect();

    // Isolation: resolve ports to parent nets.
    struct IsoPort {
        strategy: String,
        port_path: String,
        targets: Vec<CorruptSignal>,
        clamp: String,
        signal: String,
        active: &'static str,
    }
    let mut iso_ports: Vec<IsoPort> = Vec::new();
    let mut isolated_ports = crate::hasher::HashSet::default();
    let mut covered: Vec<String> = Vec::new();
    let mut iso_sorted: Vec<&Isolation> = model.isolations.iter().collect();
    // Element-specific strategies first: they take precedence.
    iso_sorted.sort_by_key(|s| s.elements.is_empty());
    for iso in iso_sorted {
        let Some(sig) = &iso.signal else {
            warnings.push(format!(
                "isolation strategy '{}' has no -isolation_signal; not simulated",
                iso.name
            ));
            continue;
        };
        let sig_h = hier(sig);
        let active = if iso.sense.eq_ignore_ascii_case("low") {
            "1'b0"
        } else {
            "1'b1"
        };
        let clamp = match iso.clamp.to_ascii_lowercase().as_str() {
            "0" => "'0".to_string(),
            "1" => "'1".to_string(),
            "z" => "'z".to_string(),
            other => {
                warnings.push(format!(
                    "isolation strategy '{}': clamp value '{}' not simulated",
                    iso.name, other
                ));
                continue;
            }
        };
        let Some(dom) = model.domains.iter().find(|d| d.name == iso.domain) else {
            warnings.push(format!(
                "isolation strategy '{}': unknown domain '{}'",
                iso.name, iso.domain
            ));
            continue;
        };
        let applies = iso.applies_to.as_deref().unwrap_or("outputs");
        if !matches!(applies, "inputs" | "outputs" | "both") {
            warnings.push(format!(
                "isolation strategy '{}': -applies_to {} not simulated",
                iso.name, applies
            ));
            continue;
        }
        let selected_ports = |m: &ModuleDeclaration| {
            let mut ports = Vec::new();
            if applies != "outputs" {
                ports.extend(Design::non_output_ports(m, true).into_iter().map(|p| (p, true)));
            }
            if applies != "inputs" {
                ports.extend(Design::output_ports(m).into_iter().map(|p| (p, false)));
            }
            ports
        };
        let path = |name: &str| -> Vec<String> {
            name.split('/').filter(|s| !s.is_empty()).map(str::to_owned).collect()
        };
        let mut targets = Vec::new();
        let elements = if iso.elements.is_empty() { &dom.elements } else { &iso.elements };
        for element in elements {
            if let Some((m, _)) = design.module_at_with_params(scope_mod, scope_params.clone(), &path(element)) {
                targets.extend(selected_ports(m).into_iter().map(|(port, input)| (element.clone(), port, input)));
            } else if !iso.elements.is_empty() {
                let (instance, port) = element.rsplit_once('/').unwrap_or(("", element));
                if let Some((m, _)) = design.module_at_with_params(scope_mod, scope_params.clone(), &path(instance))
                    && let Some((_, input)) = selected_ports(m).into_iter().find(|(name, _)| name == port)
                {
                    targets.push((instance.to_owned(), port.to_owned(), input));
                }
            }
        }
        // IEEE 1801 §6.41/§6.45: -exclude_elements removes the listed
        // instances (all of their ports) or individual ports from the
        // strategy. An excluded item is skipped before `covered` records it
        // so another applicable strategy may still select it.
        targets.retain(|(inst_rel, port, _)| {
            let key = if inst_rel.is_empty() {
                port.clone()
            } else {
                format!("{}/{}", inst_rel, port)
            };
            !iso.exclude_elements.iter().any(|ex| {
                let ex = ex.trim_matches('/');
                key == ex
                    || key
                        .strip_prefix(ex)
                        .is_some_and(|tail| tail.starts_with('/'))
            })
        });
        for (inst_rel, port, input) in targets {
            let key = if inst_rel.is_empty() {
                port.clone()
            } else {
                format!("{}/{}", inst_rel, port)
            };
            if covered.contains(&key) {
                continue;
            }
            // Resolve from `top` so `-elements {.}` (empty `inst_rel`) under
            // a non-root scope (`/tb/dut`) isolates `dut`'s output ports on its
            // parent `tb`'s nets (IEEE 1801 §6.41, core#328).
            let mut full_segs: Vec<String> = scope_path.clone();
            full_segs.extend(
                inst_rel
                    .split('/')
                    .filter(|s| !s.is_empty())
                    .map(String::from),
            );
            // Resolve in one shot: the leaf instance may sit inside a generate
            // scope or be an instance-array element, in which case a step-wise
            // `module_at` on the parent path fails (the parent ends in a scope).
            let Some((instance, owner_path, owner_params)) = design.instance_at(top, &full_segs) else {
                continue;
            };
            let (parent_mod, sub_mod, hi) = (instance.owner, instance.module, instance.ast);
            let formal = Design::child_path(&full_segs.join("."), &port);
            let targets = if input {
                design.isolation_targets(sub_mod, &port, &formal)
            } else {
                let Some(actual) = Design::port_actual(parent_mod, hi, sub_mod, &port) else {
                    warnings.push(format!("isolation strategy '{}': port '{}' actual is not a plain net; not simulated", iso.name, key));
                    continue;
                };
                if !hi.dimensions.is_empty() {
                    warnings.push(format!("isolation strategy '{}': output '{}' needs instance-array port lane mapping", iso.name, key));
                    continue;
                }
                design.generated_actual(parent_mod, &owner_params, &instance.path, &owner_path, &actual)
            };
            if targets.is_empty() {
                warnings.push(format!("isolation strategy '{}': port '{}' has no supported storage to clamp", iso.name, key));
                continue;
            }
            isolated_ports.insert(formal);
            covered.push(key.clone());
            iso_ports.push(IsoPort {
                strategy: iso.name.clone(),
                port_path: slash_path(&key),
                targets,
                clamp: clamp.clone(),
                signal: sig_h.clone(),
                active,
            });
        }
        report.push(format!(
            "isolation {} on {}: clamp {} control {} sense {}",
            iso.name, iso.domain, iso.clamp, sig, iso.sense
        ));
    }
    // One process per control signal.
    let mut by_signal: Vec<(String, &'static str, Vec<&IsoPort>)> = Vec::new();
    for p in &iso_ports {
        match by_signal
            .iter_mut()
            .find(|(s, a, _)| *s == p.signal && *a == p.active)
        {
            Some((_, _, v)) => v.push(p),
            None => by_signal.push((p.signal.clone(), p.active, vec![p])),
        }
    }
    for (sig, active, ports) in &by_signal {
        // Build the clamp/corrupt/release body once and use it in both the
        // initial block and the always block. Two IEEE 1801 rules:
        //  - `always @(sig)` does not fire for a variable's time-0 initializer,
        //    so a signal already active at time 0 must be handled by `initial`.
        //  - §9.8: an unknown isolation_signal produces the corrupted value
        //    (x), not the driver value. Only a known inactive level releases.
        let inactive = if *active == "1'b1" { "1'b0" } else { "1'b1" };
        let mut body = format!("    if ({sig} === {active}) begin\n");
        for p in ports {
            for target in &p.targets {
                body.push_str(&target.isolation_statement(Some(&p.clamp)));
            }
            body.push_str(&format!(
                "      $display(\"[UPF] Time: %0t, Isolation enabled (strategy {}) on port '{}', clamp {}\", $time);\n",
                p.strategy, p.port_path, p.clamp.trim_start_matches('\'')
            ));
        }
        body.push_str(&format!("    end else if ({sig} === {inactive}) begin\n"));
        for p in ports {
            for target in &p.targets {
                body.push_str(&target.isolation_statement(None));
            }
            body.push_str(&format!(
                "      $display(\"[UPF] Time: %0t, Isolation disabled (strategy {}) on port '{}'\", $time);\n",
                p.strategy, p.port_path
            ));
        }
        // x/z control: corrupt the isolated net to x (IEEE 1801 §9.8).
        body.push_str("    end else begin\n");
        for p in ports {
            for target in &p.targets {
                body.push_str(&target.isolation_statement(Some("'x")));
            }
        }
        body.push_str("    end\n");
        items.push_str(&format!("  initial begin\n{body}  end\n"));
        items.push_str(&format!("  always @({sig}) begin\n{body}  end\n"));
    }

    // Power domains: state, corruption, messages.
    for dom in &model.domains {
        let ss = dom.primary_supply_set.as_deref().and_then(|k| {
            model
                .supply_sets
                .get(k)
                .or_else(|| k.rsplit_once('/').and_then(|(_, b)| model.supply_sets.get(b)))
        });
        let dom_pw = dom.power.as_ref().or_else(|| ss.and_then(|s| s.power.as_ref()));
        let dom_gd = dom.ground.as_ref().or_else(|| ss.and_then(|s| s.ground.as_ref()));
        let (Some(pw), Some(gd)) = (dom_pw, dom_gd) else {
            report.push(format!(
                "power domain {}: no primary supplies (always on)",
                dom.name
            ));
            continue;
        };
        let pd = format!("upf_pd__{}", mangle(&dom.name));
        items.push_str(&format!(
            "  wire {pd} = {} & {};\n  bit {pd}__startup_done = 0;\n",
            sup(pw),
            sup(gd)
        ));
        let mut domain_exclusions: Vec<_> =
            dom.exclude_elements.iter().map(|e| hier(e)).collect();
        // IEEE 1801 §6.17: an instance already in another power domain is not
        // part of this domain's extent, even when it is a descendant of one
        // of this domain's elements. A child domain's storage must not be
        // corrupted (or released) by the parent domain.
        for other in &model.domains {
            if other.name == dom.name {
                continue;
            }
            for oe in &other.elements {
                if dom
                    .elements
                    .iter()
                    .any(|own| hierarchical_descendant(oe, own))
                {
                    let h = hier(oe);
                    if !domain_exclusions.contains(&h) {
                        domain_exclusions.push(h);
                    }
                }
            }
        }
        let mut targets = Vec::new();
        let mut ret_targets = Vec::new();
        for e in &dom.elements {
            let segs: Vec<String> = e
                .split('/')
                .filter(|s| !s.is_empty())
                .map(String::from)
                .collect();
            // `-elements {.}`: the scope instance itself.
            match design.module_at_with_params(scope_mod, scope_params.clone(), &segs) {
                Some((m, params)) => {
                    let prefix = hier(e);
                    design.corruptible(m, &params, &prefix, &domain_exclusions, &mut targets, 0);
                }
                None => warnings.push(format!(
                    "power domain '{}': element '{}' not found",
                    dom.name, e
                )),
            }
        }
        // §6.49: freeze storage retained by this domain and corrupt
        // only storage outside the union of the retention strategies.
        targets.retain(|signal| {
            if !signal.indices.is_empty() {
                return true;
            }
            let mut kept = false;
            let mut owned = false;
            for (domain, includes, excludes) in &retention {
                if includes.iter().any(|e| within_element(&signal.path, e))
                    && !excludes.iter().any(|e| within_element(&signal.path, e))
                {
                    kept = true;
                    owned |= *domain == &dom.name;
                }
            }
            // Skip delete() to retain a collection. Applying `force a = a`
            // to a collection can discard its elements.
            if owned && matches!(signal.value, CorruptValue::Scalar(_)) {
                ret_targets.push(signal.path.clone());
            }
            !kept
        });
        let iso_checks: Vec<String> = iso_ports
            .iter()
            .filter(|p| model.isolations.iter().any(|s| s.name == p.strategy && s.domain == dom.name))
            .map(|p| (p.signal.clone(), p.active, p.strategy.clone()))
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .map(|(sig, active, strat)| format!(
                "      if ({sig} !== {active}) $display(\"[UPF] Warning: Time: %0t, Isolation control '{sig}' (%b) is not enabled when power domain '{d}' is switched OFF (strategy {strat})\", $time, {sig});\n",
                sig = sig, active = active, d = dom.name, strat = strat
            ))
            .collect();
        let mut forces = String::new();
        let mut holds = String::new();
        let mut releases = String::new();
        for target in &targets {
            if target.indices.is_empty() {
                forces.push_str(&target.corruption_statement(None));
                if matches!(target.value, CorruptValue::Scalar(_)) {
                    releases.push_str(&format!("      release {};\n", target.path));
                }
                continue;
            }
            let excluded = target.matches_any(&domain_exclusions).unwrap_or("1'b0".into());
            let mut retained = vec!["1'b0".to_owned()];
            let mut owned = vec!["1'b0".to_owned()];
            for (domain, includes, excludes) in &retention {
                if let Some(include) = target.matches_any(includes) {
                    let exclude = target.matches_any(excludes).unwrap_or("1'b0".into());
                    let selected = format!("(({include}) && !({exclude}))");
                    if *domain == &dom.name {
                        owned.push(selected.clone());
                    }
                    retained.push(selected);
                }
            }
            let retained = retained.join(" || ");
            let owned = owned.join(" || ");
            let corrupt = format!("!({excluded}) && !({retained})");
            forces.push_str(&target.corruption_statement(Some(&corrupt)));
            if !matches!(target.value, CorruptValue::Scalar(_)) {
                continue;
            }
            let unfreeze = format!("!({excluded}) && (!({retained}) || ({owned}))");
            let release = format!("release {}", target.path);
            releases.push_str(&target.statement(&release, Some(&unfreeze)));
            if owned != "1'b0" {
                let hold = format!("force {} = {}", target.path, target.path);
                let freeze = format!("!({excluded}) && ({owned})");
                holds.push_str(&target.statement(&hold, Some(&freeze)));
            }
        }
        for r in &ret_targets {
            holds.push_str(&format!("        force {r} = {r};\n"));
            releases.push_str(&format!("      release {r};\n"));
        }
        // Wait for active-region supply calls before corrupting a domain
        // that may already power up in the first simulation slot.
        items.push_str(&format!(
            "  always @({pd}) begin\n    if ({pd} === 1'b1) begin\n{rel}      $display(\"[UPF] Time: %0t, Power domain '{d}' is powered up\", $time);\n    end else if ({pd}__startup_done) begin\n      if ($time != 0) begin\n{iso}{hold}      end\n{frc}      if ($time != 0) $display(\"[UPF] Time: %0t, Power domain '{d}' is powered down\", $time);\n    end\n  end\n  initial begin\n    #0;\n    {pd}__startup_done = 1;\n    if ({pd} !== 1'b1) begin\n{frc}    end\n  end\n",
            pd = pd, d = dom.name, rel = releases, frc = forces, iso = iso_checks.concat(), hold = holds
        ));
        report.push(format!(
            "power domain {}: elements [{}], power {}, ground {}, {} corruptible signals{}",
            dom.name,
            dom.elements.join(", "),
            pw,
            gd,
            targets.len(),
            if ret_targets.is_empty() {
                String::new()
            } else {
                format!(", retention exempt: {}", ret_targets.join(","))
            }
        ));
    }
    for (n, d) in &model.level_shifters {
        report.push(format!("level shifter {} on {}: transparent", n, d));
    }
    for p in &model.psts {
        report.push(format!(
            "PST {} over [{}]: {}",
            p.name,
            p.supplies.join(", "),
            p.states
                .iter()
                .map(|(n, s)| format!("{}={{{}}}", n, s.join(" ")))
                .collect::<Vec<_>>()
                .join(" ")
        ));
    }
    for w in &warnings {
        report.push(format!("warning: {}", w));
    }

    // A supply port connected to a net names the same supply state.
    let mut supply_paths: Vec<(&str, &str)> = nets
        .iter()
        .map(|net| (net.as_str(), net.as_str()))
        .collect();
    for (port, _) in &model.ports {
        if let Some(net) = model.net_of_port.get(port)
            && !nets.contains(port)
            && !supply_paths.iter().any(|(name, _)| *name == port)
        {
            supply_paths.push((port, net));
        }
    }
    let known_supplies = if supply_paths.is_empty() {
        "none".to_string()
    } else {
        supply_paths.iter().map(|(name, _)| *name).collect::<Vec<_>>().join(", ")
    };
    let mut pkg = String::new();
    pkg.push_str("package UPF;\n");
    pkg.push_str(
        "  function automatic int upf_apply(string fn_name, string path, bit on, real v);\n    case (path)\n",
    );
    for &(path, net) in &supply_paths {
        let s = sup(net);
        pkg.push_str(&format!(
            "      \"{}\", \"{}\", \"{}\": begin\n        {t}.{s}_v = on ? v : 0.0;\n        {t}.{s} = on ? 1'b1 : 1'b0;\n      end\n",
            sv_str(&slash_path(path)),
            sv_str(&slash_path(path).trim_start_matches('/').replace('/', ".")),
            sv_str(path),
            t = top_name,
            s = s
        ));
    }
    pkg.push_str(&format!(
        "      default: begin $error(\"[UPF] %s: unknown supply '%s' (known supplies: {})\", fn_name, path); return 0; end\n    endcase\n    return 1;\n  endfunction\n",
        sv_str(&known_supplies)
    ));
    pkg.push_str("  function automatic int supply_on(string path, real value = 1.0);\n    if (!upf_apply(\"supply_on\", path, 1'b1, value)) return 0;\n    $display(\"[UPF] Time: %0t, Supply ON applied on '%s', Voltage = %0f\", $time, path, value);\n    return 1;\n  endfunction\n");
    pkg.push_str("  function automatic int supply_partial_on(string path, real value = 1.0);\n    if (!upf_apply(\"supply_partial_on\", path, 1'b1, value)) return 0;\n    $display(\"[UPF] Time: %0t, Supply PARTIAL_ON applied on '%s', Voltage = %0f\", $time, path, value);\n    return 1;\n  endfunction\n");
    pkg.push_str("  function automatic int supply_off(string path);\n    if (!upf_apply(\"supply_off\", path, 1'b0, 0.0)) return 0;\n    $display(\"[UPF] Time: %0t, Supply OFF applied on '%s'\", $time, path);\n    return 1;\n  endfunction\n");
    pkg.push_str("  function automatic int get_supply_on_state(string path);\n    case (path)\n");
    for &(path, net) in &supply_paths {
        pkg.push_str(&format!(
            "      \"{}\", \"{}\", \"{}\": return ({t}.{s} === 1'b1) ? 1 : 0;\n",
            sv_str(&slash_path(path)),
            sv_str(&slash_path(path).trim_start_matches('/').replace('/', ".")),
            sv_str(path),
            t = top_name,
            s = sup(net)
        ));
    }
    pkg.push_str("      default: return 0;\n    endcase\n  endfunction\n");
    pkg.push_str("  function automatic real get_supply_voltage(string path);\n    case (path)\n");
    for &(path, net) in &supply_paths {
        pkg.push_str(&format!(
            "      \"{}\", \"{}\", \"{}\": return {t}.{s}_v;\n",
            sv_str(&slash_path(path)),
            sv_str(&slash_path(path).trim_start_matches('/').replace('/', ".")),
            sv_str(path),
            t = top_name,
            s = sup(net)
        ));
    }
    pkg.push_str("      default: return 0.0;\n    endcase\n  endfunction\n");
    pkg.push_str("endpackage\n");

    report.insert(
        0,
        format!(
            "scope /{}{} ({}), {} supply nets: {}",
            top_name,
            scope_path
                .iter()
                .map(|s| format!("/{}", s))
                .collect::<String>(),
            scope_mod.name.name,
            nets.len(),
            nets.join(", ")
        ),
    );
    Ok(Glue {
        package: pkg,
        items,
        report,
        isolated_ports,
    })
}

/// Read the configured UPF files, generate the glue and splice it into the
/// parsed design: the `UPF` package is prepended, the glue processes are
/// appended to the top module. No-op when no `--upf` was given.
pub fn inject(
    descriptions: &mut Vec<Description>,
    top_module_name: Option<&str>,
) -> Result<(), String> {
    inject_with_isolation(descriptions, top_module_name).map(|_| ())
}

pub(crate) fn inject_with_isolation(
    descriptions: &mut Vec<Description>,
    top_module_name: Option<&str>,
) -> Result<crate::hasher::HashSet<String>, String> {
    let (files, top_override) = {
        let g = CONFIG.lock().unwrap();
        match g.as_ref() {
            Some(c) if !c.files.is_empty() => (c.files.clone(), c.top.clone()),
            _ => return Ok(crate::hasher::HashSet::default()),
        }
    };
    let top_name = top_module_name.ok_or("UPF: --upf requires the top module (-s <top>)")?;
    let mut model = Model::default();
    let mut vars = HashMap::new();
    for f in &files {
        parse_upf_file(f, &mut model, &mut vars, 0)?;
    }
    let design = Design::new(descriptions);
    let top = *design
        .modules
        .get(top_name)
        .ok_or_else(|| format!("UPF: top module '{}' not found", top_name))?;
    let glue = generate(&model, &design, top_name, top, top_override.as_deref())?;
    if std::env::var_os("XEZIM_UPF_DUMP").is_some() {
        eprintln!(
            "{}\nmodule __upf_glue;\n{}endmodule\n",
            glue.package, glue.items
        );
    }
    let text = format!(
        "{}\nmodule __upf_glue;\n{}endmodule\n",
        glue.package, glue.items
    );
    let parsed = crate::sv_parser::parse(&text);
    if !parsed.errors.is_empty() {
        let e = &parsed.errors[0];
        return Err(format!(
            "UPF: generated glue failed to parse: {} (set XEZIM_UPF_DUMP=1 to see it)",
            e.message
        ));
    }
    let mut pkg = None;
    let mut glue_items = Vec::new();
    for d in parsed.source.descriptions {
        match d {
            Description::Package(p) => pkg = Some(p),
            Description::Module(m) if m.name.name == "__upf_glue" => glue_items = m.items,
            _ => {}
        }
    }
    let Some(pkg) = pkg else {
        return Err("UPF: glue package missing".into());
    };
    // Replace any user-provided UPF package (the standard's is a stub).
    descriptions.retain(|d| !matches!(d, Description::Package(p) if p.name.name == "UPF"));
    descriptions.insert(0, Description::Package(pkg));
    let top = descriptions
        .iter_mut()
        .find_map(|d| match d {
            Description::Module(m) if m.name.name == top_name => Some(m),
            _ => None,
        })
        .ok_or_else(|| format!("UPF: top module '{}' not found", top_name))?;
    top.items.extend(glue_items);
    eprintln!("[UPF] loaded {} file(s): {}", files.len(), files.join(", "));
    for line in &glue.report {
        eprintln!("[UPF] {}", line);
    }
    Ok(glue.isolated_ports)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Glue for `design` (top `top`) under the UPF text `upf`, with the
    /// scope override `top_override` (`--upf-top`).
    fn glue_for(design_src: &str, top: &str, upf: &str, top_override: Option<&str>) -> Glue {
        let parsed = crate::sv_parser::parse(design_src);
        assert!(parsed.errors.is_empty(), "design failed to parse");
        let design = Design::new(&parsed.source.descriptions);
        // A file per call: the tests run in parallel and may share a top.
        static SEQ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "xezim_core_upf_{}_{}_{}.upf",
            std::process::id(),
            top,
            seq
        ));
        std::fs::write(&path, upf).unwrap();
        let mut model = Model::default();
        parse_upf_file(path.to_str().unwrap(), &mut model, &mut HashMap::new(), 0).unwrap();
        std::fs::remove_file(&path).ok();
        let top_m = *design.modules.get(top).unwrap();
        generate(&model, &design, top, top_m, top_override).unwrap()
    }

    const DESIGN: &str = "
module blk(input logic clk, input logic [3:0] d, output logic [3:0] q);
  always @(posedge clk) q <= d;
endmodule
module top;
  logic clk = 0; logic [3:0] d = 4'h5; logic [3:0] q;
  blk u_b(.clk(clk), .d(d), .q(q));
endmodule
";

    const ROOT_UPF: &str = "
set_design_top top
create_power_domain PD_TOP -elements {.}
create_supply_net VDD -domain PD_TOP
create_supply_net VSS -domain PD_TOP
set_domain_supply_net PD_TOP -primary_power_net VDD -primary_ground_net VSS
";

    /// IEEE 1801 §8.1: UPF commands take effect immediately when executed by
    /// a Tcl interpreter, so a `set` must be visible to `$var` in the commands
    /// that follow in the same file. Regression: the whole file used to be
    /// tokenized before any command ran, leaving `$var` literal.
    #[test]
    fn set_expands_variable_for_later_commands_in_same_file() {
        let upf = "
set_design_top top
set PWR VDD
set GND VSS
create_power_domain PD_TOP -elements {.}
create_supply_net $PWR -domain PD_TOP
create_supply_net $GND -domain PD_TOP
set_domain_supply_net PD_TOP -primary_power_net $PWR -primary_ground_net $GND
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.package.contains("\"/top/VDD\""),
            "$PWR must expand to VDD in the generated supply package:\n{}",
            glue.package
        );
        assert!(
            !glue.package.contains("$PWR"),
            "literal $PWR must not leak into the generated package:\n{}",
            glue.package
        );
    }

    /// IEEE 1801 §6.22: multiple -control_port options declare multiple
    /// control ports, and an -on_state Boolean may reference any of them.
    /// Regression: only the last -control_port survived option parsing, so
    /// the first on_state's control became 1'bx and the switch never turned on.
    #[test]
    fn all_power_switch_control_ports_are_collected() {
        let upf = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_supply_net VDD_SW
create_power_switch SW1 -input_supply_port {vin VDD} -output_supply_port {vout VDD_SW} -control_port {a clk} -control_port {b d} -on_state {s1 vin {a}} -on_state {s2 vin {b}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            !glue
                .report
                .iter()
                .any(|r| r.contains("unknown control port")),
            "both controls should resolve; report:\n{:#?}",
            glue.report
        );
        assert!(
            glue.items.contains("((clk) || (d))"),
            "on_state condition must OR both controls (clk, d), not 1'bx:\n{}",
            glue.items
        );
        let sw_report = glue
            .report
            .iter()
            .find(|r| r.starts_with("power switch SW1:"))
            .expect("power switch report");
        assert!(
            sw_report.contains("a=clk,b=d"),
            "report must list both control ports: {sw_report}"
        );
    }

    /// IEEE 1801 §6.22 (Example 1): a switch port may omit its net name; the
    /// port is then connected with connect_supply_net/connect_logic_net.
    #[test]
    fn power_switch_ports_without_inline_nets_use_connections() {
        let upf = "
upf_version 2.1
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_supply_net VDD_SW
create_power_switch SW1 -input_supply_port {vin} -output_supply_port {vout} -control_port {ss_ctrl} -on_state {on vin {ss_ctrl}}
connect_supply_net VDD -ports {SW1/vin}
connect_supply_net VDD_SW -ports {SW1/vout}
connect_logic_net clk -ports {SW1/ss_ctrl}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.items.contains("assign upf__VDD_SW = ")
                && glue.items.contains("((clk)) ? upf__VDD : 1'b0"),
            "switch must drive VDD_SW from VDD under clk:\n{}",
            glue.items
        );
        assert!(
            !glue.items.contains("logic upf__VDD_SW = 1'b0;"),
            "switch-driven net must not get an initializer:\n{}",
            glue.items
        );
        assert!(
            !glue.report.iter().any(|r| r.contains("is not connected")),
            "all switch ports are connected: {:#?}",
            glue.report
        );
        let sw_report = glue
            .report
            .iter()
            .find(|r| r.starts_with("power switch SW1:"))
            .expect("power switch report");
        assert!(
            sw_report.contains("VDD -> VDD_SW") && sw_report.contains("ss_ctrl=clk"),
            "{sw_report}"
        );
    }

    /// IEEE 1801 §6.11: `-elements {.}` names the scope instance. When the
    /// scope is the root module the glue sits in that module, so its signals
    /// are plain names and a child's are `u_b.q`; the empty scope prefix used
    /// to give `.clk`, which the glue parse rejected.
    #[test]
    fn root_scope_elements_dot_names_the_root_signals() {
        let glue = glue_for(DESIGN, "top", ROOT_UPF, None);
        for want in [
            "force clk = 'x;",
            "force d = 'x;",
            "force q = 'x;",
            "force u_b.q = 'x;",
            "release u_b.q;",
        ] {
            assert!(
                glue.items.contains(want),
                "missing `{want}`:\n{}",
                glue.items
            );
        }
        assert!(
            !glue.items.contains(" ."),
            "a path starts with '.':\n{}",
            glue.items
        );
        let text = format!(
            "{}\nmodule __upf_glue;\n{}endmodule\n",
            glue.package, glue.items
        );
        assert!(
            crate::sv_parser::parse(&text).errors.is_empty(),
            "glue does not parse:\n{text}"
        );
    }

    /// The root module given as the scope explicitly (`--upf-top /top`).
    #[test]
    fn root_scope_from_upf_top_override() {
        let glue = glue_for(DESIGN, "top", ROOT_UPF, Some("/top"));
        assert!(glue.items.contains("force u_b.q = 'x;"), "{}", glue.items);
        assert!(
            !glue.items.contains(" ."),
            "a path starts with '.':\n{}",
            glue.items
        );
    }

    /// Guard: a scope below the root keeps its instance prefix.
    #[test]
    fn instance_scope_elements_keep_the_prefix() {
        let design = "
module blk(input logic clk, output logic [3:0] q);
  always @(posedge clk) q <= 4'h5;
endmodule
module mid(input logic clk);
  logic [3:0] q;
  blk u_b(.clk(clk), .q(q));
endmodule
module top;
  logic clk = 0;
  mid u_m(.clk(clk));
endmodule
";
        let upf = "
set_design_top mid
create_power_domain PD -elements {.}
create_supply_net VDD -domain PD
create_supply_net VSS -domain PD
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
";
        let glue = glue_for(design, "top", upf, None);
        assert!(glue.items.contains("force u_m.q = 'x;"), "{}", glue.items);
        assert!(
            glue.items.contains("force u_m.u_b.q = 'x;"),
            "{}",
            glue.items
        );
    }

    /// IEEE 1801 §4.4 / §9.5.3: storage inside an instance array must be
    /// corrupted when its domain powers down, just like scalar instances.
    #[test]
    fn instance_array_storage_is_corrupted() {
        let design = "
module leaf;
  logic q;
endmodule
module dut;
  leaf arr [0:1] ();
endmodule
module top;
  dut u_dut();
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {u_dut}
create_supply_net VDD -domain PD
create_supply_net VSS -domain PD
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
";
        let glue = glue_for(design, "top", upf, None);
        assert!(glue.items.contains("force u_dut.arr[0].q = 'x;"), "{}", glue.items);
        assert!(glue.items.contains("force u_dut.arr[1].q = 'x;"), "{}", glue.items);
    }

    /// IEEE 1801 §4.4 / §9.5.3: generate-for and generate-if scopes are
    /// elaborated when the design is simulated; UPF corruption must reach
    /// their instances too.
    #[test]
    fn generate_scope_storage_is_corrupted() {
        let design = "
module leaf;
  logic q;
endmodule
module dut;
  genvar i;
  generate
    for (i = 0; i < 2; i = i + 1) begin : g
      leaf u ();
    end
    if (1) begin : gg
      leaf v ();
    end
  endgenerate
endmodule
module top;
  dut u_dut();
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {u_dut}
create_supply_net VDD -domain PD
create_supply_net VSS -domain PD
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
";
        let glue = glue_for(design, "top", upf, None);
        assert!(glue.items.contains("force u_dut.g[0].u.q = 'x;"), "{}", glue.items);
        assert!(glue.items.contains("force u_dut.g[1].u.q = 'x;"), "{}", glue.items);
        assert!(glue.items.contains("force u_dut.gg.v.q = 'x;"), "{}", glue.items);
    }

    #[test]
    fn parameter_overrides_and_outer_genvars_select_corruption_targets() {
        let design = "
module leaf;
  logic q;
endmodule
module dut #(parameter int N = 1);
  for (genvar i = 0; i < N; ++i) begin : bank
    logic state;
    if (i == N - 1) begin : chosen
      leaf arr [0:i] ();
    end else begin : other
      leaf u ();
    end
  end
endmodule
module top;
  dut #(.N(2)) u_dut();
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {u_dut}
create_supply_net VDD -domain PD
create_supply_net VSS -domain PD
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
";
        let glue = glue_for(design, "top", upf, None);
        for target in [
            "bank[0].state",
            "bank[1].state",
            "bank[0].other.u.q",
            "bank[1].chosen.arr[0].q",
            "bank[1].chosen.arr[1].q",
        ] {
            assert!(
                glue.items.contains(&format!("force u_dut.{target} = 'x;")),
                "{}",
                glue.items
            );
        }
        assert!(
            !glue.items.contains("u_dut.bank[0].chosen"),
            "{}",
            glue.items
        );
    }

    #[test]
    fn generated_output_isolation_uses_the_actuals_lexical_scope() {
        let design = "
module leaf(output logic q);
  assign q = 1'b1;
endmodule
module top;
  logic q, other_q, iso;
  if (1) begin : g
    logic q;
    leaf local_output(.q(q));
    leaf outer_output(.q(other_q));
  end
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {g/local_output g/outer_output}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation iso0 -domain PD -applies_to outputs -clamp_value 0 -isolation_signal iso -isolation_sense high
";
        let glue = glue_for(design, "top", upf, None);
        assert!(glue.items.contains("force g.q = '0;"), "{}", glue.items);
        assert!(glue.items.contains("force other_q = '0;"), "{}", glue.items);
        assert!(!glue.items.contains("force g.other_q"), "{}", glue.items);
        assert!(!glue.items.contains("force q = '0;"), "{}", glue.items);
    }

    /// IEEE 1801 Annex G (core#326): unknown supply paths must report `$error`
    /// naming the function, path and known supply nets, without printing an
    /// "applied" message.
    #[test]
    fn unknown_supply_emits_error_before_applied_message() {
        let glue = glue_for(DESIGN, "top", ROOT_UPF, None);
        assert!(
            glue.package.contains("$error(\"[UPF] %s: unknown supply '%s' (known supplies:"),
            "{}",
            glue.package
        );
        assert!(
            glue.package.contains("if (!upf_apply(\"supply_off\", path, 1'b0, 0.0)) return 0;"),
            "{}",
            glue.package
        );
        assert!(
            glue.package.contains("if (!upf_apply(\"supply_on\", path, 1'b1, value)) return 0;"),
            "{}",
            glue.package
        );
        assert!(
            glue.package
                .contains("if (!upf_apply(\"supply_partial_on\", path, 1'b1, value)) return 0;"),
            "{}",
            glue.package
        );
    }

    /// IEEE 1801 §6.17, §6.11 (core#327): `create_supply_set` + `create_power_domain
    /// -supply {primary SS}` + `-exclude_elements` binds primary supplies and
    /// excludes named sub-instances from the parent domain's corruption set.
    #[test]
    fn supply_set_primary_and_exclude_elements_drive_domain_corruption() {
        let design = "
module blk(input logic clk, input logic [3:0] d, output logic [3:0] q);
  always @(posedge clk) q <= d;
endmodule
module top;
  logic clk = 0; logic [3:0] d = 4'h5; logic [3:0] qa, qs;
  blk u_aon(.clk(clk), .d(d), .q(qa));
  blk u_sw (.clk(clk), .d(d), .q(qs));
endmodule
";
        let upf = "
set_design_top top
create_supply_port VDD -direction in
create_supply_port VSS -direction in
create_supply_port VDD_SW -direction in
create_supply_net VDD
create_supply_net VSS
create_supply_net VDD_SW
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
connect_supply_net VDD_SW -ports {VDD_SW}
create_supply_set SS_AON -function {power VDD} -function {ground VSS}
create_supply_set SS_SW  -function {power VDD_SW} -function {ground VSS}
create_power_domain PD_AON -elements {.} -exclude_elements {u_sw} -supply {primary SS_AON}
create_power_domain PD_SW  -elements {u_sw} -supply {primary SS_SW}
";
        let glue = glue_for(design, "top", upf, None);
        assert!(
            !glue.report.iter().any(|r| r.contains("no primary supplies")),
            "domains must bind primary supplies from supply sets: {:?}",
            glue.report
        );
        assert!(
            glue.items.contains("wire upf_pd__PD_SW = upf__VDD_SW & upf__VSS;"),
            "{}",
            glue.items
        );
        assert!(
            glue.items.contains("force u_sw.q = 'x;"),
            "{}",
            glue.items
        );
        // u_sw must be excluded from PD_AON's corruption block.
        let aon_report = glue
            .report
            .iter()
            .find(|r| r.starts_with("power domain PD_AON:"))
            .expect("PD_AON report");
        assert!(aon_report.contains("power VDD, ground VSS"), "{aon_report}");
    }

    /// IEEE 1801 §5.3.3 / §6.41: a domain element may point into a generate
    /// scope or be an instance-array element. Isolation must reach the leaf
    /// instance even though the path segment is not a plain module instance.
    #[test]
    fn isolation_reaches_generate_and_array_domain_elements() {
        let design = "
module leaf(input logic a, output logic q);
  assign q = a;
endmodule
module tb;
  logic a = 1'b1, q, iso = 1'b0;
  generate
    if (1) begin : gg
      leaf gu(.a(a), .q(q));
    end
  endgenerate
  leaf arr [0:0] (.a(a), .q(q));
endmodule
";
        let upf = "
set_design_top tb
create_power_domain PD -elements {gg/gu arr[0]}
create_supply_net VDD
create_supply_net VSS
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation iso0 -domain PD -applies_to inputs -clamp_value 0 -isolation_signal iso -isolation_sense high
";
        let glue = glue_for(design, "tb", upf, None);
        for want in ["force gg.gu.a = '0;", "force arr[0].a = '0;"] {
            assert!(glue.items.contains(want), "missing `{want}`:\n{}", glue.items);
        }
    }

    /// IEEE 1801 §6.41 (core#328): `set_isolation -applies_to outputs` on a
    /// domain created with `-elements {.}` isolates the scope instance's output
    /// ports onto its parent's nets.
    #[test]
    fn root_dot_domain_isolation_clamps_scope_outputs() {
        let design = "
module core(input logic clk, input logic iso, input logic [3:0] d, output logic [3:0] q, output logic v);
  always @(posedge clk) begin q <= d; v <= 1'b1; end
endmodule
module tb;
  logic clk = 0, iso = 0; logic [3:0] d = 4'h5; logic [3:0] q; logic v;
  core dut(.clk(clk), .iso(iso), .d(d), .q(q), .v(v));
endmodule
";
        let upf = "
set_design_top core
create_power_domain PD -elements {.}
create_supply_port VDD -domain PD -direction in
create_supply_net VDD -domain PD
connect_supply_net VDD -ports {VDD}
create_supply_port VSS -domain PD -direction in
create_supply_net VSS -domain PD
connect_supply_net VSS -ports {VSS}
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation iso0 -domain PD -applies_to outputs -clamp_value 0 -isolation_signal iso -isolation_sense high
";
        let glue = glue_for(design, "tb", upf, Some("/tb/dut"));
        for want in [
            "force q = '0;",
            "force v = '0;",
            "Isolation enabled (strategy iso0) on port '/tb/dut/q', clamp 0",
            "Isolation enabled (strategy iso0) on port '/tb/dut/v', clamp 0",
        ] {
            assert!(glue.items.contains(want), "missing `{want}`:\n{}", glue.items);
        }
    }

    /// IEEE 1801 §6.41: isolation must clamp whenever the control matches its
    /// sense, including at time 0. `always @(sig)` does not fire for a
    /// variable's time-0 initializer, so an initial block is also required.
    #[test]
    fn isolation_active_at_time_zero_is_clamped() {
        let design = "
module core(input logic iso, output logic q);
  assign q = 1'b1;
endmodule
module tb;
  logic iso = 1'b1;
  logic q;
  core dut(.iso(iso), .q(q));
endmodule
";
        let upf = "
set_design_top core
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation iso0 -domain PD -applies_to outputs -clamp_value 0 -isolation_signal iso -isolation_sense high
";
        let glue = glue_for(design, "tb", upf, Some("/tb/dut"));
        // The initial block must apply the same clamps as the always block.
        let init = glue
            .items
            .split("  initial begin\n")
            .find(|seg| seg.contains("force q = '0;"))
            .expect("isolation force must appear inside an initial block");
        assert!(
            init.contains("iso === 1'b1"),
            "initial block must test the isolation signal:\n{}",
            init
        );
        assert!(
            glue.items.contains("always @(dut.iso) begin"),
            "the always block must remain for later changes:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §9.8: an unknown isolation_signal corrupts the isolated
    /// output (x), rather than passing through the driver value.
    #[test]
    fn unknown_isolation_signal_corrupts_output() {
        let design = "
module core(input logic iso, output logic q);
  assign q = 1'b1;
endmodule
module tb;
  logic iso = 1'bx;
  logic q;
  core dut(.iso(iso), .q(q));
endmodule
";
        let upf = "
set_design_top core
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation iso0 -domain PD -applies_to outputs -clamp_value 0 -isolation_signal iso -isolation_sense high
";
        let glue = glue_for(design, "tb", upf, Some("/tb/dut"));
        assert!(
            glue.items.contains("dut.iso === 1'b0"),
            "a known-inactive level must release:\n{}",
            glue.items
        );
        // The x branch must force the isolated parent net to x (the domain
        // block also forces dut.q, so match the plain `force q` from the
        // isolation body specifically).
        assert!(
            glue.items.contains("force q = 'x;"),
            "unknown isolation signal must corrupt the output to x:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.48 (core#329): a leaf variable named by `set_retention
    /// -elements {u_ret/r}` is excluded from corruption while siblings are not.
    #[test]
    fn retention_exempts_individual_leaf_variable() {
        let design = "
module ret_reg(input logic clk, input logic we, input logic [3:0] d, output logic [3:0] q);
  logic [3:0] r; logic [7:0] w;
  always_ff @(posedge clk) begin if (we) r <= d; w <= 8'hff; end
  assign q = r;
endmodule
module dut(input logic clk, input logic we, input logic [3:0] d, output logic [3:0] q);
  ret_reg u_ret(.clk(clk), .we(we), .d(d), .q(q));
endmodule
module tb;
  logic clk = 0, we = 0; logic [3:0] d = 0, q;
  dut u(.clk(clk), .we(we), .d(d), .q(q));
endmodule
";
        let upf = "
set_design_top dut
create_power_domain PD_SW -elements {u_ret}
create_supply_net VDD_SW -domain PD_SW
create_supply_net VSS -domain PD_SW
set_domain_supply_net PD_SW -primary_power_net VDD_SW -primary_ground_net VSS
set_retention ret0 -domain PD_SW -elements {u_ret/r}
";
        let glue = glue_for(design, "tb", upf, Some("/tb/u"));
        assert!(
            !glue.items.contains("force u.u_ret.r = 'x;"),
            "retained leaf r must not be corrupted:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("force u.u_ret.w = 'x;"),
            "sibling w must still be corrupted:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("force u.u_ret.r = u.u_ret.r;"),
            "retained leaf r must be frozen while domain is off (core#337):\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("release u.u_ret.r;"),
            "retained leaf r must be released on power-up (core#337):\n{}",
            glue.items
        );
        let sw_report = glue
            .report
            .iter()
            .find(|r| r.starts_with("power domain PD_SW:"))
            .expect("PD_SW report");
        assert!(
            sw_report.contains("2 corruptible signals, retention exempt: u.u_ret.r"),
            "{sw_report}"
        );
    }

    /// IEEE 1801 §6.49 / §6.50: `set_retention` without `-elements` targets
    /// the elements list that defines the power domain — every storage
    /// element of the domain, not the empty set.
    #[test]
    fn retention_defaults_to_the_domain_elements() {
        let design = "
module leaf(input logic clk, input logic we, input logic d);
  logic r, n;
  always_ff @(posedge clk) if (we) begin r <= d; n <= d; end
endmodule
module tb;
  logic clk = 0, we = 0, d = 0;
  leaf u(.clk(clk), .we(we), .d(d));
endmodule
";
        let upf = "
upf_version 2.1
set_design_top tb
create_power_domain PD -elements {u}
create_supply_net VDD
create_supply_net VSS
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention ret0 -domain PD
";
        let glue = glue_for(design, "tb", upf, None);
        assert!(
            !glue.items.contains("force u.r = 'x;") && !glue.items.contains("force u.n = 'x;"),
            "all domain storage must be retained by default:\n{}",
            glue.items
        );
        assert!(glue.items.contains("force u.r = u.r;"), "{}", glue.items);
        assert!(glue.items.contains("release u.r;"), "{}", glue.items);
        assert!(glue.items.contains("force u.n = u.n;"), "{}", glue.items);
        let report = glue
            .report
            .iter()
            .find(|r| r.starts_with("power domain PD:"))
            .expect("PD report");
        assert!(
            report.contains("0 corruptible signals, retention exempt:"),
            "{report}"
        );
    }

    /// IEEE 1801 §6.49: a set_retention -elements entry outside the extent
    /// of the named domain is excluded, so storage belonging to another
    /// domain is not exempted from corruption.
    #[test]
    fn retention_ignores_elements_outside_the_domain_extent() {
        let design = "
module leaf;
  logic r;
endmodule
module top;
  leaf u1();
  leaf u2();
endmodule
";
        let upf = "
upf_version 2.1
set_design_top top
create_supply_net VDD1
create_supply_net VDD2
create_supply_net VSS
connect_supply_net VDD1 -ports {VDD1}
connect_supply_net VDD2 -ports {VDD2}
connect_supply_net VSS -ports {VSS}
create_power_domain PD1 -elements {u1}
create_power_domain PD2 -elements {u2}
set_domain_supply_net PD1 -primary_power_net VDD1 -primary_ground_net VSS
set_domain_supply_net PD2 -primary_power_net VDD2 -primary_ground_net VSS
set_retention RET -domain PD1 -elements {u2}
";
        let glue = glue_for(design, "top", upf, None);
        assert!(
            glue.items.contains("force u2.r = 'x;"),
            "u2.r must still be corrupted by PD2, not exempt by PD1's retention:\n{}",
            glue.items
        );
        assert!(
            !glue.items.contains("force u2.r = u2.r;"),
            "u2.r must not be held by PD1's out-of-domain retention:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.48/§6.49: dot-separated element paths (e.g. `u2.r`) name
    /// the same node as the slash form and must still be recognized as
    /// inside/outside a domain extent.
    #[test]
    fn retention_dot_separated_leaf_path_stays_within_extent() {
        let design = "
module leaf;
  logic r;
endmodule
module top;
  leaf u2();
endmodule
";
        let upf = "
upf_version 2.1
set_design_top top
create_supply_net VDD2
create_supply_net VSS
connect_supply_net VDD2 -ports {VDD2}
connect_supply_net VSS -ports {VSS}
create_power_domain PD2 -elements {u2}
set_domain_supply_net PD2 -primary_power_net VDD2 -primary_ground_net VSS
set_retention RET -domain PD2 -elements {u2.r}
";
        let glue = glue_for(design, "top", upf, None);
        assert!(
            !glue.items.contains("force u2.r = 'x;"),
            "dot-separated retained leaf must not be corrupted:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("force u2.r = u2.r;"),
            "dot-separated retained leaf must be held:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.17/§6.49: a retention strategy on a nested domain keeps
    /// its elements even when an enclosing root domain (`-elements {.}`)
    /// covers the same scope; only domains nested strictly inside the
    /// retention's domain exclude elements from its extent.
    #[test]
    fn retention_on_nested_domain_survives_enclosing_root_domain() {
        let design = "
module leaf;
  logic r;
endmodule
module top;
  leaf u_ret();
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD_TOP -elements {.}
create_supply_net VDD
create_supply_net VSS
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
set_domain_supply_net PD_TOP -primary_power_net VDD -primary_ground_net VSS
create_power_domain PD_SW -elements {u_ret}
set_domain_supply_net PD_SW -primary_power_net VDD -primary_ground_net VSS
set_retention ret0 -domain PD_SW -elements {u_ret/r}
";
        let glue = glue_for(design, "top", upf, None);
        assert!(
            glue.items.contains("force u_ret.r = u_ret.r;"),
            "nested-domain retention element must be held:\n{}",
            glue.items
        );
        assert!(
            !glue.items.contains("force u_ret.r = 'x;"),
            "nested-domain retention element must not be corrupted:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.41 / §6.45: `set_isolation -exclude_elements` removes the
    /// listed ports (and all ports of a listed instance) from the strategy.
    #[test]
    fn isolation_excludes_listed_elements() {
        let design = "
module leaf(input logic a, input logic b, output logic q);
  assign q = a & b;
endmodule
module tb;
  logic a = 1'b1, b = 1'b1, iso = 1'b1, q1, q2;
  leaf u_dut(.a(a), .b(b), .q(q1));
  leaf u_other(.a(a), .b(b), .q(q2));
endmodule
";
        let upf = "
upf_version 2.1
set_design_top tb
create_power_domain PD -elements {u_dut u_other}
create_supply_net VDD
create_supply_net VSS
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation iso0 -domain PD -applies_to inputs -elements {u_dut u_other} -exclude_elements {u_dut/b u_other} -clamp_value 0 -isolation_signal iso
";
        let glue = glue_for(design, "tb", upf, None);
        assert!(glue.items.contains("force u_dut.a = '0;"), "{}", glue.items);
        assert!(!glue.items.contains("force u_dut.b = '0;"), "{}", glue.items);
        assert!(!glue.items.contains("force u_other.a = '0;"), "{}", glue.items);
        assert!(!glue.items.contains("force u_other.b = '0;"), "{}", glue.items);
    }

    /// IEEE 1801 §6.49 (core#337): a retained module instance freezes its
    /// registers on power-down and releases them on power-up.
    #[test]
    fn retention_freezes_retained_instance_while_domain_is_off() {
        let design = "
module ret_reg(input logic clk, input logic we, input logic [3:0] d, output logic [3:0] q);
  logic [3:0] r;
  always_ff @(posedge clk) if (we) r <= d;
  assign q = r;
endmodule
module dut(input logic clk, input logic we, input logic [3:0] d, output logic [3:0] q);
  ret_reg u_ret(.clk(clk), .we(we), .d(d), .q(q));
endmodule
module tb;
  logic clk = 0, we = 0; logic [3:0] d = 0, q;
  dut u(.clk(clk), .we(we), .d(d), .q(q));
endmodule
";
        let upf = "
set_design_top dut
create_power_domain PD_SW -elements {u_ret}
create_supply_net VDD_SW -domain PD_SW
create_supply_net VSS -domain PD_SW
set_domain_supply_net PD_SW -primary_power_net VDD_SW -primary_ground_net VSS
set_retention ret0 -domain PD_SW -elements {u_ret}
";
        let glue = glue_for(design, "tb", upf, Some("/tb/u"));
        assert!(
            !glue.items.contains("force u.u_ret.r = 'x;"),
            "retained r must not be corrupted:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("force u.u_ret.r = u.u_ret.r;"),
            "retained r must be frozen while off:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("release u.u_ret.r;"),
            "retained r must be released on power-up:\n{}",
            glue.items
        );
    }
    /// IEEE 1801-2018 §6.22: an explicitly declared off_state shall be an
    /// error if it evaluates True while an on_state is also True. The
    /// off_state expression must be parsed against the control map (so its
    /// controls resolve) and guarded with a run-time $error.
    #[test]
    fn explicit_off_state_conflict_is_reported() {
        let upf = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_supply_net VDD_SW
create_power_switch SW1 -input_supply_port {vin VDD} -output_supply_port {vout VDD_SW} -control_port {a clk} -on_state {s1 vin {a}} -off_state {s0 {a}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            !glue.report.iter().any(|r| r.contains("unknown control port")),
            "off_state control must resolve; report:\n{:#?}",
            glue.report
        );
        assert!(
            glue.items.contains("off_state is True while an on_state is also True"),
            "an off_state/on_state overlap must emit $error:\n{}",
            glue.items
        );
        // The conflict guard must test both the on and off conditions.
        assert!(
            glue.items.contains("=== 1'b1 &&") && glue.items.contains("&& ((clk)) === 1'b1"),
            "conflict guard must AND the on/off conditions:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §4.4/§6.22: when an explicit off_state and an on_state are
    /// both True, or when neither holds (an anonymous error state), the switch
    /// output is {UNDETERMINED, unspecified}. The generated assignment must
    /// drive x in those cases rather than leaving the output FULL_ON/OFF.
    #[test]
    fn explicit_off_state_output_is_undetermined_on_conflict_and_gap() {
        let upf = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_supply_net VDD_SW
create_power_switch SW1 -input_supply_port {vin VDD} -output_supply_port {vout VDD_SW} -control_port {a clk} -control_port {b d} -on_state {s1 vin {a}} -off_state {s0 {b}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        // The output assignment must be guarded by a `det` expression that
        // covers on&&off conflict and the !on&&!off gap.
        assert!(
            glue.items.contains("=== 1'b1 &&") && glue.items.contains("=== 1'b0 &&"),
            "output must detect both on/off conflict and anonymous gap:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("? 1'bx :"),
            "output must be driven to x on the error conditions:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("state UNDETERMINED"),
            "switch state reporting must include UNDETERMINED:\n{}",
            glue.items
        );
    }

    /// IEEE 1801-2018 §6.22: an unknown control yields a contributed value of
    /// UNDETERMINED only while the input supply port's net state is other
    /// than OFF; an OFF input means the output is OFF, not UNDETERMINED.
    #[test]
    fn switch_unknown_control_with_input_off_is_off() {
        let upf = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_supply_net VDD_SW
create_power_switch SW1 -input_supply_port {vin VDD} -output_supply_port {vout VDD_SW} -control_port {a clk} -on_state {s1 vin {a}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.items.contains("&& (upf__VDD) !== 1'b0"),
            "unknown-control UNDETERMINED must be gated by the input not being OFF:\n{}",
            glue.items
        );
    }
    /// IEEE 1801 §4.4: the corrupt value of a state element or net is the
    /// HDL's default initial value for its type. For an unpacked array (or a
    /// typedef'd array type) that is an array of X — every element must be
    /// corrupted, not skipped.
    #[test]
    fn unpacked_array_elements_are_corrupted() {
        let design = "
module blk(input logic clk, output logic [3:0] q);
  logic [3:0] arr [0:1];
  logic [3:0] two_d [0:1][0:1];
  typedef logic [3:0] arr_t [0:2];
  arr_t td;
  assign q = arr[0];
endmodule
module top;
  logic clk = 0; logic [3:0] q;
  blk u_b(.clk(clk), .q(q));
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {u_b}
create_supply_net VDD -domain PD
create_supply_net VSS -domain PD
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
";
        let glue = glue_for(design, "top", upf, None);
        for want in [
            "force u_b.arr[0] = 'x;",
            "force u_b.arr[1] = 'x;",
            "force u_b.two_d[0][0] = 'x;",
            "force u_b.two_d[1][1] = 'x;",
            "force u_b.td[0] = 'x;",
            "force u_b.td[2] = 'x;",
        ] {
            assert!(glue.items.contains(want), "missing `{want}`:\n{}", glue.items);
        }
    }

    /// IEEE 1801 §4.4: the corrupt value is the HDL default for the type.
    /// IEEE 1800 §7.6/§7.8/§7.10 give queues, dynamic arrays and associative
    /// arrays an empty default, which cannot be expressed by expanding fixed
    /// indices. A typedef of a queue must resolve the same way.
    #[test]
    fn dynamic_arrays_are_corrupted_to_empty() {
        let design = "
typedef int q_t[$];
module dut;
  logic [3:0] q[$];
  logic [3:0] da[];
  int aa[int];
  q_t tq;
endmodule
module top;
  dut u_dut();
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {u_dut}
create_supply_net VDD -domain PD
create_supply_net VSS -domain PD
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
";
        let glue = glue_for(design, "top", upf, None);
        for want in [
            "u_dut.q.delete();",
            "u_dut.da.delete();",
            "u_dut.tq.delete();",
            "u_dut.aa.delete();",
        ] {
            assert!(glue.items.contains(want), "missing `{want}`:\n{}", glue.items);
        }
    }

    /// IEEE 1801 §5.8 scoping: inside `set_scope` / `load_upf -scope`,
    /// object names are relative to the current scope. An isolation signal
    /// and a power switch control signal are HDL signals and must be
    /// resolved below the scope instance, like elements and supply nets.
    #[test]
    fn scoped_isolation_signal_and_switch_control_resolve_below_scope() {
        let design = "
module sub(input logic iso_n, input logic sw_en, output logic q);
  assign q = 1'b1;
endmodule
module top;
  logic iso_n = 0; logic sw_en = 0; logic q;
  sub u_sub(.iso_n(iso_n), .sw_en(sw_en), .q(q));
endmodule
";
        let upf = "
set_design_top top
set_scope u_sub
create_supply_net VDD
create_supply_net VSS
create_supply_net VDD_SW
create_supply_port VDD
create_supply_port VSS
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
create_power_domain PD -elements {.}
set_domain_supply_net PD -primary_power_net VDD_SW -primary_ground_net VSS
set_isolation iso0 -domain PD -clamp_value 0 -isolation_signal iso_n -isolation_sense high
create_power_switch SW -input_supply_port {vin VDD} -output_supply_port {vout VDD_SW} -control_port {en sw_en} -on_state {on vin {en}}
";
        let glue = glue_for(design, "top", upf, None);
        assert!(
            glue.items.contains("always @(u_sub.iso_n)"),
            "isolation signal must be resolved under the scope:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("u_sub.sw_en"),
            "switch control signal must be resolved under the scope:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §5.3.3.3: a name starting with `/` is design-relative and
    /// rooted in the design top instance, independent of the current scope.
    #[test]
    fn design_relative_names_are_rooted_at_the_design_top() {
        let design = "
module sub(input logic iso_n, input logic sw_en, output logic q);
  assign q = 1'b1;
endmodule
module top;
  logic iso_n = 0; logic sw_en = 0; logic q;
  sub u_sub(.iso_n(iso_n), .sw_en(sw_en), .q(q));
endmodule
";
        let upf = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_supply_net VDD_SW
create_supply_port VDD
create_supply_port VSS
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
create_power_domain PD -elements {/u_sub}
set_domain_supply_net PD -primary_power_net VDD_SW -primary_ground_net VSS
set_isolation iso0 -domain PD -clamp_value 0 -isolation_signal /u_sub/iso_n -isolation_sense high
create_power_switch SW -input_supply_port {vin VDD} -output_supply_port {vout VDD_SW} -control_port {en /u_sub/sw_en} -on_state {on vin {en}}
";
        let glue = glue_for(design, "top", upf, None);
        assert!(
            glue.items.contains("always @(u_sub.iso_n)"),
            "design-relative isolation signal not resolved:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("u_sub.sw_en"),
            "design-relative switch control not resolved:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.52: `set_scope .` leaves the current scope unchanged,
    /// so names in the commands that follow stay below the scoped instance.
    #[test]
    fn set_scope_dot_leaves_current_scope_unchanged() {
        let design = "
module sub(input logic iso_n, output logic q);
  assign q = 1'b1;
endmodule
module top;
  logic iso_n = 0; logic q;
  sub u_sub(.iso_n(iso_n), .q(q));
endmodule
";
        let upf = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_supply_port VDD
create_supply_port VSS
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
set_scope u_sub
set_scope .
create_power_domain PD -elements {.}
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation iso0 -domain PD -clamp_value 0 -isolation_signal iso_n -isolation_sense high
";
        let glue = glue_for(design, "top", upf, None);
        assert!(
            glue.items.contains("always @(u_sub.iso_n)"),
            "set_scope . must keep u_sub as current scope:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("force u_sub.q = 'x;"),
            "domain element must remain u_sub:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.17 / §6.41: a power domain or strategy name is a simple
    /// name rooted in the current scope, so two scoped UPF fragments can
    /// each declare `PD` / `iso0` without colliding.
    #[test]
    fn named_upf_objects_are_scoped() {
        let design = "
module sub(input logic iso_n, output logic q);
  assign q = 1'b1;
endmodule
module top;
  logic iso_n = 0; logic q1, q2;
  sub u1(.iso_n(iso_n), .q(q1));
  sub u2(.iso_n(iso_n), .q(q2));
endmodule
";
        let upf = "
set_design_top top
set_scope u1
create_supply_net VDD
create_supply_net VSS
create_supply_port VDD
create_supply_port VSS
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
create_power_domain PD -elements {.}
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation iso0 -domain PD -elements {.} -clamp_value 0
set_isolation_control iso0 -domain PD -isolation_signal iso_n -isolation_sense high
set_scope ..
set_scope u2
create_supply_net VDD
create_supply_net VSS
create_supply_port VDD
create_supply_port VSS
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
create_power_domain PD -elements {.}
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation iso0 -domain PD -elements {.} -clamp_value 0
set_isolation_control iso0 -domain PD -isolation_signal iso_n -isolation_sense high
";
        let glue = glue_for(design, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("power domain u1/PD: elements [u1], power u1/VDD, ground u1/VSS"),
            "domain u1/PD report wrong:\n{report}"
        );
        assert!(
            report.contains("power domain u2/PD: elements [u2], power u2/VDD, ground u2/VSS"),
            "domain u2/PD report wrong:\n{report}"
        );
        assert!(
            report.contains("isolation u1/iso0 on u1/PD:") && report.contains("isolation u2/iso0 on u2/PD:"),
            "scoped isolation strategies missing:\n{report}"
        );
        assert!(
            glue.items.contains("upf_pd__u1_PD = upf__u1_VDD & upf__u1_VSS")
                && glue.items.contains("upf_pd__u2_PD = upf__u2_VDD & upf__u2_VSS"),
            "domain supplies mixed across scopes:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.20/§6.21: `create_supply_net`/`create_supply_port -domain`
    /// creates the net/port in the scope of the named power domain, not in
    /// the current scope.
    #[test]
    fn supply_net_and_port_domain_option_places_them_in_domain_scope() {
        let design = "
module leaf;
  logic q;
endmodule
module top;
  leaf u_b();
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {u_b}
set_scope u_b
create_supply_net VDD -domain /PD
create_supply_net VSS -domain /PD
create_supply_port VDD -domain /PD
create_supply_port VSS -domain /PD
set_scope ..
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
";
        let glue = glue_for(design, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("power domain PD: elements [u_b], power VDD, ground VSS"),
            "the -domain supply net/port must live at the domain scope, not below u_b:\n{report}"
        );
        assert!(
            glue.package.contains("\"/top/VDD\"") || glue.package.contains("\"/top/VSS\""),
            "supply API paths must use the domain scope:\n{}",
            glue.package
        );
    }

    /// IEEE 1801 §6.17: `create_power_domain PD -update -elements {...}` adds
    /// to the domain defined in the same scope instead of creating a second
    /// domain with the same name (which would silently be always-on).
    #[test]
    fn create_power_domain_update_adds_elements() {
        let design = "
module dut(output logic q);
  assign q = 1'b1;
endmodule
module top;
  logic q1, q2;
  dut u1(.q(q1));
  dut u2(.q(q2));
endmodule
";
        let upf = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_supply_port VDD
create_supply_port VSS
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
create_power_domain PD -elements {u1}
create_power_domain PD -update -elements {u2}
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
";
        let glue = glue_for(design, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("power domain PD: elements [u1, u2]"),
            "-update must merge elements into PD:\n{report}"
        );
        assert!(
            glue.items.contains("force u1.q = 'x;") && glue.items.contains("force u2.q = 'x;"),
            "both updated elements must be corrupted:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.28: while a `load_upf -scope <inst>` file is parsed the
    /// design top instance is that instance, so design-relative names there
    /// are rooted at it rather than at the outermost design top.
    #[test]
    fn design_relative_names_follow_the_load_upf_scope_top() {
        let mut m = Model::default();
        assert_eq!(m.scoped("/u_sub/iso"), "u_sub/iso");
        m.scope = "u_sub".to_string();
        m.design_top_prefix = "u_sub".to_string();
        assert_eq!(m.scoped("/iso"), "u_sub/iso");
        assert_eq!(m.scoped("iso"), "u_sub/iso");
        assert_eq!(m.scoped("leaf/iso"), "u_sub/leaf/iso");
    }

    /// IEEE 1801 §6.52: inside a `load_upf -scope` file, `/` returns to the
    /// current design top instance (the scoped instance), `/name` is relative
    /// to it, and `..` at that design top is an error rather than escaping to
    /// the outermost design root.
    #[test]
    fn load_upf_scope_set_scope_root_is_the_scoped_design_top() {
        let design_src = "
module leaf;
  logic q;
endmodule
module top;
  leaf u_b();
endmodule
";
        let parsed = crate::sv_parser::parse(design_src);
        assert!(parsed.errors.is_empty(), "design failed to parse");
        let design = Design::new(&parsed.source.descriptions);
        let _ = design; // design is only needed to keep the API shape consistent.

        let dir = std::env::temp_dir().join(format!(
            "xezim_core_upf_scope_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let child = dir.join("child.upf");
        let parent = dir.join("parent.upf");
        std::fs::write(
            &child,
            "set_scope /sub\ncreate_supply_net A_NET\nset_scope /\ncreate_supply_net B_NET\nset_scope ..\ncreate_supply_net C_NET\n",
        )
        .unwrap();
        std::fs::write(
            &parent,
            "set_design_top top\nload_upf child.upf -scope u_b\n",
        )
        .unwrap();

        let mut model = Model::default();
        parse_upf_file(
            parent.to_str().unwrap(),
            &mut model,
            &mut HashMap::new(),
            0,
        )
        .unwrap();
        let _ = std::fs::remove_dir_all(&dir);

        for want in ["u_b/sub/A_NET", "u_b/B_NET", "u_b/C_NET"] {
            assert!(
                model.nets.iter().any(|n| n == want),
                "expected net `{want}`; got {:?}",
                model.nets
            );
        }
        assert!(
            !model.nets.iter().any(|n| n == "A_NET" || n == "B_NET" || n == "C_NET"),
            "names must not escape to the outermost design root: {:?}",
            model.nets
        );
        assert!(
            model
                .warnings
                .iter()
                .any(|w| w.contains("already at the design top scope")),
            "set_scope .. at the scoped design top must be reported: {:?}",
            model.warnings
        );
    }

    /// IEEE 1801 §4.4: corruption uses the HDL default initial value; types
    /// must resolve through package typedefs (`import pkg::*`, `pkg::t`) as
    /// they do for module-local typedefs.
    #[test]
    fn package_typedefs_drive_corrupt_values() {
        let design = "
package types_pkg;
  typedef real real_t;
  typedef string str_t;
  typedef struct { logic a; real b; } unpacked_s;
  typedef logic [3:0] arr_t [0:1];
endpackage
module blk;
  import types_pkg::*;
  real_t r;
  str_t s;
  unpacked_s u;
  types_pkg::arr_t ar;
endmodule
module top;
  blk u_b();
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {u_b}
create_supply_net VDD -domain PD
create_supply_net VSS -domain PD
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
";
        let glue = glue_for(design, "top", upf, None);
        for want in [
            "force u_b.r = 0.0;",
            "force u_b.s = \"\";",
            "force u_b.u.a = 'x;",
            "force u_b.u.b = 0.0;",
            "force u_b.ar[0] = 'x;",
            "force u_b.ar[1] = 'x;",
        ] {
            assert!(glue.items.contains(want), "missing `{want}`:\n{}", glue.items);
        }
    }

    /// IEEE 1801 §6.17: a descendant instance that is already in another
    /// power domain is not in this domain's extent. Powering down the parent
    /// domain must not corrupt storage owned by the child domain.
    #[test]
    fn nested_child_domain_is_not_corrupted_by_parent() {
        let design = "
module leaf(output logic cq);
  assign cq = 1'b1;
endmodule
module mid;
  logic mreg;
  assign mreg = 1'b1;
  leaf u_leaf(.cq());
endmodule
module top;
  mid u_mid();
endmodule
";
        let upf = "
set_design_top top
create_supply_net VDD_P
create_supply_net VDD_C
create_supply_net VSS
create_supply_port VDD_P
create_supply_port VDD_C
create_supply_port VSS
connect_supply_net VDD_P -ports {VDD_P}
connect_supply_net VDD_C -ports {VDD_C}
connect_supply_net VSS -ports {VSS}
create_power_domain PD_PARENT -elements {u_mid}
set_domain_supply_net PD_PARENT -primary_power_net VDD_P -primary_ground_net VSS
create_power_domain PD_CHILD -elements {u_mid/u_leaf}
set_domain_supply_net PD_CHILD -primary_power_net VDD_C -primary_ground_net VSS
";
        let glue = glue_for(design, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("power domain PD_PARENT: elements [u_mid], power VDD_P, ground VSS, 1 corruptible signals"),
            "parent domain extent must exclude the child domain:\n{report}"
        );
        assert!(
            report.contains("power domain PD_CHILD: elements [u_mid/u_leaf], power VDD_C, ground VSS, 1 corruptible signals"),
            "child domain keeps its own corruptible signal:\n{report}"
        );
    }

    /// IEEE 1801 §6.49 and §4.4: retain selected collections and expand
    /// leading fixed dimensions before clearing each unretained collection.
    #[test]
    fn retained_assoc_and_fixed_outer_dynamic_arrays_are_handled_correctly() {
        let design = "
module dut #(parameter int N = 2);
  int kept_aa[string];
  int kept_q[$];
  int kept_da[];
  int drop_aa[string];
  logic [3:0] fixed_q[2][$];
  int fixed_aa[2][int];
  int param_aa[0:N-1][int];
endmodule
module top;
  dut u_dut();
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {u_dut}
create_supply_net VDD -domain PD
create_supply_net VSS -domain PD
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention RET -domain PD -elements {u_dut/kept_aa u_dut/kept_q u_dut/kept_da}
";
        let glue = glue_for(design, "top", upf, None);
        assert!(!glue.items.contains("u_dut.kept_"), "{}", glue.items);
        for want in [
            "u_dut.drop_aa.delete();",
            "u_dut.fixed_q[0].delete();",
            "u_dut.fixed_q[1].delete();",
            "u_dut.fixed_aa[0].delete();",
            "u_dut.fixed_aa[1].delete();",
            "longint __upf_index_0;",
            "u_dut.param_aa[__upf_index_0].delete();",
        ] {
            assert!(glue.items.contains(want), "missing `{want}`:\n{}", glue.items);
        }
    }
}
