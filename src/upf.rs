//! IEEE 1801 (Unified Power Format) — a simulation subset.
//!
//! What is modelled, and where the standard says so (IEEE 1801-2015):
//! * supply nets / ports / `connect_supply_net` / `set_domain_supply_net`
//!   (§6.23, §6.24, §6.10, §6.39): a supply net is a 1-bit state signal
//!   (1 = ON, 0 = OFF, x = UNDETERMINED), a partial-on flag, and a voltage. The testbench
//!   drives the top-level supply ports through the `UPF` package functions
//!   `supply_on` / `supply_off` / `supply_partial_on` and reads them back with
//!   `get_supply_on_state` / `get_supply_voltage` (§B.2 UPF package).
//! * `create_power_switch` (§6.20): the output resolves all input supply
//!   contributions. Unknown controls, error states and conflicting input
//!   voltages can give UNDETERMINED.
//! * `create_power_domain` (§6.20) with `-elements`: the domain is powered
//!   when its primary power AND ground nets are on (§9.5 simulation
//!   semantics). While it is not, every variable, net and output of the
//!   domain's elements (recursively) is corrupted to x and holds x until the
//!   next write after power-up — modelled with `force`/`release`.
//! * `set_isolation` (§6.41) / `set_isolation_control`: while the isolation
//!   control is active the receiver reads the clamp value at the domain
//!   boundary. Element-specific strategies take precedence over domain-wide
//!   strategies. A domain switching OFF with
//!   its isolation control inactive is reported (the classic missing-
//!   isolation-enable check).
//! * `set_retention` (§6.49): selected storage survives power-down. Save
//!   and restore events transfer values to and from retention storage.
//! * `add_port_state`, `add_supply_state`, `create_pst`, `add_pst_state`:
//!   resolve FULL_ON/PARTIAL_ON/OFF supply states and the current PST as the
//!   supply nets change, including nominal-voltage and reference validation.
//! * `add_power_state`: evaluate power domain, supply-set and power-state-group
//!   states, including predicates that refer to handles such as
//!   `PD.primary.power` and legal combinations of other objects' states.
//! * `add_state_transition` and legacy `describe_state_transition`: check named
//!   legal/illegal transitions and `-complete` transition sets at runtime.
//! * `set_level_shifter`: transparent to logic values while all shifter
//!   supplies are NORMAL (IEEE 1801 §9.9); corrupt the shifted ports when any
//!   of them leaves NORMAL. Report an input rail above its output rail.
//! * `load_upf` (relative to the including file), `set_design_top`,
//!   `set_scope`, `set`/`$var`, `puts`, comments, brace lists, backslash
//!   continuations.
//!
//! Implementation: the UPF files are read before elaboration and turned into
//! SystemVerilog glue — a `UPF` package (supply functions writing the top
//! module's supply state hierarchically) and processes appended to the TOP
//! module (switch/domain state, corruption, isolation, messages). Everything
//! downstream is ordinary elaboration and simulation.
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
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

/// One option value inside an already-parsed word list: a braced value runs to
/// its matching brace (it may contain spaces and nested braces), a bare value
/// is a single word.
fn option_value(words: &[String], start: usize) -> (String, usize) {
    let mut text = String::new();
    let mut depth = 0i32;
    let mut i = start;
    while i < words.len() {
        if !text.is_empty() {
            text.push(' ');
        }
        text.push_str(&words[i]);
        depth += words[i].matches('{').count() as i32 - words[i].matches('}').count() as i32;
        i += 1;
        if depth <= 0 && !text.ends_with('{') {
            break;
        }
    }
    (text.trim().to_string(), i)
}

/// Strip the braces and whitespace a UPF expression argument is written with.
fn unwrap_braces(text: &str) -> String {
    let text = text.trim();
    text.strip_prefix('{')
        .and_then(|t| t.strip_suffix('}'))
        .unwrap_or(text)
        .trim()
        .to_string()
}

/// `-opt value` / `-flag` parsing: options with a following non-dash word
/// take it as their value; the rest are flags. Positional words are kept.
struct Args {
    positional: Vec<String>,
    opts: std::collections::BTreeMap<String, String>,
    flags: Vec<String>,
}

/// Split one `-state` block into words: the outer braces are dropped, a braced
/// group keeps its inner braces and spaces, and words split on whitespace
/// outside braces. A `-supply_expr {power == \`{FULL_ON, 1.8}}` value therefore
/// arrives as one word.
fn split_block(text: &str) -> Vec<String> {
    let text = text.trim();
    let text = text
        .strip_prefix('{')
        .and_then(|t| t.strip_suffix('}'))
        .unwrap_or(text);
    let mut out = Vec::new();
    let mut current = String::new();
    let mut depth = 0i32;
    for c in text.chars() {
        match c {
            '{' => {
                depth += 1;
                current.push(c);
            }
            '}' => {
                depth -= 1;
                current.push(c);
            }
            c if c.is_whitespace() && depth <= 0 => {
                if !current.is_empty() {
                    out.push(std::mem::take(&mut current));
                }
            }
            c => current.push(c),
        }
    }
    if !current.is_empty() {
        out.push(current);
    }
    out
}

/// Parse the options of one `-state` block into `decl`. A braced group inside
/// the block (`-state ON {-supply_expr {...} -simstate NORMAL}`) is flattened in
/// place, so both published spellings of the clause parse the same way.
fn parse_state_options(
    tokens: &[String],
    decl: &mut StateDecl,
    command: &str,
    state: &str,
    warnings: &mut Vec<String>,
) {
    let mut k = 0;
    while k < tokens.len() {
        let token = &tokens[k];
        if token.starts_with('{') && token.ends_with('}') {
            parse_state_options(&split_block(token), decl, command, state, warnings);
            k += 1;
            continue;
        }
        let option = token.trim_start_matches('-');
        match option {
            "legal" => {
                decl.legality = Some(false);
                decl.illegal = false;
                k += 1;
            }
            "illegal" => {
                decl.legality = Some(true);
                decl.illegal = true;
                k += 1;
            }
            "simstate" => {
                let (value, next) = option_value(tokens, k + 1);
                decl.simstate = Some(value);
                k = next;
            }
            "supply_expr" | "logic_expr" => {
                let (value, next) = option_value(tokens, k + 1);
                let value = unwrap_braces(&value);
                if option == "supply_expr" {
                    decl.supply_expr = Some(value);
                } else {
                    decl.logic_expr = Some(value);
                }
                k = next;
            }
            // IEEE 1801 §6.5.1: -power_expr is a legal state option. It needs
            // a power model (§6.5.5), which this subset does not model, but the
            // expression must still be consumed as one value — otherwise its
            // tokens are re-parsed as unknown options (core#10gaps).
            "power_expr" => {
                let (_, next) = option_value(tokens, k + 1);
                decl.power_expr = true;
                k = next;
            }
            other => {
                warnings.push(format!(
                    "add_power_state '{command}': unknown option -{other} in state '{state}'"
                ));
                k += 1;
            }
        }
    }
}

/// The object entry that holds the states of `object`, created on first use.
fn state_object_mut<'a>(
    model: &'a mut Model,
    kind: StateKind,
    object: &str,
) -> &'a mut PowerStateObj {
    if let Some(index) = model
        .state_objects
        .iter()
        .position(|o| o.kind == kind && o.object == object)
    {
        return &mut model.state_objects[index];
    }
    model.state_objects.push(PowerStateObj {
        kind,
        object: object.to_string(),
        states: Vec::new(),
        complete: false,
    });
    model.state_objects.last_mut().expect("just pushed")
}

/// The simstate values the LRM allows (IEEE 1801 §6.5.1, see also §4.8).
const SIMSTATES: &[&str] = &[
    "NORMAL",
    "CORRUPT_ON_CHANGE",
    "CORRUPT_STATE_ON_CHANGE",
    "CORRUPT_STATE_ON_ACTIVITY",
    "CORRUPT_ON_ACTIVITY",
    "CORRUPT",
    "NOT_NORMAL",
];

/// IEEE 1801 §6.5 `add_power_state`:
///
/// ```text
/// add_power_state [-supply | -domain | -group | -model | -instance] object_name
///   [-update]
///   [-state {state_name [-logic_expr {<expr>}] [-supply_expr {<expr>}]
///                       [-power_expr {<expr>}] [-simstate <state>]
///                       [-legal | -illegal]}]
///   [-complete]
/// ```
///
/// The object kind decides which options are legal: `-supply_expr` and
/// `-simstate` describe a supply set (§6.5.6 e, f), while a domain state is
/// defined over other power states or over its own supplies. The options are
/// checked here and the states are kept in declaration order for §9.3.
fn declare_power_states(model: &mut Model, name: &str, words: &[String]) {
    let object_key = model.scoped(name);
    let mut messages: Vec<String> = Vec::new();
    // IEEE 1801-2009 §6.8 has only `-state NAME {...}` and `-update`: the
    // supply/domain selectors and `-complete` came in IEEE 1801-2013 (UPF
    // 2.1), and group/model/instance targets in IEEE 1801-2015 (UPF 3.0).
    let version = model.std_version;
    let selector = words.iter().find_map(|w| match w.as_str() {
        "-supply" if version.is_none_or(|v| v >= V2_1) => Some(StateKind::SupplySet),
        "-domain" if version.is_none_or(|v| v >= V2_1) => Some(StateKind::Domain),
        "-group" if version.is_none_or(|v| v >= V3_0) => Some(StateKind::Group),
        // Model and instance targets are still report-only. Domain is used as
        // a placeholder selector solely to preserve the existing diagnostic.
        "-model" | "-instance" if version.is_none_or(|v| v >= V3_0) => Some(StateKind::Domain),
        _ => None,
    });
    let group_target = selector == Some(StateKind::Group)
        || (selector.is_none() && model.state_groups.iter().any(|g| *g == object_key));
    let (kind, object) = if group_target {
        if !model.state_groups.iter().any(|g| *g == object_key) {
            model.warnings.push(format!(
                "add_power_state: '{name}' is not a power state group created by create_power_state_group"
            ));
            return;
        }
        (StateKind::Group, object_key)
    } else {
        match model.domain_named(&object_key, None) {
            Some(domain) => (StateKind::Domain, domain.name.clone()),
            None => match model.resolve_supply_set(name) {
                Some(set) => (StateKind::SupplySet, set),
                None => {
                    model.warnings.push(format!(
                        "add_power_state: '{}' is neither a power domain nor a supply set or supply set handle; it is not a power state group either",
                        name
                    ));
                    return;
                }
            },
        }
    };
    if version.is_none_or(|v| v >= V3_0)
        && words
            .iter()
            .any(|w| matches!(w.as_str(), "-model" | "-instance"))
    {
        messages.push(format!(
            "add_power_state '{}': -model/-instance targets are not modelled; the states are kept on '{}'",
            name, object
        ));
    }
    if let Some(selector) = selector
        && selector != kind
        && !words
            .iter()
            .any(|w| matches!(w.as_str(), "-model" | "-instance"))
    {
        messages.push(format!(
            "add_power_state '{}': the object is a {}, not a {}",
            name,
            match kind {
                StateKind::Domain => "power domain",
                StateKind::SupplySet => "supply set",
                StateKind::Group => "power state group",
            },
            match selector {
                StateKind::Domain => "power domain (-domain)",
                StateKind::SupplySet => "supply set (-supply)",
                StateKind::Group => "power state group (-group)",
            }
        ));
    }
    let update = words.iter().any(|w| w == "-update");
    let complete = version.is_none_or(|v| v >= V2_1) && words.iter().any(|w| w == "-complete");
    let mut decls: Vec<(String, StateDecl)> = Vec::new();
    let mut i = 1;
    while i < words.len() {
        if words[i] != "-state" || i + 1 >= words.len() {
            i += 1;
            continue;
        }
        let (mut text, mut next) = option_value(&words, i + 1);
        // `-state NAME {...}` keeps the options in a following group (IEEE
        // 1801-2009 §6.8), `-state {NAME ...}` puts them inside the block
        // (IEEE 1801-2013 §6.4 onwards). The tokenizer removes the outer
        // braces of a group, so the options that follow a bare state name
        // arrive as one word starting with a state option. Both spellings of
        // the clause parse the same way.
        if next < words.len() && words[next].starts_with('{') {
            let (group, after) = option_value(&words, next);
            text.push(' ');
            text.push_str(&group);
            next = after;
        } else if next < words.len() {
            let head = split_block(&words[next])
                .into_iter()
                .next()
                .unwrap_or_default();
            if let Some(option) = head.strip_prefix('-')
                && STATE_OPTIONS.contains(&option)
            {
                let (group, after) = option_value(&words, next);
                text.push(' ');
                text.push_str(&group);
                next = after;
            }
        }
        i = next;
        let st = split_block(&text);
        let Some(first) = st.first() else { continue };
        let state = first.trim_matches(|c| c == '{' || c == '}').to_string();
        if state.starts_with('-') {
            messages.push(format!(
                "add_power_state '{}': -state without a state name",
                name
            ));
            continue;
        }
        let mut decl = StateDecl::default();
        parse_state_options(&st[1..], &mut decl, name, &state, &mut model.warnings);
        // §6.5.6 e/f: a supply expression and a simstate belong to a supply
        // set state, never to a domain state.
        if kind == StateKind::Domain
            && let Some(expr) = &decl.supply_expr
        {
            messages.push(format!(
                "add_power_state '{}': -supply_expr {{{}}} on the domain state '{}' is not allowed by IEEE 1801 §6.5.6 e); it is evaluated over the domain supplies instead",
                name, expr, state
            ));
        }
        if kind == StateKind::Domain
            && let Some(simstate) = decl.simstate.take()
        {
            messages.push(format!(
                "add_power_state '{}': -simstate {} on the domain state '{}' is not allowed by IEEE 1801 §6.5.6 f); -simstate qualifies a supply set state",
                name, simstate, state
            ));
        }
        if kind == StateKind::Group {
            if let Some(expr) = decl.supply_expr.take() {
                messages.push(format!(
                    "add_power_state '{}': -supply_expr {{{}}} on group state '{}' ignored; group states use -logic_expr",
                    name, expr, state
                ));
            }
            if let Some(simstate) = decl.simstate.take() {
                messages.push(format!(
                    "add_power_state '{}': -simstate {} on group state '{}' ignored; -simstate qualifies a supply set state",
                    name, simstate, state
                ));
            }
        }
        if let Some(simstate) = &decl.simstate
            && !SIMSTATES.contains(&simstate.as_str())
        {
            messages.push(format!(
                "add_power_state '{}': -simstate {} of state '{}' is not one of {}",
                name,
                simstate,
                state,
                SIMSTATES.join("|")
            ));
        }
        if decl.power_expr {
            messages.push(format!(
                "add_power_state '{}': -power_expr of state '{}' needs a power model (IEEE 1801 §6.5.5), which is not modelled; the state is declared only",
                name, state
            ));
        }
        if decl.supply_expr.is_none() && decl.logic_expr.is_none() {
            if !decl.power_expr {
                messages.push(format!(
                    "add_power_state '{}': state '{}' has neither -supply_expr nor -logic_expr; declared only and never active",
                    name, state
                ));
            }
            decls.push((state, decl));
            continue;
        }
        decls.push((state, decl));
    }
    let entry = state_object_mut(model, kind, &object);
    let was_complete = entry.complete;
    for (state, decl) in decls {
        match entry.states.iter_mut().find(|(n, _)| *n == state) {
            Some((_, existing)) => {
                if !update {
                    messages.push(format!(
                        "add_power_state '{}': state '{}' is already declared; a redefinition needs -update (IEEE 1801 §6.5.1), the first definition is kept",
                        name, state
                    ));
                    continue;
                }
                // §6.5.6 g) 3): once a simstate is given it may not change.
                if let (Some(old), Some(new)) = (&existing.simstate, &decl.simstate)
                    && old != new
                {
                    messages.push(format!(
                        "add_power_state '{}': -update for state '{}' changes its simstate from {} to {}, which IEEE 1801 §6.5.6 g) forbids",
                        name, state, old, new
                    ));
                }
                if decl.supply_expr.is_some() {
                    existing.supply_expr = decl.supply_expr;
                }
                if decl.logic_expr.is_some() {
                    existing.logic_expr = decl.logic_expr;
                }
                if decl.simstate.is_some() {
                    existing.simstate = decl.simstate;
                }
                if let Some(illegal) = decl.legality {
                    existing.illegal = illegal;
                }
            }
            None => {
                // §6.5.6 o): after -complete only refinements may be added.
                if was_complete && refinement_of(&state).is_none() {
                    messages.push(format!(
                        "add_power_state '{}': state '{}' is a new fundamental state after -complete, which IEEE 1801 §6.5.6 o) forbids",
                        name, state
                    ));
                    continue;
                }
                entry.states.push((state, decl));
            }
        }
    }
    if complete {
        entry.complete = true;
    }
    model.warnings.extend(messages);
}

/// Resolve the object named by a transition command. Explicit selectors are
/// checked against the actual object kind; an omitted selector accepts a
/// supply set, power domain or (for the modern command) power-state group.
fn transition_object(
    model: &Model,
    name: &str,
    selector: Option<StateKind>,
    allow_group: bool,
) -> Option<String> {
    let key = model.scoped(name);
    match selector {
        Some(StateKind::Group) if allow_group => {
            model.state_groups.iter().any(|g| *g == key).then_some(key)
        }
        Some(StateKind::Group) => None,
        Some(StateKind::Domain) => model.domain_named(&key, None).map(|d| d.name.clone()),
        Some(StateKind::SupplySet) => model.resolve_supply_set(name),
        None => {
            let mut matches = Vec::new();
            if allow_group && model.state_groups.iter().any(|g| *g == key) {
                matches.push(key.clone());
            }
            if let Some(domain) = model.domain_named(&key, None) {
                matches.push(domain.name.clone());
            }
            if let Some(set) = model.resolve_supply_set(name) {
                matches.push(set);
            }
            if matches.len() == 1 {
                matches.pop()
            } else {
                None
            }
        }
    }
}

/// Parse `-from`/`-to` and `-paired` into from/to pairs. An empty list is kept
/// as an empty state name and expanded to all legal named states during
/// validation, after all `add_power_state` commands have been executed.
fn transition_pairs(
    tokens: &[String],
    command: &str,
    transition: &str,
    warnings: &mut Vec<String>,
) -> Vec<(String, String)> {
    let mut from: Option<Vec<String>> = None;
    let mut to: Option<Vec<String>> = None;
    let mut pairs = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        match tokens[i].trim_start_matches('-') {
            "from" | "to" => {
                let (value, next) = option_value(tokens, i + 1);
                let values = split_block(&value);
                if tokens[i].trim_start_matches('-') == "from" {
                    from = Some(values);
                } else {
                    to = Some(values);
                }
                i = next;
            }
            "paired" => {
                let (value, next) = option_value(tokens, i + 1);
                let entries = split_block(&value);
                // The Tcl reader may remove both the outer list and the inner
                // pair braces before this function sees a single `-paired`
                // value. Preserve that published spelling as one (or several)
                // pairs instead of interpreting each state as a separate pair.
                if entries.len() >= 2
                    && entries.len() % 2 == 0
                    && entries
                        .iter()
                        .all(|entry| !entry.contains('{') && !entry.contains('}'))
                {
                    for pair in entries.chunks_exact(2) {
                        pairs.push((pair[0].clone(), pair[1].clone()));
                    }
                } else {
                    for pair in entries {
                        let pair = split_block(&pair);
                        if pair.len() == 2 {
                            pairs.push((pair[0].clone(), pair[1].clone()));
                        } else {
                            warnings.push(format!(
                                "{command} '{transition}': -paired entry must contain exactly a from-state and a to-state"
                            ));
                        }
                    }
                }
                i = next;
            }
            _ => i += 1,
        }
    }
    match (from, to) {
        (Some(from), Some(to)) => {
            let from = if from.is_empty() {
                vec![String::new()]
            } else {
                from
            };
            let to = if to.is_empty() {
                vec![String::new()]
            } else {
                to
            };
            for f in &from {
                for t in &to {
                    pairs.push((f.clone(), t.clone()));
                }
            }
        }
        (None, None) => {}
        _ => warnings.push(format!(
            "{command} '{transition}': -from and -to must be specified together"
        )),
    }
    pairs
}

/// IEEE 1801-2015 §6.7 `add_state_transition` and IEEE 1801-2009/2013 §6.24
/// `describe_state_transition`. The legacy command is one transition per
/// invocation; the modern command groups repeated `-transition` blocks and
/// adds `-update` and `-complete`.
fn declare_state_transitions(model: &mut Model, name: &str, words: &[String], legacy: bool) {
    let args = parse_args(words);
    let (object_name, selector) = if legacy {
        let Some(object) = args.opts.get("object") else {
            model.warnings.push(format!(
                "describe_state_transition '{name}': required -object is missing"
            ));
            return;
        };
        (object.as_str(), None)
    } else {
        let selector = words.iter().find_map(|w| match w.as_str() {
            "-supply" => Some(StateKind::SupplySet),
            "-domain" => Some(StateKind::Domain),
            "-group" => Some(StateKind::Group),
            _ => None,
        });
        if words
            .iter()
            .any(|w| matches!(w.as_str(), "-model" | "-instance"))
        {
            model.warnings.push(format!(
                "add_state_transition '{name}': -model/-instance targets are not modelled"
            ));
            return;
        }
        (name, selector)
    };
    let Some(object) = transition_object(model, object_name, selector, !legacy) else {
        model.warnings.push(format!(
            "{} '{}': unknown or ambiguous power-state object '{}'",
            if legacy {
                "describe_state_transition"
            } else {
                "add_state_transition"
            },
            name,
            object_name
        ));
        return;
    };
    let update = !legacy && args.flags.iter().any(|f| f == "update");
    let existing = model
        .state_transitions
        .iter()
        .position(|t| t.object == object);
    if update && existing.is_none() {
        model.warnings.push(format!(
            "add_state_transition '{name}': -update requires a previous declaration for '{object}'"
        ));
        return;
    }
    if !legacy && existing.is_some() && !update {
        model.warnings.push(format!(
            "add_state_transition '{name}': transitions for '{object}' already exist; refinement requires -update"
        ));
        return;
    }
    let mut declarations = Vec::new();
    if legacy {
        let mut tokens = Vec::new();
        let mut i = 1;
        while i < words.len() {
            if matches!(words[i].as_str(), "-object") {
                i += 2;
            } else {
                tokens.push(words[i].clone());
                i += 1;
            }
        }
        let mut pairs = transition_pairs(
            &tokens,
            "describe_state_transition",
            name,
            &mut model.warnings,
        );
        if pairs.is_empty() {
            model.warnings.push(format!(
                "describe_state_transition '{name}': one of -from/-to or -paired is required"
            ));
        }
        let illegal = args.flags.iter().any(|f| f == "illegal");
        declarations.push(StateTransition {
            name: name.to_string(),
            pairs: std::mem::take(&mut pairs),
            illegal,
        });
    } else {
        let mut i = 1;
        while i < words.len() {
            if words[i] != "-transition" {
                i += 1;
                continue;
            }
            let (block, next) = option_value(&words, i + 1);
            i = next;
            let tokens = split_block(&block);
            let Some(transition_name) = tokens.first() else {
                model.warnings.push(format!(
                    "add_state_transition '{name}': empty -transition block"
                ));
                continue;
            };
            let pairs = transition_pairs(
                &tokens[1..],
                "add_state_transition",
                transition_name,
                &mut model.warnings,
            );
            if pairs.is_empty() {
                model.warnings.push(format!(
                    "add_state_transition '{name}': transition '{transition_name}' needs -from/-to or -paired"
                ));
            }
            declarations.push(StateTransition {
                name: transition_name.clone(),
                pairs,
                illegal: tokens.iter().any(|t| t == "-illegal"),
            });
        }
    }
    let complete = !legacy && args.flags.iter().any(|f| f == "complete");
    let index = existing.unwrap_or_else(|| {
        model.state_transitions.push(StateTransitionSet {
            object,
            transitions: Vec::new(),
            complete: false,
        });
        model.state_transitions.len() - 1
    });
    let set = &mut model.state_transitions[index];
    for declaration in declarations {
        if declaration.pairs.is_empty() {
            continue;
        }
        if set.transitions.iter().any(|t| t.name == declaration.name) {
            model.warnings.push(format!(
                "{} '{}': transition '{}' is already declared",
                if legacy {
                    "describe_state_transition"
                } else {
                    "add_state_transition"
                },
                name,
                declaration.name
            ));
            continue;
        }
        set.transitions.push(declaration);
    }
    if complete {
        set.complete = true;
    }
}

/// IEEE 1801-2015 §6.8 `add_supply_state`. Named states are resolved against
/// the actual supply net so both PST and add_power_state expressions use the
/// same FULL_ON/PARTIAL_ON/OFF and nominal-voltage semantics.
fn declare_supply_states(model: &mut Model, name: &str, words: &[String]) {
    let key = model.scoped(name);
    let resolved =
        if model.nets.iter().any(|n| *n == key) || model.ports.iter().any(|(p, _)| *p == key) {
            Some(key)
        } else if let Some((handle, function)) = name.rsplit_once('.')
            && matches!(function, "power" | "ground")
        {
            model
                .resolve_supply_set(handle)
                .and_then(|set| model.supply_set_rail(&set, function == "power"))
        } else {
            None
        };
    let Some(supply) = resolved else {
        model.warnings.push(format!(
            "add_supply_state '{name}': object is not an existing supply port, supply net, or supply set function"
        ));
        return;
    };
    let mut states = Vec::new();
    let mut i = 1;
    while i < words.len() {
        if words[i] != "-state" {
            i += 1;
            continue;
        }
        let (block, next) = option_value(&words, i + 1);
        i = next;
        let tokens = split_block(&block);
        let Some(state) = tokens.first() else {
            model.warnings.push(format!(
                "add_supply_state '{name}': -state without a state name"
            ));
            continue;
        };
        let Some(raw_value) = tokens.get(1) else {
            model.warnings.push(format!(
                "add_supply_state '{name}': state '{state}' has no voltage or off value"
            ));
            continue;
        };
        let value = split_block(raw_value);
        let normalized = if value.len() == 2 {
            let state = value[0].to_ascii_uppercase();
            match state.as_str() {
                "FULL_ON" => value[1].clone(),
                "PARTIAL_ON" | "OFF" | "UNDETERMINED" => format!("{state}@{}", value[1]),
                _ => unwrap_braces(raw_value),
            }
        } else {
            unwrap_braces(raw_value)
        };
        states.push((state.clone(), normalized));
    }
    if let Some((_, existing)) = model.supply_states.iter_mut().find(|(s, _)| *s == supply) {
        existing.extend(states);
    } else {
        model.supply_states.push((supply, states));
    }
}

fn parse_args(words: &[String]) -> Args {
    let mut a = Args {
        positional: Vec::new(),
        opts: Default::default(),
        flags: Vec::new(),
    };
    let mut i = 0;
    while i < words.len() {
        let w = &words[i];
        if let Some(opt) = w.strip_prefix('-') {
            // A braced group starts with `{` in the source and is handed to
            // this function as one word without its outer braces; when its
            // first token is an option (IEEE 1801-2009 §6.8
            // `-state NAME {...}`) the whole word contains whitespace and is
            // a state block, never an option name.
            let is_name = !opt.is_empty()
                && !opt.chars().next().unwrap().is_ascii_digit()
                && !opt.chars().any(|c| c.is_whitespace() || c == '{' || c == '}');
            if is_name {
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
    w.starts_with('-')
        && w.len() > 1
        && !w.as_bytes()[1].is_ascii_digit()
        && !w.chars().any(|c| c.is_whitespace() || c == '{' || c == '}')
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
    scope: String,
    #[expect(dead_code, reason = "retain parsed UPF metadata for model extensions")]
    file: String,
}

#[derive(Debug, Clone, Default)]
struct SupplySet {
    power: Option<String>,
    ground: Option<String>,
    /// IEEE 1801 §6.27: the bias functions (`nwell`, `pwell`, `deepnwell`,
    /// `deeppwell`) each associated with a supply net.
    bias: Vec<(String, String)>,
}

impl SupplySet {
    fn function(&self, role: &str) -> Option<&String> {
        match role {
            "power" => self.power.as_ref(),
            "ground" => self.ground.as_ref(),
            other => self
                .bias
                .iter()
                .find(|(name, _)| name.eq_ignore_ascii_case(other))
                .map(|(_, net)| net),
        }
    }

    /// All supply nets associated with a function of this supply set.
    fn function_nets(&self) -> Vec<String> {
        let mut nets = Vec::new();
        for net in [self.power.as_ref(), self.ground.as_ref()]
            .into_iter()
            .flatten()
            .chain(self.bias.iter().map(|(_, net)| net))
        {
            if !nets.contains(net) {
                nets.push(net.clone());
            }
        }
        nets
    }
}

/// IEEE 1801-2024 §6.23 `-switch_type`. A coarse-grain switch drives its
/// output supply port; a fine-grain switch exists in the HDL and is described
/// by `-instances`, so it has no output supply port to drive here.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SwitchType {
    CoarseGrain,
    FineGrain,
    Both,
}

impl SwitchType {
    /// IEEE 1801-2015 (UPF 3.0) introduced `-switch_type` and the fine-grain
    /// switch; IEEE 1801-2013 and IEEE 1801-2009 describe coarse-grain
    /// switches only.
    fn is_specified(version: Option<StdVersion>) -> bool {
        version.is_none_or(|version| version >= V3_0)
    }

    fn parse(value: &str) -> Option<Self> {
        match value {
            "coarse_grain" => Some(Self::CoarseGrain),
            "fine_grain" => Some(Self::FineGrain),
            "both" => Some(Self::Both),
            _ => None,
        }
    }

    /// Whether the switch model supplies an output net that the four-state
    /// simulation drives.
    fn drives_output(self) -> bool {
        !matches!(self, Self::FineGrain)
    }
}

/// The clause that defines `create_power_switch` in each revision: §6.20 in
/// IEEE 1801-2009, §6.18 in IEEE 1801-2013, §6.22 in IEEE 1801-2015 and
/// IEEE 1801-2018, and §6.23 in IEEE 1801-2024. The switch rules are the same
/// content in every revision, only renumbered.
fn switch_clause(version: Option<StdVersion>) -> &'static str {
    match version {
        Some(version) if version < V2_1 => "6.20",
        Some(version) if version < V3_0 => "6.18",
        Some(version) if version < V4_0 => "6.22",
        _ => "6.23",
    }
}

#[derive(Debug, Clone)]
struct Switch {
    name: String,
    #[expect(dead_code, reason = "retain parsed UPF metadata for model extensions")]
    domain: Option<String>,
    switch_type: SwitchType,
    /// IEEE 1801-2024 §6.23 `-instances`: hierarchical names of the leaf cells
    /// that implement a fine-grain switch.
    instances: Vec<String>,
    inputs: Vec<(String, String)>,
    output: (String, String),
    controls: Vec<(String, String)>,
    on_states: Vec<(String, String, bool)>,
    off_states: Vec<String>,
    error_states: Vec<String>,
    /// IEEE 1801 §6.23 `-ack_port {port_name net_name [boolean_expression]}`.
    ack_ports: Vec<(String, String, String)>,
    /// IEEE 1801 §6.23 `-ack_delay {port_name delay}`.
    ack_delays: Vec<(String, String)>,
}

/// IEEE 1801 §6.41/§6.44: one positional tuple formed from the
/// `-isolation_signal`, `-isolation_sense`, `-clamp_value` and
/// `-isolation_supply` lists. The right-most active tuple wins.
#[derive(Debug, Clone)]
struct IsoRequirement {
    signal: String,
    sense: String,
    clamp: String,
    supply_set: Option<String>,
    /// IEEE 1801 §6.48: `-isolation_supply {}` (empty list) means the
    /// isolation cell is implicitly powered by the primary supply set of the
    /// location domain; the rail needed for the clamp must be FULL_ON.
    supply_empty: bool,
}

#[derive(Debug, Clone)]
struct Isolation {
    location: Option<String>,
    name: String,
    domain: String,
    /// IEEE 1801 §6.41: veto isolation on selected elements.
    disabled: bool,
    /// IEEE 1801 §5.7.4.3 option-based precedence (0 = -no_isolation,
    /// 1 = both -source and -sink, 2 = one of them, 3 = none).
    option_rank: u8,
    applies_to: Option<String>,
    elements: Vec<String>,
    exclude_elements: Vec<String>,
    requirements: Vec<IsoRequirement>,
    power: Option<String>,
    ground: Option<String>,
    /// IEEE 1801-2024 §6.48 `-async_set_reset {net_name high|low}` and
    /// `-async_clamp_value <0|1>`, valid only for `-clamp_value latch`.
    async_set_reset: Option<(String, String)>,
    async_clamp_value: Option<String>,
}

#[derive(Debug, Clone)]
struct Retention {
    name: String,
    domain: String,
    elements: Vec<String>,
    exclude_elements: Vec<String>,
    disabled: bool,
    supply_set: Option<String>,
    power: Option<String>,
    ground: Option<String>,
    save: Option<RetentionEvent>,
    restore: Option<RetentionEvent>,
    /// IEEE 1801 §9.7 (UPF 3.1): `-save_condition` / `-restore_condition`
    /// gate an event on a boolean expression; `-retention_condition` gates
    /// both. The expressions are SystemVerilog over scope signals.
    save_condition: Option<String>,
    restore_condition: Option<String>,
    retention_condition: Option<String>,
    /// IEEE 1801-2024 §6.53: continuous power-down and restore-period gates.
    powerdown_period_condition: Option<String>,
    restore_period_condition: Option<String>,
    /// IEEE 1801-2024 §6.53 `-async_set_reset_effect`.
    async_set_reset_effect: Option<String>,
}

impl Retention {
    /// No save or restore event, no condition and none of the 2024 period or
    /// async-reset options: nothing controls when the retained value is stored
    /// or loaded.
    fn is_uncontrolled(&self) -> bool {
        self.save.is_none()
            && self.restore.is_none()
            && self.save_condition.is_none()
            && self.restore_condition.is_none()
            && self.retention_condition.is_none()
            && self.powerdown_period_condition.is_none()
            && self.restore_period_condition.is_none()
            && self.async_set_reset_effect.is_none()
    }
}

/// IEEE 1801 §6.56 `set_simstate_behavior`. Rules select models and/or
/// instances; `-domain` is retained only as a compatibility extension for the
/// old xezim subset and is expanded to that domain's elements.
#[derive(Debug, Clone)]
struct SimstateBehavior {
    behavior: String,
    lib: Option<String>,
    models: Vec<String>,
    elements: Vec<String>,
    exclude_elements: Vec<String>,
    domain: Option<String>,
}

/// IEEE 1801 §6.45 `set_level_shifter`. The subset keeps level shifters
/// transparent while their supplies are NORMAL (there is no analog value to
/// translate in four-state simulation), corrupts their ports otherwise
/// (§9.9), and flags a shifter whose input rail is above its output rail.
#[derive(Debug, Clone)]
struct LevelShifter {
    name: String,
    domain: String,
    elements: Vec<String>,
    exclude_elements: Vec<String>,
    /// Supply set references (`PD.primary`, `SS`), resolved to a supply set
    /// key at parse time; the rails they name drive the voltage comparison.
    input_supply: Option<String>,
    output_supply: Option<String>,
    internal_supply: Option<String>,
    applies_to: Option<String>,
    applies_to_boundary: Option<String>,
    location: Option<String>,
}

#[derive(Debug, Clone)]
struct Repeater {
    name: String,
    domain: String,
    elements: Vec<String>,
    exclude_elements: Vec<String>,
    supply_set: String,
    source: Option<String>,
    sink: Option<String>,
    applies_to: Option<String>,
}

/// IEEE 1801 clause 7 library metadata. Keeping the options, rather than only
/// cell names, lets mapping validation check cell type and implementation
/// constraints without pretending to replace a Liberty reader.
#[derive(Debug, Clone)]
struct PmuCellDefinition {
    kind: String,
    cells: Vec<String>,
    options: HashMap<String, String>,
    flags: Vec<String>,
}

#[derive(Debug, Clone)]
struct CellMapping {
    kind: String,
    names: Vec<String>,
    domain: Option<String>,
    elements: Vec<String>,
    exclude_elements: Vec<String>,
    lib_cells: Vec<String>,
    lib_cell_type: Option<String>,
    lib_model_name: Option<String>,
    port_map: Vec<(String, String)>,
}

/// IEEE 1801 §6.53: a save/restore signal is either edge-triggered or
/// level-sensitive. For level-sensitive events the trailing edge of the active
/// level is derived from `active`, while UPF 4.0 additionally treats a
/// level-sensitive restore as a continuous restore period.
#[derive(Debug, Clone, Copy)]
enum RetentionSense {
    Edge(&'static str),
    Level { active: &'static str, trailing_edge: &'static str },
}

impl RetentionSense {
    fn edge(self) -> &'static str {
        match self {
            Self::Edge(edge) => edge,
            Self::Level { trailing_edge, .. } => trailing_edge,
        }
    }
}

#[derive(Debug, Clone)]
struct RetentionEvent {
    signal: String,
    sense: RetentionSense,
}

#[derive(Debug, Clone)]
struct Pst {
    name: String,
    supplies: Vec<String>,
    states: Vec<(String, Vec<String>)>,
}

#[derive(Debug, Clone)]
struct Association {
    supply_set: String,
    object: String,
    slot: String,
}

/// One `-state` clause of `add_power_state` (IEEE 1801 §6.5.1). A state names
/// the supply values that select it (`-supply_expr`, supply sets only), the
/// other power states that select it (`-logic_expr`), its power consumption
/// (`-power_expr`, power models only), its `-simstate`, and whether it is
/// `-legal` (the default) or `-illegal`.
#[derive(Debug, Clone, Default)]
struct StateDecl {
    supply_expr: Option<String>,
    logic_expr: Option<String>,
    power_expr: bool,
    simstate: Option<String>,
    /// `Some` when the command explicitly wrote `-legal` or `-illegal`, so
    /// `-update` only changes legality when it was actually specified.
    legality: Option<bool>,
    illegal: bool,
}

/// Whether an `add_power_state` object is a power domain (system-level states
/// over other states) or a supply set / supply set handle (supply states).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StateKind {
    Domain,
    SupplySet,
    Group,
}

/// The states one `add_power_state` object carries (IEEE 1801 §6.5). States
/// keep declaration order, `-complete` is remembered because it turns "no state
/// matches" into an error (§6.5.6 n), and `-illegal` states stay in the list so
/// a run can report them once they become active (§6.5.6 m).
#[derive(Debug, Clone)]
struct PowerStateObj {
    kind: StateKind,
    object: String,
    states: Vec<(String, StateDecl)>,
    complete: bool,
}

/// One `add_state_transition -transition {...}` clause, or one legacy
/// `describe_state_transition` command. Both spellings have the same
/// from/to/paired and legality semantics (IEEE 1801-2013 §6.24 and
/// IEEE 1801-2024 §6.7).
#[derive(Debug, Clone)]
struct StateTransition {
    name: String,
    pairs: Vec<(String, String)>,
    illegal: bool,
}

/// Transition declarations belonging to one power-state object. `-complete`
/// makes every undeclared transition illegal; `-update` adds to the same set.
#[derive(Debug, Clone)]
struct StateTransitionSet {
    object: String,
    transitions: Vec<StateTransition>,
    complete: bool,
}

/// The abstract state a hierarchical state name refines (`ON.TURBO` -> `ON`,
/// IEEE 1801 §6.5.1).
fn refinement_of(state: &str) -> Option<&str> {
    state.rsplit_once('.').map(|(abstract_state, _)| abstract_state)
}

/// The `upf_version` value, i.e. which IEEE 1801 revision the file is written
/// against. The option set of several commands changed between revisions, so
/// the revision is part of the semantic model rather than pure metadata.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct StdVersion {
    major: u32,
    minor: u32,
}

impl StdVersion {
    const fn new(major: u32, minor: u32) -> Self {
        Self { major, minor }
    }

    /// `upf_version` is `<major>.<minor>` (IEEE 1801 §6.54).
    fn parse(text: &str) -> Option<Self> {
        let (major, minor) = text.split_once('.')?;
        Some(Self::new(major.parse().ok()?, minor.parse().ok()?))
    }

    /// The IEEE 1801 revision a UPF version maps to.
    fn revision(self) -> &'static str {
        match (self.major, self.minor) {
            (1, 0) => "Accellera UPF 1.0",
            (2, 0) => "IEEE 1801-2009 (UPF 2.0)",
            (2, 1) => "IEEE 1801-2013 (UPF 2.1)",
            (3, 0) => "IEEE 1801-2015 (UPF 3.0)",
            (3, 1) => "IEEE 1801-2018 (UPF 3.1)",
            (4, 0) => "IEEE 1801-2024 (UPF 4.0)",
            _ => "an unlisted IEEE 1801 revision",
        }
    }
}

/// How a revision treats an option: valid, still accepted but deprecated, or
/// a legacy construct listed in Annex D.
#[derive(Clone, Copy, PartialEq, Eq)]
enum OptionStatus {
    Current,
    Deprecated,
    Legacy,
}

const V1_0: StdVersion = StdVersion::new(1, 0);
const V2_1: StdVersion = StdVersion::new(2, 1);
const V3_0: StdVersion = StdVersion::new(3, 0);
const V3_1: StdVersion = StdVersion::new(3, 1);
const V4_0: StdVersion = StdVersion::new(4, 0);

/// An option whose spelling or status changed between IEEE 1801 revisions.
/// For `Current` entries `first`/`last` bound the revisions whose syntax lists
/// the spelling; for `Deprecated`/`Legacy` entries they bound the revisions in
/// which that status applies. `note` names the replacement or neighbouring
/// revision spelling.
struct VersionedOption {
    command: &'static str,
    option: &'static str,
    first: StdVersion,
    last: Option<StdVersion>,
    status: OptionStatus,
    note: &'static str,
}

impl VersionedOption {
    const fn new(
        command: &'static str,
        option: &'static str,
        first: StdVersion,
        last: Option<StdVersion>,
        status: OptionStatus,
        note: &'static str,
    ) -> Self {
        Self { command, option, first, last, status, note }
    }
}

/// Every revision-dependent option of the commands this subset models, taken
/// from the published syntax and Annex D of IEEE 1801-2013/2015/2018/2024.
const VERSIONED_OPTIONS: &[VersionedOption] = &[
    // ---- add_power_state (§6.5 in 2015/2024; §6.8 in 2009; §6.4 in 2013) ----
    VersionedOption::new("add_power_state", "supply", V2_1, None, OptionStatus::Current,
        "added in IEEE 1801-2013 (UPF 2.1)"),
    VersionedOption::new("add_power_state", "domain", V2_1, None, OptionStatus::Current,
        "added in IEEE 1801-2013 (UPF 2.1)"),
    VersionedOption::new("add_power_state", "complete", V2_1, None, OptionStatus::Current,
        "added in IEEE 1801-2013 (UPF 2.1)"),
    VersionedOption::new("add_power_state", "group", V3_0, None, OptionStatus::Current,
        "added in IEEE 1801-2015 (UPF 3.0)"),
    VersionedOption::new("add_power_state", "model", V3_0, None, OptionStatus::Current,
        "added in IEEE 1801-2015 (UPF 3.0)"),
    VersionedOption::new("add_power_state", "instance", V3_0, None, OptionStatus::Current,
        "added in IEEE 1801-2015 (UPF 3.0)"),
    VersionedOption::new("add_power_state", "power_expr", V3_0, None, OptionStatus::Current,
        "added in IEEE 1801-2015 (UPF 3.0)"),

    // ---- create_power_domain (§6.20 in 2015/2018; §6.21 in 2024) ----
    VersionedOption::new("create_power_domain", "include_scope", V1_0, Some(V2_1), OptionStatus::Current,
        "available in IEEE 1801-2013 (UPF 2.1) and earlier"),
    VersionedOption::new("create_power_domain", "boundary_supplies", V3_1, None, OptionStatus::Current,
        "added in IEEE 1801-2018 (UPF 3.1)"),

    // ---- connect_supply_net (§6.14) ----
    VersionedOption::new("connect_supply_net", "vcm", V4_0, None, OptionStatus::Current,
        "added in IEEE 1801-2024 (UPF 4.0)"),
    VersionedOption::new("connect_supply_net", "vct", V4_0, None, OptionStatus::Legacy,
        "legacy in IEEE 1801-2024 (UPF 4.0), Annex D.2.3.5"),

    // ---- create_power_switch / create_supply_net (§6.23/§6.25 in 2024) ----
    VersionedOption::new("create_power_switch", "domain", V4_0, None, OptionStatus::Legacy,
        "legacy in IEEE 1801-2024 (UPF 4.0), Annex D.2.3.8"),
    VersionedOption::new("create_power_switch", "switch_type", V3_0, None, OptionStatus::Current,
        "added in IEEE 1801-2015 (UPF 3.0); earlier revisions describe coarse-grain switches only"),
    VersionedOption::new("create_power_switch", "instances", V3_0, None, OptionStatus::Current,
        "added in IEEE 1801-2015 (UPF 3.0); earlier revisions describe coarse-grain switches only"),
    VersionedOption::new("create_power_switch", "instance", V2_1, Some(V2_1), OptionStatus::Current,
        "-instances in IEEE 1801-2015 (UPF 3.0)"),
    VersionedOption::new("create_power_switch", "update", V2_1, None, OptionStatus::Current,
        "added in IEEE 1801-2013 (UPF 2.1)"),
    VersionedOption::new("create_supply_net", "domain", V4_0, None, OptionStatus::Legacy,
        "legacy in IEEE 1801-2024 (UPF 4.0), Annex D.2.3.9"),
    VersionedOption::new("create_supply_net", "virtual", V4_0, None, OptionStatus::Current,
        "added in IEEE 1801-2024 (UPF 4.0), §6.25"),
    VersionedOption::new("create_supply_net", "tunneling", V4_0, None, OptionStatus::Current,
        "added in IEEE 1801-2024 (UPF 4.0), §6.25"),
    VersionedOption::new("create_supply_port", "virtual", V4_0, None, OptionStatus::Current,
        "added in IEEE 1801-2024 (UPF 4.0), §6.26"),
    VersionedOption::new("create_supply_set", "virtual", V4_0, None, OptionStatus::Current,
        "added in IEEE 1801-2024 (UPF 4.0), §6.27"),

    // ---- load_upf (§6.35 in 2024) ----
    VersionedOption::new("load_upf", "implementation", V4_0, None, OptionStatus::Current,
        "added in IEEE 1801-2024 (UPF 4.0)"),

    // ---- set_level_shifter (§6.43/§6.45/§6.49) ----
    VersionedOption::new("set_level_shifter", "applies_to_boundary", V3_0, None, OptionStatus::Current,
        "added in IEEE 1801-2015 (UPF 3.0)"),
    VersionedOption::new("set_level_shifter", "input_supply_set", V1_0, Some(V2_1), OptionStatus::Current,
        "-input_supply in IEEE 1801-2015 (UPF 3.0)"),
    VersionedOption::new("set_level_shifter", "output_supply_set", V1_0, Some(V2_1), OptionStatus::Current,
        "-output_supply in IEEE 1801-2015 (UPF 3.0)"),
    VersionedOption::new("set_level_shifter", "internal_supply_set", V1_0, Some(V2_1), OptionStatus::Current,
        "-internal_supply in IEEE 1801-2015 (UPF 3.0)"),
    VersionedOption::new("set_level_shifter", "input_supply", V3_0, None, OptionStatus::Current,
        "-input_supply_set in IEEE 1801-2013 (UPF 2.1)"),
    VersionedOption::new("set_level_shifter", "output_supply", V3_0, None, OptionStatus::Current,
        "-output_supply_set in IEEE 1801-2013 (UPF 2.1)"),
    VersionedOption::new("set_level_shifter", "internal_supply", V3_0, None, OptionStatus::Current,
        "-internal_supply_set in IEEE 1801-2013 (UPF 2.1)"),
    VersionedOption::new("set_level_shifter", "use_equivalence", V2_1, Some(V3_0), OptionStatus::Current,
        "-use_functional_equivalence in IEEE 1801-2018 (UPF 3.1)"),
    VersionedOption::new("set_level_shifter", "use_functional_equivalence", V3_1, None, OptionStatus::Current,
        "-use_equivalence in IEEE 1801-2015 (UPF 3.0)"),

    // ---- set_isolation (§6.41/§6.44/§6.48) ----
    VersionedOption::new("set_isolation", "applies_to_boundary", V3_0, None, OptionStatus::Current,
        "added in IEEE 1801-2015 (UPF 3.0)"),
    VersionedOption::new("set_isolation", "isolation_supply_set", V1_0, Some(V2_1), OptionStatus::Current,
        "-isolation_supply in IEEE 1801-2015 (UPF 3.0)"),
    VersionedOption::new("set_isolation", "isolation_supply", V3_0, None, OptionStatus::Current,
        "-isolation_supply_set in IEEE 1801-2013 (UPF 2.1)"),
    VersionedOption::new("set_isolation", "use_equivalence", V1_0, Some(V3_0), OptionStatus::Current,
        "-use_functional_equivalence in IEEE 1801-2018 (UPF 3.1)"),
    VersionedOption::new("set_isolation", "use_functional_equivalence", V3_1, None, OptionStatus::Current,
        "-use_equivalence in IEEE 1801-2015 (UPF 3.0)"),
    VersionedOption::new("set_isolation", "applies_to_sink_off_clamp", V4_0, None, OptionStatus::Deprecated,
        "deprecated in IEEE 1801-2024 (UPF 4.0), Annex D.2.2.2"),
    VersionedOption::new("set_isolation", "applies_to_source_off_clamp", V4_0, None, OptionStatus::Deprecated,
        "deprecated in IEEE 1801-2024 (UPF 4.0), Annex D.2.2.2"),
    VersionedOption::new("set_isolation", "isolation_power_net", V3_1, None, OptionStatus::Legacy,
        "use -isolation_supply (legacy in IEEE 1801-2018 (UPF 3.1), Annex D.2.3.8)"),
    VersionedOption::new("set_isolation", "isolation_ground_net", V3_1, None, OptionStatus::Legacy,
        "use -isolation_supply (legacy in IEEE 1801-2018 (UPF 3.1), Annex D.2.3.8)"),
    VersionedOption::new("set_isolation", "async_set_reset", V4_0, None, OptionStatus::Current,
        "added in IEEE 1801-2024 (UPF 4.0), §6.48"),
    VersionedOption::new("set_isolation", "async_clamp_value", V4_0, None, OptionStatus::Current,
        "added in IEEE 1801-2024 (UPF 4.0), §6.48"),

    // ---- set_retention (§6.49/§6.50/§6.53) ----
    VersionedOption::new("set_retention", "retention_supply_set", V1_0, Some(V2_1), OptionStatus::Current,
        "-retention_supply in IEEE 1801-2015 (UPF 3.0)"),
    VersionedOption::new("set_retention", "retention_supply", V3_0, None, OptionStatus::Current,
        "-retention_supply_set in IEEE 1801-2013 (UPF 2.1)"),
    VersionedOption::new("set_retention", "save_condition", V4_0, None, OptionStatus::Legacy,
        "use -save_event_condition (legacy in IEEE 1801-2024 (UPF 4.0), Annex D.2.3.15)"),
    VersionedOption::new("set_retention", "restore_condition", V4_0, None, OptionStatus::Legacy,
        "use -restore_event_condition (legacy in IEEE 1801-2024 (UPF 4.0), Annex D.2.3.15)"),
    VersionedOption::new("set_retention", "retention_condition", V4_0, None, OptionStatus::Legacy,
        "use -powerdown_period_condition (legacy in IEEE 1801-2024 (UPF 4.0), Annex D.2.3.15)"),
    VersionedOption::new("set_retention", "save_event_condition", V4_0, None, OptionStatus::Current,
        "-save_condition in IEEE 1801-2018 (UPF 3.1)"),
    VersionedOption::new("set_retention", "restore_event_condition", V4_0, None, OptionStatus::Current,
        "-restore_condition in IEEE 1801-2018 (UPF 3.1)"),
    VersionedOption::new("set_retention", "powerdown_period_condition", V4_0, None, OptionStatus::Current,
        "-retention_condition in IEEE 1801-2018 (UPF 3.1)"),
    VersionedOption::new("set_retention", "restore_period_condition", V4_0, None, OptionStatus::Current,
        "added in IEEE 1801-2024 (UPF 4.0)"),
    VersionedOption::new("set_retention", "applies_to", V4_0, None, OptionStatus::Current,
        "added in IEEE 1801-2024 (UPF 4.0)"),
    VersionedOption::new("set_retention", "async_set_reset_effect", V4_0, None, OptionStatus::Current,
        "added in IEEE 1801-2024 (UPF 4.0)"),
    VersionedOption::new("set_retention", "retention_power_net", V3_1, None, OptionStatus::Legacy,
        "use -retention_supply (legacy in IEEE 1801-2018 (UPF 3.1), Annex D.2.3.9)"),
    VersionedOption::new("set_retention", "retention_ground_net", V3_1, None, OptionStatus::Legacy,
        "use -retention_supply (legacy in IEEE 1801-2018 (UPF 3.1), Annex D.2.3.9)"),
    VersionedOption::new("set_repeater", "repeater_supply_set", V2_1, Some(V2_1), OptionStatus::Current,
        "-repeater_supply in IEEE 1801-2015 (UPF 3.0)"),
    VersionedOption::new("set_repeater", "repeater_supply", V3_0, None, OptionStatus::Current,
        "-repeater_supply_set in IEEE 1801-2013 (UPF 2.1)"),
    VersionedOption::new("set_repeater", "use_equivalence", V2_1, Some(V3_0), OptionStatus::Current,
        "-use_functional_equivalence in IEEE 1801-2018 (UPF 3.1)"),
    VersionedOption::new("set_repeater", "use_functional_equivalence", V3_1, None, OptionStatus::Current,
        "-use_equivalence in IEEE 1801-2015 (UPF 3.0)"),
    VersionedOption::new("use_interface_cell", "update_any", V2_1, Some(V3_1), OptionStatus::Current,
        "present in IEEE 1801-2013 (UPF 2.1) through IEEE 1801-2018 (UPF 3.1) and removed in IEEE 1801-2024 (UPF 4.0)"),
];

/// The options each modelled command has in IEEE 1801-2015, with the clause
/// the list was taken from. A command whose option is absent from its revision
/// list is reported, so an option can never be dropped silently; the lists are
/// deliberately limited to the clauses quoted here and a command outside the
/// table is not checked.
const LRM_OPTIONS: &[(&str, &str, &[&str])] = &[
    (
        "add_power_state",
        "6.5",
        &["supply", "domain", "group", "model", "instance", "update", "complete", "state"],
    ),
    (
        "add_state_transition",
        "6.7",
        &["supply", "domain", "group", "model", "instance", "update", "transition", "complete"],
    ),
    ("add_supply_state", "6.8", &["state"]),
    ("create_power_state_group", "6.22", &[]),
    (
        "describe_state_transition",
        "6.24",
        &["object", "from", "to", "paired", "legal", "illegal"],
    ),
    (
        "add_port_state",
        "6.4",
        &["state"],
    ),
    (
        "create_pst",
        "6.23",
        &["supplies"],
    ),
    (
        "add_pst_state",
        "6.6",
        &["pst", "state"],
    ),
    (
        "create_power_domain",
        "6.20",
        &[
            "atomic",
            "elements",
            "subdomains",
            "exclude_elements",
            "supply",
            "available_supplies",
            "define_func_type",
            "update",
        ],
    ),
    (
        "create_supply_set",
        "6.26",
        &["function", "update", "virtual"],
    ),
    (
        "associate_supply_set",
        "6.10",
        &["handle"],
    ),
    (
        "set_domain_supply_net",
        "6.42",
        &["primary_power_net", "primary_ground_net"],
    ),
    (
        "create_power_switch",
        "6.22",
        &[
            "switch_type",
            "output_supply_port",
            "input_supply_port",
            "control_port",
            "on_state",
            "on_partial_state",
            "off_state",
            "supply_set",
            "ack_port",
            "ack_delay",
            "error_state",
            "domain",
            "instance",
            "instances",
            "update",
        ],
    ),
    (
        "create_supply_net",
        "6.24",
        &["domain", "reuse", "resolve", "virtual", "tunneling"],
    ),
    (
        "create_supply_port",
        "6.25",
        &["domain", "direction", "virtual"],
    ),
    (
        "connect_supply_net",
        "6.14",
        &["elements", "ports", "pg_type", "vct", "cells", "domain"],
    ),
    (
        "create_logic_net",
        "6.18",
        &[],
    ),
    (
        "create_logic_port",
        "6.19",
        &["direction"],
    ),
    (
        "connect_logic_net",
        "6.13",
        &["ports", "reconnect"],
    ),
    (
        "set_simstate_behavior",
        "6.52",
        &["lib", "models", "elements", "exclude_elements"],
    ),
    (
        "set_partial_on_translation",
        "6.46",
        &[],
    ),
    (
        "load_upf",
        "6.32",
        &["scope", "hide_globals", "parameters"],
    ),
    (
        "set_design_top",
        "6.41",
        &[],
    ),
    (
        "set_port_attributes",
        "6.47",
        &[
            "model",
            "elements",
            "exclude_elements",
            "ports",
            "exclude_ports",
            "applies_to",
            "attribute",
            "clamp_value",
            "async_clamp_value",
            "driver_supply",
            "receiver_supply",
            "literal_supply",
            "pg_type",
            "related_power_port",
            "related_ground_port",
            "related_bias_ports",
            "feedthrough",
            "unconnected",
            "is_analog",
            "is_isolated",
            "sink_off_clamp",
            "source_off_clamp",
        ],
    ),
    (
        "set_scope",
        "6.51",
        &[],
    ),
    (
        "query_upf",
        "6.48",
        &["object_type", "transitive", "non_leaf", "leaf_only", "regexp", "exact", "ignore_case"],
    ),
    ("upf_query_object_type", "A.12.1", &[]),
    ("upf_query_object_pathname", "A.12.1", &[]),
    ("upf_query_object_properties", "A.12.1", &[]),
    (
        "upf_version",
        "6.54",
        &[],
    ),
    (
        "set_retention",
        "6.49",
        &[
            "domain",
            "elements",
            "exclude_elements",
            "applies_to",
            "retention_supply",
            "no_retention",
            "save_signal",
            "restore_signal",
            "save_condition",
            "restore_condition",
            "retention_condition",
            "save_event_condition",
            "restore_event_condition",
            "powerdown_period_condition",
            "restore_period_condition",
            "async_set_reset_effect",
            "use_retention_as_primary",
            "parameters",
            "instance",
            "update",
            "retention_power_net",
            "retention_ground_net",
        ],
    ),
    (
        "set_isolation_control",
        "6.44",
        &["domain", "isolation_signal", "isolation_sense", "location"],
    ),
    (
        "set_isolation",
        "6.44",
        &[
            "domain",
            "elements",
            "exclude_elements",
            "source",
            "sink",
            "diff_supply_only",
            "use_equivalence",
            "applies_to",
            "applies_to_boundary",
            "applies_to_clamp",
            "applies_to_sink_off_clamp",
            "applies_to_source_off_clamp",
            "no_isolation",
            "force_isolation",
            "location",
            "clamp_value",
            "isolation_signal",
            "isolation_sense",
            "isolation_supply",
            "name_prefix",
            "name_suffix",
            "instance",
            "update",
            "async_set_reset",
            "async_clamp_value",
        ],
    ),
    (
        "set_retention_elements",
        "6.54",
        &["elements", "applies_to", "exclude_elements", "retention_purpose", "transitive"],
    ),
    (
        "set_retention_control",
        "6.49",
        &[
            "domain",
            "elements",
            "exclude_elements",
            "save_signal",
            "restore_signal",
            "save_condition",
            "restore_condition",
            "retention_condition",
        ],
    ),
    (
        "set_level_shifter",
        "6.45",
        &[
            "domain",
            "elements",
            "exclude_elements",
            "source",
            "sink",
            "use_equivalence",
            "applies_to",
            "applies_to_boundary",
            "rule",
            "threshold",
            "no_shift",
            "force_shift",
            "location",
            "input_supply",
            "output_supply",
            "internal_supply",
            "name_prefix",
            "name_suffix",
            "instance",
            "update",
        ],
    ),
    (
        "set_repeater",
        "6.48",
        &["domain", "elements", "exclude_elements", "source", "sink", "use_equivalence", "use_functional_equivalence", "applies_to", "applies_to_boundary", "repeater_supply", "repeater_supply_set", "name_prefix", "name_suffix", "instance", "update"],
    ),
    ("map_power_switch", "6.34", &["lib_cells", "port_map"]),
    ("map_power_switch_cell", "6.34", &["domain", "lib_cells", "port_map"]),
    ("map_repeater_cell", "6.35", &["domain", "elements", "exclude_elements", "lib_cells"]),
    ("map_retention_cell", "6.36", &["domain", "elements", "exclude_elements", "lib_cells", "lib_cell_type", "lib_model_name", "port_map"]),
    ("map_isolation_cell", "6.30", &["domain", "lib_cells", "port_map"]),
    ("map_level_shifter_cell", "6.31", &["domain", "lib_cells", "port_map"]),
    ("use_interface_cell", "6.59", &["strategy", "domain", "lib_cells", "port_map", "elements", "exclude_elements", "applies_to_clamp", "update_any", "force_function", "inverter_supply_set"]),
    ("define_always_on_cell", "7.2", &["cells", "power", "ground", "power_switchable", "ground_switchable", "isolated_pins", "enable"]),
    ("define_diode_clamp", "7.3", &["cells", "data_pins", "type", "power", "ground"]),
    ("define_isolation_cell", "7.4", &["cells", "power", "ground", "enable", "clamp_cell", "pin_groups", "no_enable", "always_on_pins", "aux_enables", "power_switchable", "ground_switchable", "valid_location", "non_dedicated"]),
    ("define_level_shifter_cell", "7.5", &["cells", "input_voltage_range", "output_voltage_range", "ground_input_voltage_range", "ground_output_voltage_range", "direction", "input_power_pin", "output_power_pin", "input_ground_pin", "output_ground_pin", "ground", "power", "enable", "pin_groups", "valid_location", "bypass_enable", "multi_stage"]),
    ("define_power_switch_cell", "7.6", &["cells", "type", "stage_1_enable", "stage_1_output", "stage_2_enable", "stage_2_output", "power_switchable", "power", "ground_switchable", "ground", "always_on_pins", "gate_bias_pin"]),
    ("define_retention_cell", "7.7", &["cells", "power", "ground", "cell_type", "always_on_pins", "restore_function", "save_function", "restore_check", "save_check", "retention_check", "hold_check", "always_on_components", "power_switchable", "ground_switchable"]),
];

/// Options published inside an `add_power_state -state {...}` block
/// (IEEE 1801 §6.5.1). These are state options, not command options, so they
/// are checked against this set rather than the command's top-level option set.
const STATE_OPTIONS: &[&str] = &[
    "logic_expr",
    "supply_expr",
    "power_expr",
    "simstate",
    "legal",
    "illegal",
];

/// Report every option that no IEEE 1801 revision lists for this command,
/// plus any revision-dependent spelling, deprecation or legacy status.
fn option_warnings(
    command: &str,
    name: &str,
    args: &Args,
    words: &[String],
    version: Option<StdVersion>,
) -> Vec<String> {
    let Some((_, clause, known)) = LRM_OPTIONS.iter().find(|(c, _, _)| *c == command) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for option in args.opts.keys().chain(args.flags.iter()) {
        let rule = version_of_option(command, option);
        if !known.contains(&option.as_str()) && rule.is_none() {
            out.push(format!(
                "'{command}' {name}: -{option} is not an option of the command in IEEE 1801-2015 (§{clause})"
            ));
            continue;
        }
        if let (Some(version), Some(rule)) = (version, rule) {
            let in_range = version >= rule.first && rule.last.is_none_or(|last| version <= last);
            if rule.status == OptionStatus::Current && !in_range {
                out.push(format!(
                    "'{command}' {name}: option -{option} is not part of {}; it is {}",
                    version.revision(),
                    rule.note
                ));
            } else if rule.status != OptionStatus::Current && in_range {
                let status = if rule.status == OptionStatus::Deprecated {
                    "deprecated"
                } else {
                    "legacy"
                };
                out.push(format!(
                    "'{command}' {name}: option -{option} is {status} in {}; {}",
                    version.revision(),
                    rule.note
                ));
            }
        }
    }
    // `add_power_state` keeps `-power_expr` and several selectors inside
    // `-state {...}` blocks, so check nested option words as well.
    if command == "add_power_state" {
        let mut seen = HashSet::<String>::new();
        let nested = words
            .iter()
            .flat_map(|w| split_block(w))
            .flat_map(|w| split_block(w.trim_matches(|c| c == '{' || c == '}')));
        for word in nested.filter(|w| w.starts_with('-')) {
            let option = &word[1..];
            if args.opts.contains_key(option) || args.flags.iter().any(|f| f == option) {
                continue;
            }
            if !seen.insert(option.to_owned()) {
                continue;
            }
            let rule = version_of_option(command, option);
            if !STATE_OPTIONS.contains(&option) && rule.is_none() {
                out.push(format!(
                    "'{command}' {name}: -{option} is not an option of a -state block in IEEE 1801-2015 (§{clause})"
                ));
                continue;
            }
            if let (Some(version), Some(rule)) = (version, rule)
                && rule.status == OptionStatus::Current
                && (version < rule.first || rule.last.is_none_or(|last| version > last))
            {
                out.push(format!(
                    "'{command}' {name}: option -{option} is not part of {}; it is {}",
                    version.revision(),
                    rule.note
                ));
            }
        }
    }
    if let Some(version) = version
        && command == "set_level_shifter"
        && let Some(location) = args.opts.get("location")
    {
        let allowed = if version >= V3_0 {
            LEVEL_SHIFTER_LOCATION_3_0
        } else {
            LEVEL_SHIFTER_LOCATION_2_1
        };
        if !allowed.contains(&location.as_str()) {
            out.push(format!(
                "'{command}' {name}: -location {location} is not part of {}; allowed: {}",
                version.revision(),
                allowed.join("|")
            ));
        }
    }
    // IEEE 1801-2024 §6.48/§6.53: command refinement with -update is limited
    // to the options that may be added incrementally; the required -domain
    // selector and the additive -elements/-exclude_elements remain valid.
    if let Some(version) = version
        && version >= V4_0
        && args.flags.iter().any(|flag| flag == "update")
    {
        let allowed: Option<&[&str]> = match command {
            // IEEE 1801-2024 §4.9.1: `set_isolation -update` is limited to
            // -elements, -location, -isolation_supply, -instance and
            // -force_isolation (plus the mandatory -domain selector).
            "set_isolation" => Some(&[
                "domain",
                "elements",
                "location",
                "isolation_supply",
                "instance",
                "force_isolation",
            ]),
            "set_retention" => Some(&["domain", "instance", "retention_supply"]),
            _ => None,
        };
        if let Some(allowed) = allowed {
            let mut rejected: Vec<&str> = args
                .opts
                .keys()
                .map(String::as_str)
                .chain(args.flags.iter().map(String::as_str))
                .filter(|option| *option != "update" && !allowed.contains(option))
                .collect();
            rejected.sort_unstable();
            rejected.dedup();
            for option in rejected {
                out.push(format!(
                    "'{command}' {name}: option -{option} cannot be combined with -update in IEEE 1801-2024 (UPF 4.0); allowed: -{}",
                    allowed.join(", -")
                ));
            }
        }
    }
    out
}

/// Select the option spelling valid for `version` from a rename pair whose
/// `new` spelling replaced `old` in `cutoff`. An undeclared revision accepts
/// both spellings, preferring `new` (the 1801-2015 baseline of this subset).
fn option_spelling<'a>(
    args: &'a Args,
    version: Option<StdVersion>,
    old: &str,
    new: &str,
    cutoff: StdVersion,
) -> Option<&'a str> {
    let raw = match version {
        Some(v) if v < cutoff => args.opts.get(old),
        Some(_) => args.opts.get(new),
        None => args.opts.get(new).or_else(|| args.opts.get(old)),
    }?;
    Some(raw.as_str())
}

/// Commands superseded or marked legacy in a given revision (Annex D).
const COMMAND_STATUS: &[(&str, StdVersion, &str)] = &[
    ("set_isolation_control", V2_1, "merged into set_isolation in IEEE 1801-2013 (UPF 2.1)"),
    ("set_retention_control", V2_1, "merged into set_retention in IEEE 1801-2013 (UPF 2.1)"),
    ("describe_state_transition", V3_0, "deprecated by add_state_transition in IEEE 1801-2015 (UPF 3.0)"),
    ("add_port_state", V4_0, "legacy in IEEE 1801-2024 (UPF 4.0), Annex D.2.3.2"),
    ("add_pst_state", V4_0, "legacy in IEEE 1801-2024 (UPF 4.0), Annex D.2.3.3"),
    ("create_pst", V4_0, "legacy in IEEE 1801-2024 (UPF 4.0), Annex D.2.3.7"),
    ("set_domain_supply_net", V4_0, "legacy in IEEE 1801-2024 (UPF 4.0), Annex D.2.3.12"),
];

fn command_status_warnings(command: &str, name: &str, version: StdVersion) -> Vec<String> {
    COMMAND_STATUS
        .iter()
        .filter(|(c, first, _)| *c == command && version >= *first)
        .map(|(_, _, note)| format!("'{command}' {name}: {note}"))
        .collect()
}

/// Options the syntax lists but this subset does not act on. They are accepted
/// (a full-flow file must still load) and reported once as having no effect,
/// so a reader is never left believing they were applied.
const UNMODELLED_OPTIONS: &[(&str, &[&str])] = &[
    (
        // IEEE 1801 §6.22: the subset resolves switch supply contributions,
        // switch acknowledgements, the `-switch_type` rules and keeps
        // `-instances` as the description of a fine-grain switch, but does not
        // model explicit supply-set references or command refinement.
        "create_power_switch",
        &["supply_set", "update"],
    ),
    (
        // IEEE 1801 §6.24/§6.20/§6.25: these are published options that this
        // four-state simulation subset does not act on. Report them rather
        // than accepting them as if they had been applied.
        "create_supply_net",
        &["resolve", "reuse", "virtual", "tunneling"],
    ),
    (
        "create_supply_port",
        &["virtual"],
    ),
    (
        "create_supply_set",
        &["virtual"],
    ),
    (
        "create_power_domain",
        &[
            "atomic",
            "available_supplies",
            "boundary_supplies",
            "define_func_type",
            "subdomains",
        ],
    ),
    (
        "connect_supply_net",
        &["vcm", "pg_type", "cells", "elements", "domain"],
    ),
    (
        "load_upf",
        &["implementation"],
    ),
    (
        "set_level_shifter",
        &[
            "source",
            "sink",
            "use_equivalence",
            "use_functional_equivalence",
            "rule",
            "threshold",
            "no_shift",
            "force_shift",
            "name_prefix",
            "name_suffix",
            "instance",
            "update",
        ],
    ),
    (
        "set_isolation",
        &[
            "source",
            "sink",
            "diff_supply_only",
            "use_equivalence",
            "use_functional_equivalence",
            "applies_to_clamp",
            "applies_to_sink_off_clamp",
            "applies_to_source_off_clamp",
            "force_isolation",
            "name_prefix",
            "name_suffix",
            "instance",
        ],
    ),
    (
        "set_retention_elements",
        &["exclude_elements", "retention_purpose", "transitive"],
    ),
    (
        "use_interface_cell",
        &["elements", "exclude_elements", "applies_to_clamp", "update_any", "force_function", "inverter_supply_set"],
    ),
    (
        "set_retention",
        &[
            "use_retention_as_primary",
            "parameters",
            "instance",
            // IEEE 1801-2024 §6.53: targets are published options this
            // four-state subset does not model.
            "applies_to",
        ],
    ),
];

fn unmodelled_option_warnings(command: &str, name: &str, args: &Args) -> Vec<String> {
    let Some((_, options)) = UNMODELLED_OPTIONS.iter().find(|(c, _)| *c == command) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for option in args.opts.keys().chain(args.flags.iter()) {
        if !options.contains(&option.as_str()) {
            continue;
        }
        out.push(format!(
            "'{command}' {name}: -{option} is parsed but has no effect in this subset"
        ));
    }
    out
}

/// `-location` values of `set_level_shifter`: UPF 2.1 accepts
/// `automatic|fanout|fanin|sibling`, UPF 3.0 narrows the list to
/// `self|other|parent|fanout` (1801-2013 vs 1801-2015 syntax tables).
const LEVEL_SHIFTER_LOCATION_2_1: &[&str] = &["self", "other", "parent", "automatic", "fanout", "fanin", "sibling"];
const LEVEL_SHIFTER_LOCATION_3_0: &[&str] = &["self", "other", "parent", "fanout"];

/// Options whose values, not only their names, are revision dependent.
fn version_of_option(command: &str, option: &str) -> Option<&'static VersionedOption> {
    VERSIONED_OPTIONS
        .iter()
        .find(|rule| rule.command == command && rule.option == option)
}

#[derive(Default, Debug)]
struct Model {
    design_top: Option<String>,
    scope: String,
    /// Instance path of the current design top relative to the original
    /// design top (non-empty only while a `load_upf -scope` file is parsed,
    /// IEEE 1801 §6.32).
    design_top_prefix: String,
    domains: Vec<Domain>,
    supply_sets: HashMap<String, SupplySet>,
    nets: Vec<String>,
    ports: Vec<(String, String)>,
    low_supply_connections: std::collections::BTreeMap<String, String>,
    high_supply_connections: std::collections::BTreeMap<String, String>,
    logic_connections: std::collections::BTreeMap<String, String>,
    /// IEEE 1801 §6.18 `create_logic_net` / `create_logic_port`: declared
    /// connection points that model interconnect, not a runtime effect.
    logic_nets: Vec<String>,
    logic_ports: Vec<(String, Option<String>)>,
    /// IEEE 1801 §6.54 `upf_version` and §6.52 `set_simstate_behavior`:
    /// validated metadata.
    upf_version: Option<String>,
    /// The same value as a comparable revision, used to gate revision
    /// dependent options and semantics.
    std_version: Option<StdVersion>,
    /// IEEE 1801 §6.5: the power states of every object `add_power_state`
    /// names, in declaration order. Supply sets and power domains share the
    /// list because the command allows both and only the legal options differ.
    state_objects: Vec<PowerStateObj>,
    /// IEEE 1801-2015 §6.22: groups whose states describe legal combinations
    /// of power states of other objects.
    state_groups: Vec<String>,
    /// IEEE 1801-2015 §6.7 and legacy §6.24: legal/illegal state transitions.
    state_transitions: Vec<StateTransitionSet>,
    simstate_behaviors: Vec<SimstateBehavior>,
    /// IEEE 1801 §6.54: named lists usable from retention element selectors.
    retention_element_lists: HashMap<String, Vec<String>>,
    /// Values returned by Tcl information-model query commands.
    query_results: Vec<String>,
    partial_on_translation: Option<bool>,
    switches: Vec<Switch>,
    isolations: Vec<Isolation>,
    retentions: Vec<Retention>,
    level_shifters: Vec<LevelShifter>,
    repeaters: Vec<Repeater>,
    pmu_cells: Vec<PmuCellDefinition>,
    cell_mappings: Vec<CellMapping>,
    port_states: Vec<(String, Vec<(String, String)>)>,
    /// IEEE 1801-2015 §6.8: supply-object states. Separate from port states
    /// because this command additionally permits `{PARTIAL_ON voltage}`.
    supply_states: Vec<(String, Vec<(String, String)>)>,
    psts: Vec<Pst>,
    associations: Vec<Association>,
    /// IEEE 1801 §6.10: groups of supply sets (or handles) associated by
    /// `associate_supply_set`; their corresponding functions are equivalent.
    supply_associations: Vec<Vec<String>>,
    /// IEEE 1801 §6.45/§6.51: `UPF_clamp_value` and `UPF_async_clamp_value`
    /// attributes declared by `set_port_attributes`, keyed by scoped port.
    /// A vector preserves declaration order for deterministic precedence.
    port_clamp_attributes: Vec<(String, (Option<String>, Option<String>))>,
    /// IEEE 1801 §6.35: `load_upf -scope` paths, checked against the HDL
    /// hierarchy during elaboration because the UPF parser has no AST.
    load_scopes: Vec<(String, String)>,
    warnings: Vec<String>,
}

impl Model {
    /// Resolve a name written in a UPF command. A simple or scope-relative
    /// name is rooted in the current scope; a name with a leading `/` is
    /// design-relative, i.e. rooted in the design top instance regardless of
    /// the current scope (IEEE 1801 §5.3.3.3).
    fn scoped(&self, name: &str) -> String {
        if name == "." {
            return self.scope.clone();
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
        if self.scope.is_empty() {
            name.to_string()
        } else {
            format!("{}/{}", self.scope, name)
        }
    }

    fn enclosing_domain(&self, instance: &str) -> Option<&Domain> {
        let parent = instance.rsplit_once('/').map_or("", |(p, _)| p);
        let contains = |root: &String| parent == root || hierarchical_descendant(parent, root);
        self.domains.iter()
            .filter(|d| !d.exclude_elements.iter().any(contains))
            .filter_map(|d| d.elements.iter().filter(|e| contains(e))
                .map(String::len).max().map(|depth| (depth, d)))
            .max_by_key(|(depth, _)| *depth)
            .map(|(_, domain)| domain)
    }

    fn domain_named(&self, name: &str, scope: Option<&str>) -> Option<&Domain> {
        resolve_upf_name(name, scope, self.domains.iter().map(|d| (d.name.as_str(), d)))
    }

    fn supply_set_named(&self, name: &str, scope: Option<&str>) -> Option<(&str, &SupplySet)> {
        resolve_upf_name(name, scope, self.supply_sets.iter().map(|(key, set)| {
            (key.as_str(), (key.as_str(), set))
        }))
    }

    /// Resolve a supply-set reference or an implicit primary handle (§6.10).
    fn resolve_supply_set(&self, reference: &str) -> Option<String> {
        self.resolve_supply_set_in(reference, Some(self.scope.as_str()))
    }

    fn resolve_supply_set_in(&self, reference: &str, scope: Option<&str>) -> Option<String> {
        let reference = if reference.starts_with('/') {
            self.scoped(reference)
        } else {
            reference.to_string()
        };
        if let Some((name, _)) = self.supply_set_named(&reference, scope) {
            return Some(name.to_string());
        }
        let (owner, slot) = reference.rsplit_once('.')?;
        let domain = self.domain_named(owner, scope)?;
        if slot == "primary" {
            return domain.primary_supply_set.clone().or_else(|| Some(format!("{}.primary", domain.name)));
        }
        self.associations.iter()
            .find(|association| association.object == domain.name && association.slot == slot)
            .map(|association| association.supply_set.clone())
    }

    /// Explicit or implicit supply-set rails.
    fn supply_set_rail(&self, key: &str, power: bool) -> Option<String> {
        let key = self.rail_source(key).ok()?;
        if let Some((_, set)) = self.supply_set_named(key, None) {
            return if power { set.power.clone() } else { set.ground.clone() };
        }
        let (owner, slot) = key.rsplit_once('.')?;
        let domain = self.domain_named(owner, None)?;
        if slot == "primary" {
            let rail = if power { domain.power.clone() } else { domain.ground.clone() };
            if rail.is_some() {
                return rail;
            }
            return self
                .resolve_supply_set_in(&format!("{}.primary", domain.name), None)
                .and_then(|set| self.supply_set_named(&set, None))
                .map(|(_, set)| if power { set.power.clone() } else { set.ground.clone() })
                .unwrap_or(None);
        }
        None
    }

    /// Resolve one function (`power`, `ground` or a bias role) of an explicit
    /// supply set or implicit domain primary handle to its supply net.
    fn supply_set_function(&self, key: &str, function: &str) -> Option<String> {
        let key = self.rail_source(key).ok()?;
        if let Some((_, set)) = self.supply_set_named(key, None) {
            return set.function(function).cloned();
        }
        let (owner, slot) = key.rsplit_once('.')?;
        self.domain_named(owner, None)?;
        if slot == "primary" {
            return match function {
                "power" => self.supply_set_rail(key, true),
                "ground" => self.supply_set_rail(key, false),
                _ => None,
            };
        }
        None
    }

    // Follow domain handles iteratively. A bare handle refers to itself
    // until bound to a supply set. Longer cycles are invalid.
    fn rail_source<'a>(&'a self, mut key: &'a str) -> Result<&'a str, &'a str> {
        let mut seen = HashSet::new();
        while self.supply_set_named(key, None).is_none() {
            let Some((owner, slot)) = key.rsplit_once('.') else { break };
            let Some(domain) = self.domain_named(owner, None) else { break };
            if slot == "primary" { break; }
            let Some(link) = self.associations.iter()
                .find(|a| a.object == domain.name && a.slot == slot) else { break };
            if link.supply_set == key { break; }
            if !seen.insert(key) {
                return Err(key);
            }
            key = &link.supply_set;
        }
        Ok(key)
    }

    /// Validate references that the subset can check without a full power-state
    /// solver: PST supplies and declared port states, and supply-set references
    /// used by domains, isolation and retention strategies.
    fn validate(&mut self) {
        fn base(name: &str) -> &str {
            name.rsplit_once('/').map(|(_, n)| n).unwrap_or(name)
        }
        fn same_name(a: &str, b: &str) -> bool {
            a == b || base(a) == base(b)
        }
        // IEEE 1801 §6.10: a supply-set handle such as `<domain>.primary`
        // resolves to the domain's primary supply set, implicitly created with
        // the domain (and populated by `set_domain_supply_net` or
        // `associate_supply_set`).
        fn set_known(model: &Model, key: &str) -> bool {
            key.is_empty()
                || model.supply_sets.keys().any(|k| same_name(k, key))
                || model.resolve_supply_set(key).is_some()
        }

        let mut known_supplies: Vec<String> = self.nets.clone();
        for (supply, _) in &self.port_states {
            known_supplies.push(supply.clone());
        }
        for (supply, _) in &self.supply_states {
            known_supplies.push(supply.clone());
        }
        for sw in &self.switches {
            for (port, net) in &sw.inputs {
                known_supplies.push(format!("{}/{}", sw.name, port));
                if !net.is_empty() {
                    known_supplies.push(net.clone());
                }
            }
            known_supplies.push(format!("{}/{}", sw.name, sw.output.0));
            if !sw.output.1.is_empty() {
                known_supplies.push(sw.output.1.clone());
            }
        }

        let supply_known =
            |supply: &str| supply.is_empty() || known_supplies.iter().any(|k| same_name(k, supply));
        let port_state_known = |supply: &str, state: &str| {
            // IEEE 1801 §6.6: `*` is a don't-care port state in add_pst_state.
            state == "*"
                || state.eq_ignore_ascii_case("off")
                || self.port_states.iter().any(|(s, states)| {
                    same_name(s, supply) && states.iter().any(|(name, _)| name == state)
                })
                || self.supply_states.iter().any(|(s, states)| {
                    same_name(s, supply) && states.iter().any(|(name, _)| name == state)
                })
        };

        for pst in &self.psts {
            for supply in &pst.supplies {
                if !supply_known(supply) {
                    self.warnings.push(format!(
                        "PST '{}': undeclared supply '{}'",
                        pst.name, supply
                    ));
                }
            }

            let mut seen_states = HashSet::new();
            for (state_name, entries) in &pst.states {
                if !seen_states.insert(state_name.clone()) {
                    self.warnings.push(format!(
                        "PST '{}': duplicate state '{}'",
                        pst.name, state_name
                    ));
                }
                if entries.len() != pst.supplies.len() {
                    self.warnings.push(format!(
                        "PST '{}': state '{}' has {} supply entr{} for {} supplies",
                        pst.name,
                        state_name,
                        entries.len(),
                        if entries.len() == 1 { "y" } else { "ies" },
                        pst.supplies.len()
                    ));
                }
                for (index, token) in entries.iter().enumerate() {
                    if let Some(supply) = pst.supplies.get(index)
                        && !port_state_known(supply, token)
                    {
                        self.warnings.push(format!(
                            "PST '{}': state '{}' on supply '{}' has undeclared port state '{}'",
                            pst.name, state_name, supply, token
                        ));
                    }
                }
            }
        }

        for domain in &self.domains {
            if let Some(set) = &domain.primary_supply_set
                && !set_known(self, set)
            {
                self.warnings.push(format!(
                    "supply set '{}' referenced by domain '{}' is not created",
                    set, domain.name
                ));
            }
        }
        for assoc in &self.associations {
            if let Err(key) = self.rail_source(&assoc.supply_set) {
                self.warnings.push(format!("cyclic supply handle reference at '{key}'"));
                continue;
            }
            if !set_known(self, &assoc.supply_set) {
                self.warnings.push(format!(
                    "supply set '{}' referenced by associate_supply_set is not created",
                    assoc.supply_set
                ));
            }
            let object_known = self
                .domains
                .iter()
                .any(|d| same_name(&d.name, &assoc.object))
                || self
                    .isolations
                    .iter()
                    .any(|i| same_name(&i.name, &assoc.object))
                || self
                    .retentions
                    .iter()
                    .any(|r| same_name(&r.name, &assoc.object))
                || self
                    .level_shifters
                    .iter()
                    .any(|l| same_name(&l.name, &assoc.object));
            if !object_known {
                self.warnings.push(format!(
                    "associate_supply_set: unknown supply-intent object '{}' in handle '{}.{}'",
                    assoc.object, assoc.object, assoc.slot
                ));
            }
        }
        for isolation in &self.isolations {
            for requirement in &isolation.requirements {
                if let Some(set) = &requirement.supply_set
                    && !set_known(self, set)
                {
                    self.warnings.push(format!(
                        "supply set '{}' referenced by isolation strategy '{}' is not created",
                        set, isolation.name
                    ));
                }
            }
        }
        for repeater in &self.repeaters {
            if !set_known(self, &repeater.supply_set) {
                self.warnings.push(format!(
                    "supply set '{}' referenced by repeater strategy '{}' is not created",
                    repeater.supply_set, repeater.name
                ));
            }
        }
        for retention in &self.retentions {
            if let Some(set) = &retention.supply_set
                && !set_known(self, set)
            {
                self.warnings.push(format!(
                    "supply set '{}' referenced by retention strategy '{}' is not created",
                    set, retention.name
                ));
            }
            // IEEE 1801 §6.49/§6.50: -domain names an existing power domain.
            if !retention.domain.is_empty()
                && !self.domains.iter().any(|d| same_name(&d.name, &retention.domain))
            {
                self.warnings.push(format!(
                    "set_retention '{}': unknown power domain '{}'",
                    retention.name, retention.domain
                ));
            }
        }
        // IEEE 1801 §6.4 `add_port_state`: each supply port state must be a
        // distinct name mapped to a nominal voltage, a `min max` pair or a
        // `min nom max` triplet.
        for (supply, states) in &self.port_states {
            let mut seen = HashSet::new();
            for (state, value) in states {
                if state.is_empty() {
                    self.warnings.push(format!(
                        "add_port_state '{}': state without a name ignored",
                        supply
                    ));
                    continue;
                }
                if !seen.insert(state.clone()) {
                    self.warnings.push(format!(
                        "add_port_state '{}': duplicate state '{}'",
                        supply, state
                    ));
                }
                // IEEE 1801 §6.4: `off` is a legal symbolic voltage for a
                // port state (the PST evaluator maps it to 0 V). It is not a
                // numeric literal, so exempt it from the numeric check.
                if value.trim().eq_ignore_ascii_case("off") {
                    continue;
                }
                let numbers: Option<Vec<f64>> = value
                    .split_whitespace()
                    .map(|token| token.parse::<f64>())
                    .collect::<Result<Vec<_>, _>>()
                    .ok()
                    .filter(|nums| nums.iter().all(|v| v.is_finite()));
                let Some(numbers) = numbers else {
                    self.warnings.push(format!(
                        "add_port_state '{}': state '{}' has non-numeric voltage '{}'",
                        supply, state, value
                    ));
                    continue;
                };
                match numbers.as_slice() {
                    [_] => {}
                    [min, max] if min <= max => {}
                    [min, nom, max] if min <= nom && nom <= max => {}
                    [_, _, _] | [_, _] => {
                        self.warnings.push(format!(
                            "add_port_state '{}': state '{}' has an invalid voltage range '{}' (min, nominal and max must be ordered)",
                            supply, state, value
                        ));
                    }
                    _ => {
                        self.warnings.push(format!(
                            "add_port_state '{}': state '{}' has invalid voltage '{}' (expected one, two or three values)",
                            supply, state, value
                        ));
                    }
                }
            }
        }
        // IEEE 1801-2015 §6.8 `add_supply_state`: values are OFF, a nominal
        // voltage, or any supply net state (FULL_ON, PARTIAL_ON, OFF,
        // UNDETERMINED) together with a nominal voltage.
        for (supply, states) in &self.supply_states {
            let mut seen = HashSet::new();
            for (state, value) in states {
                if state.is_empty() {
                    self.warnings.push(format!(
                        "add_supply_state '{supply}': state without a name ignored"
                    ));
                    continue;
                }
                if !seen.insert(state.clone()) {
                    self.warnings.push(format!(
                        "add_supply_state '{supply}': duplicate state '{state}'"
                    ));
                }
                let valid = value.eq_ignore_ascii_case("off")
                    || value.parse::<f64>().is_ok_and(|v: f64| v.is_finite())
                    || value.split_once('@').is_some_and(|(kind, voltage)| {
                        matches!(
                            kind.to_ascii_uppercase().as_str(),
                            "FULL_ON" | "PARTIAL_ON" | "OFF" | "UNDETERMINED"
                        ) && voltage.parse::<f64>().is_ok_and(|v: f64| v.is_finite())
                    });
                if !valid {
                    self.warnings.push(format!(
                        "add_supply_state '{supply}': state '{state}' has invalid net state or voltage '{value}'"
                    ));
                }
            }
        }
        // IEEE 1801 §6.7: expand empty from/to lists after all power states
        // are known, reject self-transitions, and diagnose references to states
        // that the selected object does not declare.
        let state_names: HashMap<String, Vec<String>> = self
            .state_objects
            .iter()
            .map(|object| {
                let mut names = object
                    .states
                    .iter()
                    .filter(|(_, decl)| !decl.illegal)
                    .map(|(name, _)| name.clone())
                    .collect::<Vec<_>>();
                if object.kind == StateKind::SupplySet && !names.iter().any(|n| n == "OFF") {
                    names.push("OFF".to_string());
                }
                (object.object.clone(), names)
            })
            .collect();
        for set in &mut self.state_transitions {
            let Some(legal_names) = state_names.get(&set.object) else {
                self.warnings.push(format!(
                    "state transitions '{}': object has no declared power states",
                    set.object
                ));
                continue;
            };
            for transition in &mut set.transitions {
                let mut expanded = Vec::new();
                for (from, to) in std::mem::take(&mut transition.pairs) {
                    let from_list = if from.is_empty() {
                        legal_names.clone()
                    } else {
                        vec![from]
                    };
                    let to_list = if to.is_empty() {
                        legal_names.clone()
                    } else {
                        vec![to]
                    };
                    for from in from_list {
                        for to in &to_list {
                            if !legal_names.contains(&from) || !legal_names.contains(to) {
                                self.warnings.push(format!(
                                    "state transition '{}' on '{}': unknown state in pair {{{} {}}}",
                                    transition.name, set.object, from, to
                                ));
                                continue;
                            }
                            if from == *to {
                                self.warnings.push(format!(
                                    "state transition '{}' on '{}': self-transition '{{{} {}}}' cannot be detected and is not allowed",
                                    transition.name, set.object, from, to
                                ));
                                continue;
                            }
                            expanded.push((from.clone(), to.clone()));
                        }
                    }
                }
                transition.pairs = expanded;
            }
        }
        // IEEE 1801 §6.14: `connect_supply_net` names a net that must have
        // been created. The net may be a declared supply net or a supply port
        // (a port is also a connection point), so accept either. Switch ports
        // are handled in generate() rather than declared here.
        for net in self
            .low_supply_connections
            .values()
            .chain(self.high_supply_connections.values())
        {
            if !self.nets.iter().any(|n| same_name(n, net))
                && !self.ports.iter().any(|(p, _)| same_name(p, net))
            {
                self.warnings.push(format!(
                    "connect_supply_net: supply net '{}' has not been created",
                    net
                ));
            }
        }
        // IEEE 1801 §6.18: `connect_logic_net` names declared logic ports and
        // one declared logic net.
        for (port, net) in &self.logic_connections {
            if !self.logic_ports.iter().any(|(p, _)| same_name(p, port)) {
                self.warnings.push(format!(
                    "connect_logic_net: port '{}' is not created",
                    port
                ));
            }
            if !self.logic_nets.iter().any(|n| same_name(n, net)) {
                self.warnings.push(format!(
                    "connect_logic_net: logic net '{}' is not created",
                    net
                ));
            }
        }
        // IEEE 1801 §6.45: a level shifter names an existing domain and its
        // input/output supplies when given.
        for shifter in &self.level_shifters {
            if !shifter.domain.is_empty()
                && !self.domains.iter().any(|d| same_name(&d.name, &shifter.domain))
            {
                self.warnings.push(format!(
                    "set_level_shifter '{}': unknown power domain '{}'",
                    shifter.name, shifter.domain
                ));
            }
            // IEEE 1801 §6.45: the rail options name supply sets, not nets.
            for (option, supply) in [
                ("-input_supply", &shifter.input_supply),
                ("-output_supply", &shifter.output_supply),
                ("-internal_supply", &shifter.internal_supply),
            ] {
                let Some(supply) = supply else { continue };
                let known = self.supply_sets.keys().any(|k| same_name(k, supply))
                    || supply_known(supply);
                if !known {
                    self.warnings.push(format!(
                        "set_level_shifter '{}': {option} '{}' is neither a supply set nor a supply net",
                        shifter.name, supply
                    ));
                }
            }
        }
        // IEEE 1801 §6.56: simstate behavior applies to models and instances,
        // not to a power domain. Keep the old -domain extension loadable while
        // diagnosing an unknown domain and enforcing the published behavior.
        for rule in &self.simstate_behaviors {
            if !matches!(
                rule.behavior.as_str(),
                "ENABLE" | "SIMSTATE_ONLY" | "PORT_CORR_ONLY" | "DISABLE"
            ) {
                self.warnings.push(format!(
                    "set_simstate_behavior '{}': expected ENABLE, SIMSTATE_ONLY, PORT_CORR_ONLY or DISABLE",
                    rule.behavior
                ));
            }
            if let Some(domain) = &rule.domain
                && !self.domains.iter().any(|d| same_name(&d.name, domain))
            {
                self.warnings.push(format!(
                    "set_simstate_behavior '{}': unknown power domain '{}'",
                    rule.behavior, domain
                ));
            }
            if !rule.exclude_elements.is_empty()
                && rule.models.is_empty()
                && rule.elements.is_empty()
                && rule.lib.is_none()
                && rule.domain.is_none()
            {
                self.warnings.push(format!(
                    "set_simstate_behavior '{}': -exclude_elements requires -models, -elements or -lib",
                    rule.behavior
                ));
            }
        }
        // IEEE 1801-2024 §6.23: `-switch_type` selects the switch model.
        // coarse_grain (the default) and both describe an abstract switch that
        // drives an output supply port, so that port is required; fine_grain
        // describes switches implemented in the HDL, so `-instances` is
        // required and an output supply port is ignored. The fine-grain rules
        // only exist once the revision defines the option (UPF 3.0 onward).
        let clause = switch_clause(self.std_version);
        // IEEE 1801-2015 (UPF 3.0) made -output_supply_port optional because a
        // fine-grain switch has none; IEEE 1801-2013 and IEEE 1801-2009 list it
        // as a required part of the syntax.
        let switch_type_defined = SwitchType::is_specified(self.std_version);
        for switch in &self.switches {
            let has_output = !switch.output.0.is_empty();
            match switch.switch_type {
                SwitchType::CoarseGrain | SwitchType::Both => {
                    if !has_output {
                        let message = if switch_type_defined {
                            format!(
                                "'create_power_switch' {}: -switch_type {} requires -output_supply_port (IEEE 1801 §{clause})",
                                switch.name,
                                if switch.switch_type == SwitchType::Both {
                                    "both"
                                } else {
                                    "coarse_grain"
                                }
                            )
                        } else {
                            format!(
                                "'create_power_switch' {}: -output_supply_port is required (IEEE 1801 §{clause})",
                                switch.name
                            )
                        };
                        self.warnings.push(message);
                    }
                }
                SwitchType::FineGrain => {
                    if switch.instances.is_empty() {
                        self.warnings.push(format!(
                            "'create_power_switch' {}: -switch_type fine_grain requires -instances (IEEE 1801 §{clause})",
                            switch.name
                        ));
                    }
                    if has_output {
                        self.warnings.push(format!(
                            "'create_power_switch' {}: -output_supply_port is ignored for -switch_type fine_grain (IEEE 1801 §{clause})",
                            switch.name
                        ));
                    }
                }
            }
        }
        // IEEE 1801 §6.23: the supply net named for an input or output port
        // of a power switch must already exist in the current scope.
        for switch in &self.switches {
            for (option, port, net) in switch
                .inputs
                .iter()
                .map(|(port, net)| ("-input_supply_port", port, net))
                .chain(std::iter::once((
                    "-output_supply_port",
                    &switch.output.0,
                    &switch.output.1,
                )))
            {
                if !net.is_empty()
                    && !self.nets.iter().any(|n| same_name(n, net))
                    && !self.ports.iter().any(|(p, _)| same_name(p, net))
                {
                    self.warnings.push(format!(
                        "create_power_switch '{}': {option} '{port}' net '{net}' has not been created (IEEE 1801 §6.23)",
                        switch.name
                    ));
                }
            }
        }
        // IEEE 1801 §6.54: `upf_version` is "<major>.<minor>" and the
        // standard defines only the values that map to a revision. A value
        // such as 9.9 is syntactically well-formed but undefined.
        if let Some(version) = &self.upf_version {
            let numeric = version
                .split('.')
                .all(|part| part.parse::<u32>().is_ok() && !part.is_empty());
            if !numeric || version.matches('.').count() != 1 {
                self.warnings.push(format!(
                    "upf_version: '{}' is not a <major>.<minor> version",
                    version
                ));
            } else if !matches!(
                version.as_str(),
                "1.0" | "2.0" | "2.1" | "3.0" | "3.1" | "4.0"
            ) {
                self.warnings.push(format!(
                    "upf_version: '{}' is not a defined IEEE 1801 revision (expected 1.0, 2.0, 2.1, 3.0, 3.1 or 4.0)",
                    version
                ));
            }
        }
        // IEEE 1801 §6.10: a supply set bound to a domain or strategy handle
        // has the predefined ON/OFF states and is addressable through that
        // handle by get_power_state()/set_power_state(). Append at the end so
        // existing state-object indices stay stable.
        let associated: Vec<String> = self
            .associations
            .iter()
            .filter(|assoc| assoc.slot != "primary")
            .filter_map(|assoc| {
                self.resolve_supply_set_in(&format!("{}.{}", assoc.object, assoc.slot), None)
            })
            .collect();
        for key in associated {
            if !self.state_objects.iter().any(|o| o.object == key) {
                self.state_objects.push(PowerStateObj {
                    kind: StateKind::SupplySet,
                    object: key,
                    states: Vec::new(),
                    complete: false,
                });
            }
        }
    }

    /// IEEE 1801 §6.20: `-domain` changes the declaration scope to the
    /// domain's scope. The domain name itself resolves in the caller's scope.
    fn supply_declaration_name(
        &self,
        name: &str,
        domain: Option<&str>,
    ) -> Result<String, String> {
        let Some(domain) = domain else {
            return Ok(self.scoped(name));
        };
        let key = self.scoped(domain);
        let scope = &self
            .domains
            .iter()
            .find(|d| d.name == key)
            .ok_or_else(|| format!("unknown power domain '{domain}'"))?
            .scope;
        if name.starts_with('/') {
            Ok(self.scoped(name))
        } else if scope.is_empty() {
            Ok(name.to_string())
        } else {
            Ok(format!("{scope}/{name}"))
        }
    }
}

/// IEEE 1801 §6.41/§6.44/§6.48: `-clamp_value`, `-isolation_signal`,
/// `-isolation_sense` and `-isolation_supply` are each a single value or a
/// list. When any is a list, all specified lists have the same length and
/// single values are broadcast to that length. Positional entries form the
/// isolation requirements in order; the right-most active one wins.
fn isolation_requirements(model: &mut Model, a: &Args, strat: &str) -> Vec<IsoRequirement> {
    let signals = list(a.opts.get("isolation_signal").map_or("", String::as_str));
    let senses = a
        .opts
        .get("isolation_sense")
        .map(|v| list(v))
        .unwrap_or_default();
    let clamps = a
        .opts
        .get("clamp_value")
        .map(|v| list(v))
        .unwrap_or_default();
    let supplies_given = option_spelling(
        a,
        model.std_version,
        "isolation_supply_set",
        "isolation_supply",
        V3_0,
    );
    let supply_list_given = supplies_given.is_some();
    let supplies = supplies_given.map(list).unwrap_or_default();

    let len = signals
        .len()
        .max(senses.len())
        .max(clamps.len())
        .max(supplies.len())
        .max(usize::from(supply_list_given));
    if len == 0 {
        return Vec::new();
    }
    // IEEE 1801-2009 §6.40: only the isolation supply, sense and clamp lists
    // may hold a single item that applies to every tuple; the isolation
    // signal list must match every multi-value list. IEEE 1801-2013 §6.44
    // relaxed this so a single value in any of the lists is broadcast.
    if model.std_version.is_some_and(|v| v < V2_1) && signals.len() == 1 && len > 1 {
        model.warnings.push(format!(
            "set_isolation '{strat}': -isolation_signal has 1 entry but the other positional lists have {len}; IEEE 1801-2009 (UPF 2.0) requires the isolation signal list to match every multi-value list"
        ));
    }
    let mut expand = |values: &[String], option: &str, default: &str| -> Vec<String> {
        if values.is_empty() {
            vec![default.to_string(); len]
        } else if values.len() == 1 {
            vec![values[0].clone(); len]
        } else if values.len() == len {
            values.to_vec()
        } else {
            model.warnings.push(format!(
                "set_isolation '{strat}': -{option} has {} entries but the positional lists have {len} (IEEE 1801 §6.44)",
                values.len()
            ));
            (0..len)
                .map(|i| values.get(i).cloned().unwrap_or_else(|| default.to_string()))
                .collect()
        }
    };
    let supply_option = match model.std_version {
        Some(v) if v < V3_0 => "isolation_supply_set",
        Some(_) => "isolation_supply",
        None if a.opts.contains_key("isolation_supply") => "isolation_supply",
        None => "isolation_supply_set",
    };
    let signals = expand(&signals, "isolation_signal", "");
    let senses = expand(&senses, "isolation_sense", "high");
    // An empty clamp means "-clamp_value was omitted"; IEEE 1801 §6.48 then
    // selects the UPF_clamp_value attribute at elaboration (or reports an
    // error when no attribute is defined).
    let clamps = expand(&clamps, "clamp_value", "");
    let supplies = expand(&supplies, supply_option, "");
    signals
        .into_iter()
        .zip(senses)
        .zip(clamps)
        .zip(supplies)
        .map(|(((signal, sense), clamp), supply)| {
            let sense = if sense.eq_ignore_ascii_case("low") {
                "low"
            } else {
                if !sense.eq_ignore_ascii_case("high") {
                    model.warnings.push(format!(
                        "set_isolation '{strat}': invalid -isolation_sense '{sense}' (expected high or low); treated as high"
                    ));
                }
                "high"
            };
            let supply_empty = supply_list_given && supply.is_empty();
            IsoRequirement {
                // IEEE 1801-2013 §6.47: UPF 2.1 attaches the control signal in
                // a separate `set_isolation_control`; an empty signal here is
                // filled by that command, or reported at elaboration.
                signal: if signal.is_empty() {
                    String::new()
                } else {
                    model.scoped(&signal)
                },
                sense: sense.to_string(),
                clamp,
                supply_set: (!supply.is_empty()).then(|| {
                    model
                        .resolve_supply_set(&supply)
                        .unwrap_or_else(|| model.scoped(&supply))
                }),
                supply_empty,
            }
        })
        .collect()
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
        // IEEE 1801-2024 §6.19/§6.20/§6.25/§6.26: these commands take an
        // identifier list, so `{A B}` (one braced word) or several words name
        // several objects. The Tcl reader hands a braced list over as one
        // word, so split every positional word through the list reader.
        let declared_names = || -> Vec<String> {
            a.positional
                .iter()
                .flat_map(|word| list(word))
                .filter(|n| !n.is_empty())
                .collect()
        };
        let lst = |k: &str| a.opts.get(k).map(|v| list(v)).unwrap_or_default();
        // Every option is checked once against the declared revision (and the
        // IEEE 1801-2015 baseline when no version is declared). Commands
        // superseded or marked legacy by the declared revision are reported
        // separately.
        for warning in option_warnings(cmd, &name, &a, &words, model.std_version) {
            model.warnings.push(warning);
        }
        if let Some(version) = model.std_version {
            for warning in command_status_warnings(cmd, &name, version) {
                model.warnings.push(warning);
            }
        }
        for warning in unmodelled_option_warnings(cmd, &name, &a) {
            model.warnings.push(warning);
        }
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
                // IEEE 1801 §6.35: `-parameters` supplies formal arguments as
                // `name value` items; the loaded file reads them through the
                // usual `$name` substitution. `-hide_globals` restores every
                // variable not listed in `-parameters` after the load.
                let load_params: Vec<(String, String)> = a
                    .opts
                    .get("parameters")
                    .map(|raw| {
                        list(raw)
                            .into_iter()
                            .filter_map(|item| {
                                let parts = split_block(&item);
                                let param = parts.first()?.clone();
                                (!param.is_empty()).then(|| {
                                    (
                                        param,
                                        parts.get(1).cloned().unwrap_or_default(),
                                    )
                                })
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                let hide_globals = a.flags.iter().any(|f| f == "hide_globals");
                let run = |model: &mut Model,
                           vars: &mut HashMap<String, String>|
                 -> Result<(), String> {
                    let before = vars.clone();
                    for (param, value) in &load_params {
                        vars.insert(param.clone(), value.clone());
                    }
                    let result = parse_upf_file(&full, model, vars, depth + 1);
                    if hide_globals {
                        let after = vars.clone();
                        *vars = before;
                        for (param, _) in &load_params {
                            if let Some(value) = after.get(param) {
                                vars.insert(param.clone(), value.clone());
                            }
                        }
                    }
                    result
                };
                // IEEE 1801 §6.32 applies the file once for every instance
                // and restores the caller's scope after each application.
                let scopes = a.opts.get("scope").map(|v| list(v));
                let saved_scope = model.scope.clone();
                let saved_top = model.design_top.clone();
                let saved_top_prefix = model.design_top_prefix.clone();
                if let Some(scopes) = scopes {
                    for scope in scopes {
                        model.scope = model.scoped(&scope);
                        model.design_top_prefix = model.scope.clone();
                        model.load_scopes.push((scope.clone(), model.scope.clone()));
                        let result = run(model, vars);
                        model.scope.clone_from(&saved_scope);
                        model.design_top_prefix.clone_from(&saved_top_prefix);
                        model.design_top.clone_from(&saved_top);
                        result?;
                    }
                } else {
                    let result = run(model, vars);
                    model.scope = saved_scope;
                    model.design_top_prefix = saved_top_prefix;
                    if saved_top.is_some() {
                        model.design_top = saved_top;
                    }
                    result?;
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
                // and a leading "/name" is design-relative.
                if name == "." {
                    // unchanged
                } else if name == ".." {
                    if model.scope == model.design_top_prefix {
                        model
                            .warnings
                            .push("set_scope ..: already at the design top scope".to_string());
                    } else if let Some((h, _)) = model.scope.rsplit_once('/') {
                        model.scope = h.to_string();
                    } else {
                        model.scope.clear();
                    }
                } else if !name.is_empty() {
                    model.scope = model.scoped(&name);
                }
            }
            "create_power_domain" => {
                let mut elements: Vec<String> =
                    lst("elements").iter().map(|e| model.scoped(e)).collect();
                // IEEE 1801-2009/2013 §6.20/§6.21: -include_scope belongs to
                // UPF 2.x and was removed in UPF 3.0.
                if a.flags.iter().any(|f| f == "include_scope")
                    && model.std_version.is_none_or(|v| v < V3_0)
                {
                    elements.push(model.scope.clone());
                }
                let exclude_elements: Vec<String> = lst("exclude_elements")
                    .iter()
                    .map(|e| model.scoped(e))
                    .collect();
                // IEEE 1801 §6.21: `-supply {handle [set_name]}` may appear
                // multiple times; `primary` is the default handle and any
                // other handle is associated with its own supply set.
                let mut supply_pairs: Vec<(String, Option<String>)> = Vec::new();
                let mut i = 1;
                while i + 1 < words.len() {
                    if words[i] == "-supply" {
                        let pair = list(&words[i + 1]);
                        if let Some(handle) = pair.first()
                            && !handle.is_empty()
                        {
                            supply_pairs.push((handle.clone(), pair.get(1).cloned()));
                        }
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                let mut primary_supply_set: Option<String> = None;
                for (handle, reference) in &supply_pairs {
                    if handle == "primary"
                        && let Some(ss) = reference
                    {
                        primary_supply_set = Some(model.scoped(ss));
                    }
                }
                let dom_key = model.scoped(&name);
                // IEEE 1801 §6.20/§6.21: -update adds elements/supplies to a
                // domain already defined in this scope; it is an error during
                // the initial creation.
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
                        continue;
                    }
                    for (handle, reference) in &supply_pairs {
                        if handle == "primary" {
                            continue;
                        }
                        let set = reference
                            .as_ref()
                            .map(|ss| model.scoped(ss))
                            .unwrap_or_else(|| format!("{dom_key}.{handle}"));
                        if let Some(existing) = model
                            .associations
                            .iter_mut()
                            .find(|a| a.object == dom_key && a.slot == *handle)
                        {
                            existing.supply_set = set;
                        } else {
                            model.associations.push(Association {
                                supply_set: set,
                                object: dom_key.clone(),
                                slot: handle.clone(),
                            });
                        }
                    }
                    continue;
                }
                // IEEE 1801 §6.20/§6.21: a domain name may only be defined
                // once in a scope; subsequent changes require -update.
                if model.domains.iter().any(|d| d.name == dom_key) {
                    model.warnings.push(format!(
                        "create_power_domain '{name}': already created; -update is required to modify it"
                    ));
                    continue;
                }
                for (handle, reference) in &supply_pairs {
                    if handle == "primary" {
                        continue;
                    }
                    let set = reference
                        .as_ref()
                        .map(|ss| model.scoped(ss))
                        .unwrap_or_else(|| format!("{dom_key}.{handle}"));
                    model.associations.push(Association {
                        supply_set: set,
                        object: dom_key.clone(),
                        slot: handle.clone(),
                    });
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
            "create_supply_net" | "create_supply_port" => {
                let names = declared_names();
                if names.is_empty() {
                    model.warnings.push(format!(
                        "error: {cmd}: the name list is empty (IEEE 1801 §{} )",
                        if cmd == "create_supply_port" { "6.26" } else { "6.25" }
                    ));
                    continue;
                }
                let domain = a.opts.get("domain").map(String::as_str);
                for raw in &names {
                    let n = match model.supply_declaration_name(raw, domain) {
                        Ok(name) => name,
                        Err(error) => {
                            model.warnings.push(format!("{cmd}: {error}"));
                            continue;
                        }
                    };
                    if cmd == "create_supply_port" {
                        let dir = a.opts.get("direction").cloned().unwrap_or_else(|| "in".into());
                        // IEEE 1801 §6.26: -direction publishes only in/out/inout.
                        if !matches!(dir.as_str(), "in" | "out" | "inout") {
                            model.warnings.push(format!(
                                "{cmd} '{n}': invalid -direction '{dir}' (expected in, out or inout)"
                            ));
                        }
                        if !model.ports.iter().any(|(p, _)| *p == n) {
                            model.ports.push((n, dir));
                        }
                    } else if !model.nets.contains(&n) {
                        model.nets.push(n);
                    }
                }
            }
            "connect_supply_net" => {
                // IEEE 1801 §6.14: exactly one connection form. `-ports` is
                // mutually exclusive with -cells/-domain/-elements/-pg_type,
                // and one of -ports/-pg_type must be present.
                if !a.opts.contains_key("ports") && !a.opts.contains_key("pg_type") {
                    model.warnings.push(format!(
                        "connect_supply_net '{name}': neither -ports nor -pg_type is specified (IEEE 1801 §6.14)"
                    ));
                }
                if a.opts.contains_key("ports") {
                    for exclusive in ["cells", "domain", "elements", "pg_type"] {
                        if a.opts.contains_key(exclusive) || a.flags.iter().any(|f| f == exclusive) {
                            model.warnings.push(format!(
                                "connect_supply_net '{name}': -ports is mutually exclusive with -{exclusive} (IEEE 1801 §6.14)"
                            ));
                        }
                    }
                }
                let net = model.scoped(&name);
                for p in lst("ports") {
                    let port = model.scoped(&p);
                    let owner = port.rsplit_once('/').map_or("", |(owner, _)| owner);
                    let connections = if owner == model.scope {
                        &mut model.low_supply_connections
                    } else {
                        &mut model.high_supply_connections
                    };
                    // IEEE 1801 §6.14/§6.29: it shall be an error if more than
                    // one supply net is connected to the same port in an
                    // instance, even across several commands. Keep the first
                    // connection so the supply network stays single-source.
                    if let Some(existing) = connections.get(&port) {
                        if *existing != net {
                            model.warnings.push(format!(
                                "error: connect_supply_net '{name}': port '{p}' is already connected to supply net '{existing}' (IEEE 1801 §6.14)"
                            ));
                        }
                        continue;
                    }
                    connections.insert(port, net.clone());
                }
            }
            "connect_logic_net" => {
                let net = model.scoped(&name);
                for p in lst("ports") {
                    let port = model.scoped(&p);
                    // IEEE 1801 §6.13 b)/d)/e): a port may be connected to only
                    // one logic net; the first connection is kept.
                    if let Some(existing) = model.logic_connections.get(&port) {
                        if *existing != net {
                            model.warnings.push(format!(
                                "error: connect_logic_net '{name}': port '{p}' is already connected to logic net '{existing}' (IEEE 1801 §6.13)"
                            ));
                        }
                        continue;
                    }
                    model.logic_connections.insert(port, net.clone());
                }
            }
            "set_domain_supply_net" => {
                let pw = a.opts.get("primary_power_net").map(|s| model.scoped(s));
                let gd = a.opts.get("primary_ground_net").map(|s| model.scoped(s));
                let dom_key = model.scoped(&name);
                // IEEE 1801 §6.46: both -primary_power_net and
                // -primary_ground_net are required; the reference Tcl proc
                // returns TCL_ERROR when either is missing.
                if pw.is_none() || gd.is_none() {
                    model.warnings.push(format!(
                        "error: set_domain_supply_net '{name}': requires both -primary_power_net and -primary_ground_net (IEEE 1801 §6.46)"
                    ));
                    continue;
                }
                // IEEE 1801 §6.39/§6.42: the net names must be previously
                // created supply nets (the command is equivalent to
                // create_supply_set -function + associate_supply_set).
                for (label, net) in [("power", &pw), ("ground", &gd)] {
                    if let Some(net) = net
                        && !model.nets.contains(net)
                        && !model.ports.iter().any(|(p, _)| p == net)
                    {
                        model.warnings.push(format!(
                            "set_domain_supply_net '{name}': primary {label} net '{net}' has not been created"
                        ));
                    }
                }
                match model.domains.iter_mut().find(|d| d.name == dom_key) {
                    Some(d) => {
                        // IEEE 1801 §6.39/§6.42: it is an error if the domain's
                        // primary supply set already has a power or ground
                        // function association.
                        if d.power.is_some() || d.ground.is_some() {
                            model.warnings.push(format!(
                                "error: set_domain_supply_net '{name}': the primary power/ground association is already set (IEEE 1801 §6.46)"
                            ));
                        } else {
                            d.power = pw;
                            d.ground = gd;
                        }
                    }
                    None => model.warnings.push(format!(
                        "set_domain_supply_net: unknown power domain '{}'",
                        name
                    )),
                }
            }
            "create_supply_set" => {
                // IEEE 1801 §6.26: `create_supply_set <name> -function {power <net>} -function {ground <net>}`
                // Scan raw words because `-function` repeats.
                let ss_key = model.scoped(&name);
                let mut power = None;
                let mut ground = None;
                let mut bias: Vec<(String, String)> = Vec::new();
                let mut i = 1;
                while i + 1 < words.len() {
                    if words[i] == "-function" {
                        let pair = list(&words[i + 1]);
                        if let (Some(role), Some(net)) = (pair.first(), pair.get(1)) {
                            let scoped_net = model.scoped(net);
                            if !matches!(
                                role.as_str(),
                                "power" | "ground" | "nwell" | "pwell" | "deepnwell" | "deeppwell"
                            ) {
                                model.warnings.push(format!(
                                    "create_supply_set '{ss_key}': unknown -function role '{role}'"
                                ));
                                i += 2;
                                continue;
                            }
                            if !model.nets.contains(&scoped_net)
                                && !model.ports.iter().any(|(p, _)| *p == scoped_net)
                            {
                                // IEEE 1801 §6.27: the net_name must be defined
                                // in the current scope; do not materialise a
                                // phantom supply net for a misspelt reference.
                                model.warnings.push(format!(
                                    "create_supply_set '{ss_key}': -function {role} net '{scoped_net}' has not been created (IEEE 1801 §6.27)"
                                ));
                                i += 2;
                                continue;
                            }
                            match role.as_str() {
                                "power" | "ground" => {
                                    // IEEE 1801 §6.26: the same function may
                                    // not be associated with two different
                                    // supply nets.
                                    let slot = if role == "power" {
                                        &mut power
                                    } else {
                                        &mut ground
                                    };
                                    if let Some(existing) = slot
                                        && existing != &scoped_net
                                    {
                                        model.warnings.push(format!(
                                            "create_supply_set '{ss_key}': -function {role} associates two different nets ('{existing}' and '{scoped_net}') (IEEE 1801 §6.26)"
                                        ));
                                    } else {
                                        *slot = Some(scoped_net);
                                    }
                                }
                                // IEEE 1801 §6.27: bias functions are valid
                                // roles and are retained so power states can
                                // reference them (§6.5.4).
                                other => {
                                    if let Some(existing) = bias
                                        .iter_mut()
                                        .find(|(role, _)| role.eq_ignore_ascii_case(other))
                                    {
                                        if existing.1 != scoped_net {
                                            model.warnings.push(format!(
                                                "create_supply_set '{ss_key}': -function {other} associates two different nets ('{}' and '{scoped_net}') (IEEE 1801 §6.26)",
                                                existing.1
                                            ));
                                        } else {
                                            existing.1 = scoped_net;
                                        }
                                    } else {
                                        bias.push((other.to_string(), scoped_net));
                                    }
                                }
                            }
                        }
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                // IEEE 1801 §6.26: referencing a previously created supply set
                // without -update is an error, and -update on a set that was
                // never defined is an error. A domain's primary handle is
                // created implicitly by create_power_domain, so it also counts
                // as previously defined.
                let updates = a.flags.iter().any(|f| f == "update");
                let existed = model.supply_sets.contains_key(&ss_key)
                    || ss_key.rsplit_once('.').is_some_and(|(owner, slot)| {
                        model.domains.iter().any(|d| {
                            d.name == owner
                                && (slot == "primary"
                                    || model
                                        .associations
                                        .iter()
                                        .any(|assoc| assoc.object == d.name && assoc.slot == slot))
                        })
                    });
                if existed && !updates {
                    model.warnings.push(format!(
                        "create_supply_set '{ss_key}': already created; -update is required to modify it"
                    ));
                } else if !existed && updates {
                    model.warnings.push(format!(
                        "create_supply_set '{ss_key}': -update names a supply set that was not previously created"
                    ));
                }
                let entry = model.supply_sets.entry(ss_key).or_default();
                if let Some(p) = power {
                    entry.power = Some(p);
                }
                if let Some(g) = ground {
                    entry.ground = Some(g);
                }
                for (role, net) in bias {
                    if let Some(existing) = entry
                        .bias
                        .iter_mut()
                        .find(|(name, _)| name.eq_ignore_ascii_case(&role))
                    {
                        if existing.1 != net {
                            model.warnings.push(format!(
                                "create_supply_set -function {role} associates two different nets ('{}' and '{net}') (IEEE 1801 §6.26)",
                                existing.1
                            ));
                        } else {
                            existing.1 = net;
                        }
                    } else {
                        entry.bias.push((role, net));
                    }
                }
            }
            "associate_supply_set" => {
                // IEEE 1801 §6.10 (2015+): `associate_supply_set
                // supply_set_name_list [-handle supply_set_handle]`. The
                // 2009/2013 revisions write a single supply_set_ref with a
                // mandatory -handle. Associated supply sets have their
                // corresponding functions implicitly connected (§4.5.5.3).
                let members: Vec<String> = declared_names()
                    .into_iter()
                    .filter(|n| !n.is_empty())
                    .map(|n| model.scoped(&n))
                    .collect();
                let handle = a.opts.get("handle").map(|h| model.scoped(h));
                if model.std_version.is_some_and(|v| v < V3_0) && handle.is_none() {
                    model.warnings.push(format!(
                        "associate_supply_set: -handle is mandatory in IEEE 1801-2009/2013 (§6.10)"
                    ));
                }
                let mut group: Vec<String> = Vec::new();
                for member in members.iter().chain(handle.iter()) {
                    let resolved = model
                        .resolve_supply_set(member)
                        .unwrap_or_else(|| member.clone());
                    if !group.contains(&resolved) {
                        group.push(resolved);
                    }
                }
                if group.len() >= 2 {
                    // IEEE 1801 §6.10: a function missing from one set comes from
                    // another; sets on two nets keep them, since joining nets is not modelled
                    let mut nets: Vec<(String, String)> = Vec::new();
                    for set in group.iter().filter_map(|key| model.supply_sets.get(key)) {
                        let rails = [("power", &set.power), ("ground", &set.ground)];
                        let rails = rails.into_iter().filter_map(|(role, net)| Some((role, net.as_ref()?)));
                        for (role, net) in rails.chain(set.bias.iter().map(|(role, net)| (role.as_str(), net))) {
                            match nets.iter().find(|(name, _)| name.eq_ignore_ascii_case(role)) {
                                Some((_, first)) if first != net => model.warnings.push(format!(
                                    "associate_supply_set: {role} is '{first}' in one set and '{net}' in another; the nets are not joined (IEEE 1801 §6.10)"
                                )),
                                Some(_) => {}
                                None => nets.push((role.to_string(), net.clone())),
                            }
                        }
                    }
                    for key in &group {
                        let Some(set) = model.supply_sets.get_mut(key) else { continue };
                        for (role, net) in &nets {
                            match role.as_str() {
                                "power" => _ = set.power.get_or_insert_with(|| net.clone()),
                                "ground" => _ = set.ground.get_or_insert_with(|| net.clone()),
                                _ if set.bias.iter().any(|(name, _)| name.eq_ignore_ascii_case(role)) => {}
                                _ => set.bias.push((role.clone(), net.clone())),
                            }
                        }
                    }
                    model.supply_associations.push(group);
                }
                // A `-handle` binds the named supply set to that domain or
                // strategy handle, including user-defined handles such as
                // `PD.backup` (IEEE 1801 §6.10 a)).
                if let Some(handle) = &handle {
                    if let Some((dom_name, slot)) = handle.rsplit_once('.') {
                        if let Some(first) = members.first() {
                            let ss_key = first.clone();
                            // IEEE 1801 §6.10: `handle` is scoped already
                            let dom_key = dom_name.to_string();
                            if let Some(existing) = model
                                .associations
                                .iter_mut()
                                .find(|a| a.object == dom_key && a.slot == slot)
                            {
                                existing.supply_set = ss_key.clone();
                            } else {
                                model.associations.push(Association {
                                    supply_set: ss_key.clone(),
                                    object: dom_key.clone(),
                                    slot: slot.to_string(),
                                });
                            }
                            if slot == "primary"
                                && let Some(d) = model.domains.iter_mut().find(|d| d.name == dom_key)
                            {
                                d.primary_supply_set = Some(ss_key);
                            }
                        }
                    } else {
                        model.warnings.push(format!(
                            "associate_supply_set: -handle '{handle}' is not a supply-set handle (expected a dotted name)"
                        ));
                    }
                }
            }
            "set_partial_on_translation" => {
                // IEEE 1801 §6.47: only OFF and FULL_ON are legal, and a
                // description that asks for both is an error.
                let translation = match name.to_ascii_uppercase().as_str() {
                    "OFF" => false,
                    "FULL_ON" => true,
                    _ => {
                        return Err(format!(
                            "UPF: set_partial_on_translation expects OFF or FULL_ON, got '{name}'"
                        ));
                    }
                };
                if let Some(previous) = model.partial_on_translation
                    && previous != translation
                {
                    return Err(format!(
                        "UPF: set_partial_on_translation requested both FULL_ON and OFF"
                    ));
                }
                model.partial_on_translation = Some(translation);
            }
            "add_power_state" => declare_power_states(model, &name, &words),
            "add_state_transition" => {
                if model.std_version.is_some_and(|v| v < V3_0) {
                    model.warnings.push(format!(
                        "add_state_transition '{name}': requires IEEE 1801-2015 (UPF 3.0) or later; use describe_state_transition for this revision"
                    ));
                } else {
                    declare_state_transitions(model, &name, &words, false);
                }
            }
            "describe_state_transition" => {
                if model.std_version == Some(V4_0) {
                    model.warnings.push(format!(
                        "describe_state_transition '{name}': removed from IEEE 1801-2024 (UPF 4.0); accepted for backward compatibility, use add_state_transition"
                    ));
                }
                declare_state_transitions(model, &name, &words, true);
            }
            "add_supply_state" => {
                if model.std_version.is_some_and(|v| v < V3_0) {
                    model.warnings.push(format!(
                        "add_supply_state '{name}': requires IEEE 1801-2015 (UPF 3.0) or later; use add_port_state for this revision"
                    ));
                } else {
                    declare_supply_states(model, &name, &words);
                }
            }
            "create_power_state_group" => {
                if model.std_version.is_some_and(|v| v < V3_0) {
                    model.warnings.push(format!(
                        "create_power_state_group '{name}': requires IEEE 1801-2015 (UPF 3.0) or later"
                    ));
                } else {
                    let key = model.scoped(&name);
                    if model.state_groups.iter().any(|g| *g == key) {
                        model
                            .warnings
                            .push(format!("create_power_state_group: '{name}' declared twice"));
                    } else {
                        model.state_groups.push(key);
                    }
                }
            }
            "upf_version" => {
                // IEEE 1801 §6.54: `upf_version` states which standard revision
                // the file is written against. The revision changes the option
                // set and some semantics, so it is kept both as written and as
                // a comparable value.
                model.upf_version = Some(name.clone());
                model.std_version = StdVersion::parse(&name);
            }
            "create_logic_net" => {
                // IEEE 1801 §6.18/§6.19: a connection point for interconnect.
                // It has no runtime effect, but `connect_logic_net` references
                // it, so the declaration is modelled and validated.
                let names = declared_names();
                if names.is_empty() {
                    model.warnings.push(format!(
                        "error: create_logic_net: the net name list is empty (IEEE 1801 §6.19)"
                    ));
                }
                for raw in &names {
                    let key = model.scoped(raw);
                    if model.logic_nets.contains(&key) {
                        model
                            .warnings
                            .push(format!("create_logic_net: '{raw}' declared twice"));
                    } else {
                        model.logic_nets.push(key);
                    }
                }
            }
            "create_logic_port" => {
                let names = declared_names();
                if names.is_empty() {
                    model.warnings.push(format!(
                        "error: create_logic_port: the port name list is empty (IEEE 1801 §6.20)"
                    ));
                }
                let direction = a.opts.get("direction").cloned();
                for raw in &names {
                    let key = model.scoped(raw);
                    if model.logic_ports.iter().any(|(n, _)| *n == key) {
                        model
                            .warnings
                            .push(format!("create_logic_port: '{raw}' declared twice"));
                    } else {
                        model.logic_ports.push((key, direction.clone()));
                    }
                }
            }
            "set_simstate_behavior" => {
                model.simstate_behaviors.push(SimstateBehavior {
                    behavior: name.clone(),
                    lib: a.opts.get("lib").cloned(),
                    models: lst("models"),
                    elements: lst("elements")
                        .iter()
                        .map(|element| model.scoped(element))
                        .collect(),
                    exclude_elements: lst("exclude_elements")
                        .iter()
                        .map(|element| model.scoped(element))
                        .collect(),
                    domain: a.opts.get("domain").map(|domain| model.scoped(domain)),
                });
            }
            "set_retention_elements" => {
                let key = model.scoped(&name);
                let elements = lst("elements")
                    .iter()
                    .map(|element| model.scoped(element))
                    .collect();
                model.retention_element_lists.insert(key, elements);
            }
            "set_port_attributes" | "set_design_attributes" => {
                if cmd == "set_port_attributes" {
                    // IEEE 1801 §6.45/§6.51: set_port_attributes declares
                    // UPF_clamp_value / UPF_async_clamp_value on ports. A
                    // `set_isolation` without -clamp_value uses that attribute.
                    let elements: Vec<String> = lst("elements")
                        .into_iter()
                        .chain(lst("ports"))
                        .map(|e| model.scoped(&e))
                        .collect();
                    // IEEE 1801 §6.51: `[-attribute {name value}]*` is
                    // repeatable. `parse_args` keeps only the last value per
                    // option key, so rescan the raw words for every
                    // `-attribute` group instead of dropping earlier pairs.
                    let mut attribute_words: Vec<String> = Vec::new();
                    let mut i = 1;
                    while i < words.len() {
                        if words[i] == "-attribute" {
                            i += 1;
                            while i < words.len() && !is_option_word(&words[i]) {
                                attribute_words.extend(list(&words[i]));
                                i += 1;
                            }
                        } else {
                            i += 1;
                        }
                    }
                    let attribute_pair = |name: &str| -> Option<String> {
                        attribute_words.windows(2).find_map(|pair| {
                            pair[0].eq_ignore_ascii_case(name).then(|| pair[1].clone())
                        })
                    };
                    let clamp = a
                        .opts
                        .get("clamp_value")
                        .cloned()
                        .or_else(|| attribute_pair("UPF_clamp_value"));
                    let async_clamp = a
                        .opts
                        .get("async_clamp_value")
                        .cloned()
                        .or_else(|| attribute_pair("UPF_async_clamp_value"));
                    for element in elements {
                        if let Some(existing) = model
                            .port_clamp_attributes
                            .iter_mut()
                            .find(|(key, _)| *key == element)
                        {
                            if clamp.is_some() {
                                existing.1 .0 = clamp.clone();
                            }
                            if async_clamp.is_some() {
                                existing.1 .1 = async_clamp.clone();
                            }
                        } else {
                            model
                                .port_clamp_attributes
                                .push((element, (clamp.clone(), async_clamp.clone())));
                        }
                    }
                } else {
                    model
                        .warnings
                        .push(format!("'{}' parsed but not simulated", cmd));
                }
            }
            "create_power_switch" => {
                let pair = |l: Vec<String>| -> (String, String) {
                    (
                        l.first().cloned().unwrap_or_default(),
                        l.get(1).map(|s| model.scoped(s)).unwrap_or_default(),
                    )
                };
                let mut inputs = Vec::new();
                let mut controls = Vec::new();
                let mut on_states = Vec::new();
                let mut off_states = Vec::new();
                let mut error_states = Vec::new();
                let mut instances = Vec::new();
                let mut ack_ports = Vec::new();
                let mut ack_delays = Vec::new();
                // IEEE 1801 §6.23: `-switch_type` defaults to coarse_grain.
                // IEEE 1801-2015 (UPF 3.0) introduced the option; an earlier
                // revision is reported by option_warnings and keeps the
                // coarse-grain model, so a 2.x file is never switched by an
                // option its revision does not define.
                let mut switch_type_warning = None;
                let switch_type = match a.opts.get("switch_type") {
                    Some(_) if !SwitchType::is_specified(model.std_version) => {
                        SwitchType::CoarseGrain
                    }
                    None => SwitchType::CoarseGrain,
                    Some(value) => match SwitchType::parse(value) {
                        Some(kind) => kind,
                        None => {
                            switch_type_warning = Some(format!(
                                "'create_power_switch' {name}: -switch_type {value} is not one of fine_grain, coarse_grain, both (IEEE 1801 §{}); coarse_grain is assumed",
                                switch_clause(model.std_version)
                            ));
                            SwitchType::CoarseGrain
                        }
                    },
                };
                // Repeated -control_port/-on_state/-off_state may appear:
                // parse_args keeps only the last value per key, so rescan the
                // raw words to collect every one (IEEE 1801 §6.22).
                let mut i = 0;
                while i + 1 < words.len() {
                    match words[i].as_str() {
                        "-input_supply_port" => {
                            inputs.push(pair(list(&words[i + 1])));
                            i += 2;
                        }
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
                        "-on_state" | "-on_partial_state" => {
                            let l = list(&words[i + 1]);
                            if let (Some(port), Some(expr)) = (l.get(1), l.get(2)) {
                                on_states.push((
                                    port.clone(),
                                    expr.clone(),
                                    words[i] == "-on_partial_state",
                                ));
                            }
                            i += 2;
                        }
                        "-off_state" | "-error_state" => {
                            let l = list(&words[i + 1]);
                            if let Some(expr) = l.get(1) {
                                if words[i] == "-off_state" {
                                    off_states.push(expr.clone());
                                } else {
                                    error_states.push(expr.clone());
                                }
                            }
                            i += 2;
                        }
                        // IEEE 1801 §6.23: `-instances` is not repeatable, but
                        // an empty string is a legal entry and means the cell
                        // was optimized away. IEEE 1801-2013 spells the option
                        // `-instance` and IEEE 1801-2015 renamed it; a spelling
                        // the declared revision does not define is reported by
                        // option_warnings and does not fill the instance list.
                        "-instances" | "-instance" => {
                            let defined = if words[i] == "-instance" {
                                model.std_version.is_none_or(|v| v < V3_0)
                            } else {
                                model.std_version.is_none_or(|v| v >= V3_0)
                            };
                            for instance in list(&words[i + 1]) {
                                if defined && !instance.is_empty() {
                                    instances.push(model.scoped(&instance));
                                }
                            }
                            i += 2;
                        }
                        // IEEE 1801 §6.23: `-ack_port {port net [expr]}` and
                        // `-ack_delay {port delay}` are repeatable.
                        "-ack_port" => {
                            let l = list(&words[i + 1]);
                            if let Some(port) = l.first() {
                                let net = l.get(1).map(|s| model.scoped(s)).unwrap_or_default();
                                let expr = l
                                    .get(2)
                                    .cloned()
                                    .unwrap_or_else(|| "1'b1".to_string());
                                ack_ports.push((port.clone(), net, expr));
                            }
                            i += 2;
                        }
                        "-ack_delay" => {
                            let l = list(&words[i + 1]);
                            if let (Some(port), Some(delay)) = (l.first(), l.get(1)) {
                                ack_delays.push((port.clone(), delay.clone()));
                            }
                            i += 2;
                        }
                        _ => i += 1,
                    }
                }
                let output = pair(lst("output_supply_port"));
                if let Some(warning) = switch_type_warning {
                    model.warnings.push(warning);
                }
                model.switches.push(Switch {
                    name: model.scoped(&name),
                    domain: a.opts.get("domain").map(|d| model.scoped(d)),
                    switch_type,
                    instances,
                    inputs,
                    output,
                    controls,
                    on_states,
                    off_states,
                    error_states,
                    ack_ports,
                    ack_delays,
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
                let disabled = a.flags.iter().any(|f| f == "no_isolation");
                // IEEE 1801-2024 §6.48: `-async_set_reset {net high|low}` and
                // `-async_clamp_value <0|1>` apply only to `-clamp_value latch`.
                let async_set_reset = a.opts.get("async_set_reset").and_then(|raw| {
                    let l = list(raw);
                    match (l.first(), l.get(1)) {
                        (Some(net), Some(sense))
                            if matches!(sense.as_str(), "high" | "low") =>
                        {
                            Some((model.scoped(net), sense.clone()))
                        }
                        _ => {
                            model.warnings.push(format!(
                                "set_isolation '{strat}': -async_set_reset expects {{net_name high|low}} (IEEE 1801 §6.48)"
                            ));
                            None
                        }
                    }
                });
                let async_clamp_value = a.opts.get("async_clamp_value").cloned();
                if let Some(value) = &async_clamp_value
                    && !matches!(value.as_str(), "0" | "1")
                {
                    model.warnings.push(format!(
                        "set_isolation '{strat}': -async_clamp_value expects 0 or 1 (IEEE 1801 §6.48)"
                    ));
                }
                // IEEE 1801 §6.41/§6.44: -no_isolation is mutually exclusive
                // with every control/implementation option of the strategy.
                if disabled {
                    for exclusive in [
                        "force_isolation",
                        "isolation_signal",
                        "isolation_sense",
                        "instance",
                        "location",
                        "name_prefix",
                        "name_suffix",
                        "isolation_supply",
                        "isolation_supply_set",
                        "isolation_power_net",
                        "isolation_ground_net",
                    ] {
                        if a.opts.contains_key(exclusive) || a.flags.iter().any(|f| f == exclusive) {
                            model.warnings.push(format!(
                                "set_isolation '{strat}': -no_isolation is mutually exclusive with -{exclusive} (IEEE 1801 §6.41)"
                            ));
                        }
                    }
                }
                // IEEE 1801 §6.44: -applies_to_boundary publishes only
                // lower/upper/both.
                if let Some(boundary) = a.opts.get("applies_to_boundary")
                    && !matches!(boundary.as_str(), "lower" | "upper" | "both")
                {
                    model.warnings.push(format!(
                        "set_isolation '{strat}': invalid -applies_to_boundary '{boundary}' (expected lower, upper or both)"
                    ));
                }
                let requirements = isolation_requirements(model, &a, &strat);
                let opt_power = a.opts.get("isolation_power_net").map(|v| model.scoped(v));
                let opt_ground = a.opts.get("isolation_ground_net").map(|v| model.scoped(v));
                if a.flags.iter().any(|f| f == "update") {
                    if let Some(st) = model
                        .isolations
                        .iter_mut()
                        .find(|st| st.name == strat && (domain.is_empty() || st.domain == domain))
                    {
                        if let Some(v) = a.opts.get("location") {
                            st.location = Some(v.clone());
                        }
                        if let Some(v) = a.opts.get("applies_to") {
                            st.applies_to = Some(v.clone());
                        }
                        // IEEE 1801 §6.41: -update adds to the selection and
                        // merges positional requirements by control signal.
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
                        let signal_given = a.opts.contains_key("isolation_signal");
                        let has_clamp = a.opts.contains_key("clamp_value");
                        let has_sense = a.opts.contains_key("isolation_sense");
                        let has_supply = option_spelling(
                            &a,
                            model.std_version,
                            "isolation_supply_set",
                            "isolation_supply",
                            V3_0,
                        )
                        .is_some();
                        let apply = |existing: &mut IsoRequirement, new: IsoRequirement| {
                            if has_clamp {
                                existing.clamp = new.clamp;
                            }
                            if has_sense {
                                existing.sense = new.sense;
                            }
                            if has_supply {
                                existing.supply_set = new.supply_set;
                                existing.supply_empty = new.supply_empty;
                            }
                        };
                        if !signal_given && !requirements.is_empty() {
                            // `-update` may change clamp/sense/supply without
                            // restating the control signal; pair the lists with
                            // the existing requirements positionally.
                            if requirements.len() == st.requirements.len() {
                                for (existing, new) in st
                                    .requirements
                                    .iter_mut()
                                    .zip(requirements.into_iter())
                                {
                                    apply(existing, new);
                                }
                            } else if requirements.len() == 1 {
                                let new = requirements.into_iter().next().unwrap();
                                for existing in &mut st.requirements {
                                    apply(existing, new.clone());
                                }
                            }
                        } else {
                            for req in requirements {
                                if req.signal.is_empty() {
                                    continue;
                                }
                                if let Some(existing) =
                                    st.requirements.iter_mut().find(|r| r.signal == req.signal)
                                {
                                    apply(existing, req);
                                } else {
                                    st.requirements.push(req);
                                }
                            }
                        }
                        st.disabled |= disabled;
                        st.option_rank = isolation_option_rank(&a, st.disabled);
                        if let Some(v) = &opt_power {
                            st.power = Some(v.clone());
                        }
                        if let Some(v) = &opt_ground {
                            st.ground = Some(v.clone());
                        }
                        if async_set_reset.is_some() {
                            st.async_set_reset = async_set_reset.clone();
                        }
                        if async_clamp_value.is_some() {
                            st.async_clamp_value = async_clamp_value.clone();
                        }
                        continue;
                    }
                    // IEEE 1801 §6.41: -update may only modify an existing
                    // strategy; silently creating one hides a missing definition.
                    model.warnings.push(format!(
                        "set_isolation '{strat}': -update names an isolation strategy that was not previously created"
                    ));
                    continue;
                }
                model.isolations.push(Isolation {
                    location: a.opts.get("location").cloned(),
                    name: strat,
                    domain,
                    disabled,
                    option_rank: isolation_option_rank(&a, disabled),
                    applies_to: a.opts.get("applies_to").cloned(),
                    elements,
                    exclude_elements,
                    requirements,
                    power: opt_power,
                    ground: opt_ground,
                    async_set_reset,
                    async_clamp_value,
                });
            }
            "set_isolation_control" => {
                let strat = model.scoped(&name);
                let domain = a.opts.get("domain").map(|d| model.scoped(d)).unwrap_or_default();
                let sig = a.opts.get("isolation_signal").map(|v| model.scoped(v));
                let sense = match a.opts.get("isolation_sense") {
                    Some(sense) if sense.eq_ignore_ascii_case("low") => Some("low"),
                    Some(sense) if sense.eq_ignore_ascii_case("high") => Some("high"),
                    Some(sense) => {
                        model.warnings.push(format!(
                            "set_isolation_control '{strat}': invalid -isolation_sense '{sense}' (expected high or low); treated as high"
                        ));
                        Some("high")
                    }
                    None => None,
                };
                match model
                    .isolations
                    .iter_mut()
                    .find(|s| s.name == strat && (domain.is_empty() || s.domain == domain))
                {
                    Some(s) => {
                        if let Some(v) = a.opts.get("location") {
                            s.location = Some(v.clone());
                        }
                        if let Some(sig) = sig {
                            // UPF 2.1: `set_isolation_control` supplies the
                            // control signal for a strategy declared without
                            // one; fill placeholder requirements first.
                            let mut filled = false;
                            for req in &mut s.requirements {
                                if req.signal.is_empty() {
                                    req.signal = sig.clone();
                                    if let Some(sense) = sense {
                                        req.sense = sense.to_string();
                                    }
                                    filled = true;
                                }
                            }
                            if let Some(req) = s.requirements.iter_mut().find(|r| r.signal == sig) {
                                if let Some(sense) = sense {
                                    req.sense = sense.to_string();
                                }
                            } else if !filled {
                                s.requirements.push(IsoRequirement {
                                    signal: sig.clone(),
                                    sense: sense.unwrap_or("high").to_string(),
                                    // IEEE 1801 §6.41/§6.48: an omitted
                                    // -clamp_value leaves the clamp to the
                                    // port's UPF_clamp_value attribute.
                                    clamp: String::new(),
                                    supply_set: None,
                                    supply_empty: false,
                                });
                            }
                        } else if let Some(sense) = sense {
                            for req in &mut s.requirements {
                                req.sense = sense.to_string();
                            }
                        }
                    }
                    None => model.warnings.push(format!(
                        "set_isolation_control: unknown isolation strategy '{}'",
                        name
                    )),
                }
            }
            "set_retention" | "set_retention_control" => {
                let mut event = |option: &str| -> Option<RetentionEvent> {
                    let args = lst(option);
                    // An option that is not given has no sensitivity to check:
                    // a strategy may carry no control, or take it from a
                    // later `set_retention_control`.
                    if args.is_empty() {
                        return None;
                    }
                    // IEEE 1801-2009 §6.47 (UPF 2.0): the sensitivity defaults
                    // to `high` when omitted. Later revisions require it.
                    let sense = match args
                        .get(1)
                        .map(String::as_str)
                        .unwrap_or_else(|| if model.std_version.map_or(false, |v| v < V2_1) { "high" } else { "" })
                    {
                        "low" => RetentionSense::Level { active: "1'b0", trailing_edge: "posedge" },
                        "high" => RetentionSense::Level { active: "1'b1", trailing_edge: "negedge" },
                        "posedge" => RetentionSense::Edge("posedge"),
                        "negedge" => RetentionSense::Edge("negedge"),
                        other => {
                            model.warnings.push(format!(
                                "retention '{}': unknown {option} edge '{other}'",
                                name
                            ));
                            return None;
                        }
                    };
                    Some(RetentionEvent {
                        signal: model.scoped(args.first()?),
                        sense,
                    })
                };
                let save = event("save_signal");
                let restore = event("restore_signal");
                let mut strategy = Retention {
                    name: model.scoped(&name),
                    domain: a.opts.get("domain").map(|d| model.scoped(d)).unwrap_or_default(),
                    elements: lst("elements").iter().map(|e| model.scoped(e)).collect(),
                    exclude_elements: lst("exclude_elements")
                        .iter()
                        .map(|e| model.scoped(e))
                        .collect(),
                    disabled: a.flags.iter().any(|f| f == "no_retention"),
                    // IEEE 1801 §6.49/§6.50: the option names a supply set or
                    // a supply set handle (e.g. `PD.primary`), not a supply net.
                    // UPF 2.1 spells it `-retention_supply_set`; UPF 3.0+
                    // spells it `-retention_supply`. A declared revision
                    // selects exactly one spelling; without `upf_version`
                    // both are accepted (1801-2015 syntax first).
                    supply_set: (if cmd == "set_retention" {
                        option_spelling(
                            &a,
                            model.std_version,
                            "retention_supply_set",
                            "retention_supply",
                            V3_0,
                        )
                    } else {
                        None
                    })
                    .map(|v| model.resolve_supply_set(v).unwrap_or_else(|| model.scoped(v))),
                    power: a.opts.get("retention_power_net").map(|v| model.scoped(v)),
                    ground: a.opts.get("retention_ground_net").map(|v| model.scoped(v)),
                    save,
                    restore,
                    // IEEE 1801-2024 §6.53 renamed the three condition options;
                    // their old spellings remain as legacy synonyms (Annex D.2.3.15).
                    save_condition: option_spelling(
                        &a,
                        model.std_version,
                        "save_condition",
                        "save_event_condition",
                        V4_0,
                    )
                    .map(str::to_owned),
                    restore_condition: option_spelling(
                        &a,
                        model.std_version,
                        "restore_condition",
                        "restore_event_condition",
                        V4_0,
                    )
                    .map(str::to_owned),
                    retention_condition: a.opts.get("retention_condition").cloned(),
                    powerdown_period_condition: a
                        .opts
                        .get("powerdown_period_condition")
                        .cloned(),
                    restore_period_condition: a.opts.get("restore_period_condition").cloned(),
                    async_set_reset_effect: a.opts.get("async_set_reset_effect").cloned(),
                };
                if let Some(effect) = &strategy.async_set_reset_effect
                    && !matches!(effect.as_str(), "ignored" | "retained_value" | "output_value")
                {
                    model.warnings.push(format!(
                        "set_retention '{}': -async_set_reset_effect expects ignored, retained_value or output_value (IEEE 1801 §6.53)",
                        strategy.name
                    ));
                }
                // IEEE 1801 §6.53: the element's own reset is not known here, and
                // the generic UPF_GENERIC_ASYNC_SET_RESET is a signal that no design declares
                if let Some(effect @ ("retained_value" | "output_value")) = strategy.async_set_reset_effect.as_deref() {
                    model.warnings.push(format!(
                        "set_retention '{}': -async_set_reset_effect {effect} has no effect in this subset",
                        strategy.name
                    ));
                }
                let control = cmd == "set_retention_control";
                if (control || a.flags.iter().any(|f| f == "update"))
                    && let Some(existing) = model.retentions.iter_mut().find(|r| {
                        r.name == strategy.name
                            && (strategy.domain.is_empty() || r.domain == strategy.domain)
                    })
                {
                    existing.elements.append(&mut strategy.elements);
                    existing
                        .exclude_elements
                        .append(&mut strategy.exclude_elements);
                    existing.disabled |= strategy.disabled;
                    if strategy.supply_set.is_some() {
                        existing.supply_set = strategy.supply_set;
                    }
                    if strategy.power.is_some() {
                        existing.power = strategy.power;
                    }
                    if strategy.ground.is_some() {
                        existing.ground = strategy.ground;
                    }
                    if strategy.save.is_some() {
                        existing.save = strategy.save;
                    }
                    if strategy.restore.is_some() {
                        existing.restore = strategy.restore;
                    }
                    if strategy.save_condition.is_some() {
                        existing.save_condition = strategy.save_condition;
                    }
                    if strategy.restore_condition.is_some() {
                        existing.restore_condition = strategy.restore_condition;
                    }
                    if strategy.retention_condition.is_some() {
                        existing.retention_condition = strategy.retention_condition;
                    }
                    if strategy.powerdown_period_condition.is_some() {
                        existing.powerdown_period_condition = strategy.powerdown_period_condition;
                    }
                    if strategy.restore_period_condition.is_some() {
                        existing.restore_period_condition = strategy.restore_period_condition;
                    }
                    if strategy.async_set_reset_effect.is_some() {
                        existing.async_set_reset_effect = strategy.async_set_reset_effect;
                    }
                } else if control {
                    model.warnings.push(format!(
                        "set_retention_control: unknown strategy '{}'",
                        name
                    ));
                } else if a.flags.iter().any(|f| f == "update") {
                    // IEEE 1801 §6.49: -update may only modify an existing
                    // strategy; do not create an implicit one when the name
                    // was never defined.
                    model.warnings.push(format!(
                        "set_retention '{}': -update names a retention strategy that was not previously created",
                        name
                    ));
                } else {
                    model.retentions.push(strategy);
                }
            }
            "set_repeater" => {
                if model.std_version.is_some_and(|v| v < V2_1) {
                    model.warnings.push(format!(
                        "set_repeater '{name}': command is not part of IEEE 1801-2009; added in IEEE 1801-2013 (UPF 2.1)"
                    ));
                    continue;
                }
                let domain = a.opts.get("domain").map(|d| model.scoped(d)).unwrap_or_default();
                if !model.domains.iter().any(|d| d.name == domain) {
                    model.warnings.push(format!("set_repeater '{name}': unknown power domain '{domain}'"));
                    continue;
                }
                if let Some(value) = a.opts.get("applies_to")
                    && !matches!(value.as_str(), "inputs" | "outputs" | "both")
                {
                    model.warnings.push(format!("set_repeater '{name}': invalid -applies_to '{value}'"));
                }
                let supply = option_spelling(&a, model.std_version, "repeater_supply_set", "repeater_supply", V3_0)
                    .map(|v| model.resolve_supply_set(v).unwrap_or_else(|| model.scoped(v)))
                    .unwrap_or_else(|| format!("{domain}.primary"));
                let mut strategy = Repeater {
                    name: model.scoped(&name), domain: domain.clone(),
                    elements: lst("elements").iter().map(|e| model.scoped(e)).collect(),
                    exclude_elements: lst("exclude_elements").iter().map(|e| model.scoped(e)).collect(),
                    supply_set: supply,
                    source: a.opts.get("source").cloned(), sink: a.opts.get("sink").cloned(),
                    applies_to: a.opts.get("applies_to").cloned(),
                };
                if a.flags.iter().any(|f| f == "update") {
                    if let Some(old) = model.repeaters.iter_mut().find(|r| r.name == strategy.name && r.domain == strategy.domain) {
                        old.elements.append(&mut strategy.elements);
                        old.exclude_elements.append(&mut strategy.exclude_elements);
                        old.supply_set = strategy.supply_set;
                    } else {
                        model.warnings.push(format!("set_repeater '{name}': -update names no existing strategy"));
                    }
                } else if model.repeaters.iter().any(|r| r.name == strategy.name && r.domain == strategy.domain) {
                    model.warnings.push(format!("set_repeater '{name}': duplicate strategy; use -update"));
                } else {
                    model.repeaters.push(strategy);
                }
            }
            "define_always_on_cell" | "define_diode_clamp" | "define_isolation_cell"
            | "define_level_shifter_cell" | "define_power_switch_cell" | "define_retention_cell" => {
                if model.std_version.is_some_and(|v| v < V2_1) {
                    model.warnings.push(format!("{cmd}: power-management cell definitions were added in IEEE 1801-2013 (UPF 2.1)"));
                    continue;
                }
                let cells = lst("cells");
                if cells.is_empty() {
                    model.warnings.push(format!("{cmd}: -cells must not be empty"));
                }
                match cmd.as_str() {
                    "define_diode_clamp" => {
                        let kind = a.opts.get("type").map(String::as_str).unwrap_or("power");
                        if !matches!(kind, "power" | "ground" | "both") {
                            model.warnings.push(format!("{cmd}: invalid -type '{kind}'"));
                        }
                        if a.opts.get("power").is_none() && a.opts.get("ground").is_none() {
                            model.warnings.push(format!("{cmd}: at least one of -power/-ground is required"));
                        }
                    }
                    "define_power_switch_cell" => {
                        let kind = a.opts.get("type").map(String::as_str).unwrap_or("");
                        if !matches!(kind, "header" | "footer") {
                            model.warnings.push(format!("{cmd}: -type must be header or footer"));
                        }
                        let header = a.opts.contains_key("power") && a.opts.contains_key("power_switchable");
                        let footer = a.opts.contains_key("ground") && a.opts.contains_key("ground_switchable");
                        if header == footer || (kind == "header" && !header) || (kind == "footer" && !footer) {
                            model.warnings.push(format!("{cmd}: supply pins do not match the declared switch type"));
                        }
                    }
                    "define_isolation_cell" => {
                        let modes = ["enable", "pin_groups", "no_enable"].iter().filter(|o| a.opts.contains_key(**o)).count();
                        if modes != 1 { model.warnings.push(format!("{cmd}: exactly one of -enable/-pin_groups/-no_enable is required")); }
                        if let Some(clamp) = a.opts.get("clamp_cell") {
                            if (clamp == "high" && a.opts.contains_key("ground")) || (clamp == "low" && a.opts.contains_key("power")) {
                                model.warnings.push(format!("{cmd}: incompatible supply for -clamp_cell {clamp}"));
                            }
                        }
                    }
                    "define_level_shifter_cell" => {
                        if a.opts.contains_key("input_voltage_range") != a.opts.contains_key("output_voltage_range")
                            || a.opts.contains_key("ground_input_voltage_range") != a.opts.contains_key("ground_output_voltage_range")
                        { model.warnings.push(format!("{cmd}: input and output voltage ranges must be paired")); }
                    }
                    "define_retention_cell" => {
                        if a.opts.get("save_function").is_some() && a.opts.get("save_function") == a.opts.get("restore_function") {
                            model.warnings.push(format!("{cmd}: save and restore functions must not be identical"));
                        }
                    }
                    _ => {}
                }
                model.pmu_cells.push(PmuCellDefinition { kind: cmd.clone(), cells, options: a.opts.clone().into_iter().collect(), flags: a.flags.clone() });
            }
            "map_power_switch" | "map_power_switch_cell" | "map_repeater_cell" | "map_retention_cell"
            | "map_isolation_cell" | "map_level_shifter_cell" | "use_interface_cell" => {
                let names = if cmd == "use_interface_cell" { lst("strategy") } else { a.positional.clone() };
                if names.is_empty() { model.warnings.push(format!("{cmd}: no strategy or switch names specified")); }
                let lib_cells = lst("lib_cells");
                let lib_cell_type = a.opts.get("lib_cell_type").cloned();
                let lib_model_name = a.opts.get("lib_model_name").cloned();
                if lib_cells.is_empty() && lib_cell_type.is_none() && lib_model_name.is_none() {
                    model.warnings.push(format!("{cmd} {}: at least one implementation cell, cell type or model is required", names.join(" ")));
                }
                let domain = a.opts.get("domain").map(|d| model.scoped(d));
                if let Some(domain) = &domain && !model.domains.iter().any(|d| d.name == *domain) {
                    model.warnings.push(format!("{cmd}: unknown power domain '{domain}'"));
                }
                for target in &names {
                    let target = model.scoped(target);
                    let exists = match cmd.as_str() {
                        "map_power_switch" | "map_power_switch_cell" => model.switches.iter().any(|s| s.name == target),
                        "map_repeater_cell" => model.repeaters.iter().any(|r| r.name == target && domain.as_ref().is_none_or(|d| *d == r.domain)),
                        "map_retention_cell" => model.retentions.iter().any(|r| r.name == target && domain.as_ref().is_none_or(|d| *d == r.domain)),
                        "map_isolation_cell" => model.isolations.iter().any(|s| s.name == target),
                        "map_level_shifter_cell" => model.level_shifters.iter().any(|s| s.name == target),
                        "use_interface_cell" => model.isolations.iter().any(|s| s.name == target) || model.level_shifters.iter().any(|s| s.name == target),
                        _ => true,
                    };
                    if !exists { model.warnings.push(format!("{cmd}: strategy or switch '{target}' does not exist")); }
                }
                let required_kind = match cmd.as_str() {
                    "map_power_switch" | "map_power_switch_cell" => Some("define_power_switch_cell"),
                    "map_retention_cell" => Some("define_retention_cell"),
                    "map_isolation_cell" => Some("define_isolation_cell"),
                    "map_level_shifter_cell" | "use_interface_cell" => None,
                    _ => None,
                };
                for cell in &lib_cells {
                    let definition = model.pmu_cells.iter().find(|d| d.cells.contains(cell) && required_kind.is_none_or(|k| d.kind == k));
                    if required_kind.is_some() && definition.is_none() {
                        model.warnings.push(format!("{cmd}: cell '{cell}' has no compatible UPF power-management definition"));
                    }
                    if let (Some(wanted), Some(def)) = (&lib_cell_type, definition)
                        && def.options.get("cell_type") != Some(wanted)
                    { model.warnings.push(format!("{cmd}: cell '{cell}' does not have retention type '{wanted}'")); }
                }
                let port_map_words = a.opts.get("port_map").map(|v| v.split(|c: char| c.is_whitespace() || c == '{' || c == '}')
                    .filter(|w| !w.is_empty()).map(str::to_owned).collect::<Vec<_>>()).unwrap_or_default();
                let port_map = port_map_words.chunks_exact(2)
                    .map(|p| (p[0].clone(), p[1].clone())).collect::<Vec<_>>();
                if port_map_words.len() % 2 != 0 {
                    model.warnings.push(format!("{cmd}: -port_map must contain port/net pairs"));
                }
                model.cell_mappings.push(CellMapping { kind: cmd.clone(), names, domain,
                    elements: lst("elements").iter().map(|e| model.scoped(e)).collect(),
                    exclude_elements: lst("exclude_elements").iter().map(|e| model.scoped(e)).collect(),
                    lib_cells, lib_cell_type, lib_model_name, port_map });
            }
            "set_level_shifter" => {
                // IEEE 1801 §6.45: -no_shift is mutually exclusive with the
                // shift controls and the implementation/supply options. Both
                // the UPF 2.1/3.0 (`*_supply_set`) and 3.1 (`*_supply`)
                // spellings are covered.
                // IEEE 1801 §6.45: -applies_to publishes only inputs/outputs/both.
                if let Some(applies) = a.opts.get("applies_to")
                    && !matches!(applies.as_str(), "inputs" | "outputs" | "both")
                {
                    model.warnings.push(format!(
                        "set_level_shifter '{}': invalid -applies_to '{applies}' (expected inputs, outputs or both)",
                        model.scoped(&name)
                    ));
                }
                if a.flags.iter().any(|f| f == "no_shift") {
                    for exclusive in [
                        "force_shift",
                        "instance",
                        "location",
                        "name_prefix",
                        "name_suffix",
                        "input_supply",
                        "input_supply_set",
                        "output_supply",
                        "output_supply_set",
                        "internal_supply",
                        "internal_supply_set",
                    ] {
                        if a.opts.contains_key(exclusive) || a.flags.iter().any(|f| f == exclusive) {
                            model.warnings.push(format!(
                                "set_level_shifter '{}': -no_shift is mutually exclusive with -{exclusive} (IEEE 1801 §6.45)",
                                model.scoped(&name)
                            ));
                        }
                    }
                }
                // IEEE 1801 §6.45. The rail options are spelled
                // `-input_supply_set`/`-output_supply_set`/`-internal_supply_set`
                // in UPF 2.1 and 3.0 and shortened to
                // `-input_supply`/`-output_supply`/`-internal_supply` in 3.1;
                // all of them take a supply set reference, not a net name.
                // IEEE 1801 §6.45: -applies_to_boundary publishes only
                // lower/upper/both.
                if let Some(boundary) = a.opts.get("applies_to_boundary")
                    && !matches!(boundary.as_str(), "lower" | "upper" | "both")
                {
                    model.warnings.push(format!(
                        "set_level_shifter '{}': invalid -applies_to_boundary '{boundary}' (expected lower, upper or both)",
                        model.scoped(&name)
                    ));
                }
                // IEEE 1801 §6.43/§6.45/§6.49: the three rail options were
                // renamed from -*_supply_set (UPF 2.1) to -*_supply (UPF 3.0+).
                let rail = |short: &str| -> Option<String> {
                    let long = format!("{short}_set");
                    let raw = option_spelling(&a, model.std_version, &long, short, V3_0)?;
                    Some(model.resolve_supply_set(raw).unwrap_or_else(|| model.scoped(raw)))
                };
                model.level_shifters.push(LevelShifter {
                    name: model.scoped(&name),
                    domain: a.opts.get("domain").map(|d| model.scoped(d)).unwrap_or_default(),
                    elements: lst("elements").iter().map(|e| model.scoped(e)).collect(),
                    exclude_elements: lst("exclude_elements")
                        .iter()
                        .map(|e| model.scoped(e))
                        .collect(),
                    input_supply: rail("input_supply"),
                    output_supply: rail("output_supply"),
                    internal_supply: rail("internal_supply"),
                    applies_to: a.opts.get("applies_to").cloned(),
                    applies_to_boundary: a.opts.get("applies_to_boundary").cloned(),
                    location: a.opts.get("location").cloned(),
                });
            }
            "add_port_state" => {
                // IEEE 1801 §6.4: `add_port_state` may be issued repeatedly
                // for the same supply port, adding states incrementally. A
                // state voltage is a nominal value, a `min max` pair or a
                // `min nom max` triplet.
                let key = model.scoped(&name);
                if !model.ports.iter().any(|(p, _)| *p == key) && !model.nets.iter().any(|n| *n == key) {
                    model.warnings.push(format!(
                        "add_port_state '{name}': supply port '{name}' is not declared (IEEE 1801 §6.4)"
                    ));
                }
                let mut states = Vec::new();
                let mut i = 0;
                while i + 1 < words.len() {
                    if words[i] == "-state" {
                        let l = list(&words[i + 1]);
                        states.push((
                            l.first().cloned().unwrap_or_default(),
                            l.iter().skip(1).cloned().collect::<Vec<_>>().join(" "),
                        ));
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                if let Some((_, existing)) = model.port_states.iter_mut().find(|(s, _)| *s == key) {
                    existing.extend(states);
                } else {
                    model.port_states.push((key, states));
                }
            }
            "create_pst" => {
                let key = model.scoped(&name);
                // IEEE 1801 §6.23: a PST is a named object; re-creating it
                // without -update is a duplicate declaration (the same check
                // create_logic_net applies to logic nets).
                if model.psts.iter().any(|p| p.name == key) {
                    model.warnings.push(format!(
                        "create_pst: '{}' declared twice",
                        name
                    ));
                }
                model.psts.push(Pst {
                    name: key,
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
            "query_upf" => {
                let object_type = a.opts.get("object_type").map(String::as_str).unwrap_or("");
                let scoped = model.scoped(&name);
                let mut matches = Vec::new();
                let mut add = |class: &str, object: &String| {
                    if (object_type.is_empty() || object_type == class)
                        && (name.is_empty() || name == "*" || *object == scoped)
                    {
                        matches.push(object.clone());
                    }
                };
                for object in &model.domains { add("upfPowerDomain", &object.name); }
                for object in &model.state_groups { add("upfPowerStateGroup", object); }
                for object in model.supply_sets.keys() { add("upfSupplySet", object); }
                for object in &model.psts { add("upfPowerStateTable", &object.name); }
                for object in &model.nets { add("upfSupplyNet", object); }
                matches.sort();
                model.query_results.push(format!(
                    "query_upf '{}': result {{{}}}",
                    name,
                    matches.join(" ")
                ));
            }
            "upf_query_object_type" | "upf_query_object_pathname" => {
                let object = model.scoped(&name);
                let class = if model.domains.iter().any(|candidate| candidate.name == object) {
                    Some("upfPowerDomain")
                } else if model.state_groups.contains(&object) {
                    Some("upfPowerStateGroup")
                } else if model.supply_sets.contains_key(&object) {
                    Some("upfSupplySet")
                } else if model.psts.iter().any(|candidate| candidate.name == object) {
                    Some("upfPowerStateTable")
                } else if model.nets.contains(&object) {
                    Some("upfSupplyNet")
                } else {
                    None
                };
                if let Some(class) = class {
                    if cmd == "upf_query_object_type" {
                        model.query_results.push(format!("upf_query_object_type '{name}': result {class}"));
                    } else {
                        model.query_results.push(format!(
                            "upf_query_object_pathname '{name}': result /{}/{}",
                            model.design_top.as_deref().unwrap_or("top"),
                            object.trim_start_matches('/')
                        ));
                    }
                } else {
                    model.warnings.push(format!("{cmd}: unknown UPF object '{name}'"));
                }
            }
            "upf_query_object_properties" => {
                let property = a.positional.get(1).map(String::as_str).unwrap_or("");
                let supported = matches!(
                    property,
                    "UPF_NAME" | "UPF_CREATION_SCOPE" | "UPF_CURRENT_VALUE" | "UPF_POWER_STATES" | "UPF_VOLTAGE"
                );
                model.query_results.push(format!(
                    "upf_query_object_properties '{name}' {property}: {}",
                    if supported { "property is available through the HDL information model" } else { "unsupported property" }
                ));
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

#[derive(Clone)]
struct CorruptSignal {
    path: String,
    /// HDL model that declared this storage, used by §6.56 behavior rules.
    model: String,
    value: CorruptValue,
    indices: Vec<ArrayIndex>,
    snapshot_width: u32,
    retention_storage: bool,
    /// Whole continuous assignment from a local variable, e.g. assign q = r.
    pass_through: Option<String>,
}

#[derive(Clone)]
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
    // IEEE 1801 §4.4. A collection can grow after the power-down event.
    // Watch its size and delete only nonempty storage so settling converges.
    fn collection_watch(&self, selection: Option<&str>) -> String {
        let count = match self.value {
            CorruptValue::Sequence => "size",
            CorruptValue::Associative => "num",
            CorruptValue::Scalar(_) => return String::new(),
        };
        let nonempty = format!("{}.{}() != 0", self.path, count);
        let guard = match selection {
            Some(condition) => format!("({condition}) && {nonempty}"),
            None => nonempty,
        };
        self.corruption_statement(Some(&guard))
    }

    fn corruption_statement(&self, guard: Option<&str>) -> String {
        let operation = match self.value {
            CorruptValue::Scalar(value) => format!("force {} = {value}", self.path),
            // IEEE 1801 §4.4: delete the stored elements on each transition.
            // Forcing an empty value failed on selected rows and after a release.
            CorruptValue::Sequence | CorruptValue::Associative => format!("{}.delete()", self.path),
        };
        self.statement(&operation, guard)
    }

    fn isolation_statement(&self, clamp: Option<&str>, guard: Option<&str>) -> String {
        let operation = match (&self.value, clamp) {
            (CorruptValue::Associative, Some(_)) => format!("{}.delete()", self.path),
            (CorruptValue::Associative, None) => return String::new(),
            (_, Some(value)) => format!("force {} = {value}", self.path),
            (_, None) => format!("release {}", self.path),
        };
        self.statement(&operation, guard)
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
    fn matches_path(&self, path: &str, element: &str) -> Option<String> {
        if within_element(path, element) {
            return Some("1'b1".into());
        }
        let mut path = path;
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
        for check in elements.iter().filter_map(|element| self.matches_path(&self.path, element)) {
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
    params: Option<&UpfParams>,
    path: &str,
    model: &str,
    dims: &[UnpackedDimension],
    dt: Option<&'a DataType>,
    skip: &[String],
    indices: &[ArrayIndex],
    out: &mut Vec<CorruptSignal>,
    depth: usize,
) {
    if depth > 32 || skip.iter().any(|element| within_element(path, element)) {
        return;
    }
    // The parser also represents an identifier-sized fixed dimension as
    // an associative dimension. Distinguish [N] from [key_t] in this scope
    // before choosing whether to corrupt elements or delete the collection.
    let resolved_dims = params.and_then(|params| {
        let mut resolved = None;
        for (index, dim) in dims.iter().enumerate() {
            let UnpackedDimension::Associative { data_type: Some(dt), .. } = dim else {
                continue;
            };
            let DataType::TypeReference { name, .. } = dt.as_ref() else { continue };
            if design.resolve_typedef(scope, name).is_some() {
                continue;
            }
            if let Some(replacement) = crate::elaborate::normalize_unpacked_dims(
                std::slice::from_ref(dim), params, &crate::hasher::HashMap::default(),
            ).pop() && matches!(replacement, UnpackedDimension::Expression { .. }) {
                resolved.get_or_insert_with(|| dims.to_vec())[index] = replacement;
            }
        }
        resolved
    });
    let dims = resolved_dims.as_deref().unwrap_or(dims);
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
                model: model.to_string(),
                value,
                indices: indices.to_vec(),
                snapshot_width: 0,
                retention_storage: true,
                pass_through: None,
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
        // Parameter-dependent dimensions keep one generated loop rather
        // than adding a separate copy of glue for every instance lane.
        if let Some(elements) = unpacked_elem_names_with_params(path, fixed_dims, None) {
            for element in elements {
                corrupt_decl(
                    design,
                    scope,
                    params,
                    &element,
                    model,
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
                params,
                &resolved_path,
                model,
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
        Some(DataType::TypeReference {
            name, dimensions, span, ..
        }) => {
            if let Some((td, declaring_scope)) = design.resolve_typedef(scope, name) {
                let first = out.len();
                corrupt_decl(
                    design,
                    declaring_scope,
                    params,
                    path,
                    model,
                    &td.dimensions,
                    Some(&td.data_type),
                    skip,
                    indices,
                    out,
                    depth + 1,
                );
                if !dimensions.is_empty() {
                    // IEEE 1800 §7.4.1: packed dimensions on the alias
                    // reference multiply the width of each underlying element.
                    let outer = DataType::Implicit {
                        signing: None,
                        dimensions: dimensions.clone(),
                        span: *span,
                    };
                    let lanes = crate::elaborate::resolve_type_width(&outer, params, None);
                    for target in &mut out[first..] {
                        target.snapshot_width =
                            target.snapshot_width.saturating_mul(lanes.max(1));
                    }
                }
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
                            params,
                            &field,
                            model,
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
            model: model.to_string(),
            value: CorruptValue::Scalar(value),
            indices: indices.to_vec(),
            snapshot_width: dt.map_or(1, |dt| design.snapshot_width(scope, dt, params, 0)),
            retention_storage: true,
            pass_through: None,
        });
    }
}

/// IEEE 1801 §4.8 simstate precedence, from most to least corrupting.
/// §5.7.8/§9.5.8 NOTE 2 require the most corrupting applicable simstate when
/// multiple power states match at once.
fn simstate_corruption_rank(value: &str) -> u8 {
    match value {
        "CORRUPT" => 0,
        "CORRUPT_ON_ACTIVITY" => 1,
        "CORRUPT_ON_CHANGE" => 2,
        "CORRUPT_STATE_ON_ACTIVITY" => 3,
        "CORRUPT_STATE_ON_CHANGE" => 4,
        "NORMAL" => 5,
        _ => 6,
    }
}

/// A scoped save/restore event ready for glue generation.
struct RetentionEventGlue<'a> {
    sense: RetentionSense,
    signal: &'a str,
    condition: Option<&'a str>,
}

/// IEEE 1801 §6.49: a retention strategy with no save, restore or condition
/// control keeps the value the register had at power-down and gives it back at
/// power-up. The register itself reads the corrupt value while its domain is
/// off, so the kept copy is taken just before the corruption (the `holds`
/// slot of the power-down block) and loaded after the release on power-up.
/// A copy that was never taken (the domain starts off) is not loaded.
/// IEEE 1801-2013 §9.6.1 a), 2015/2018 §9.7.2 a), 2024 §9.7.4 a): the kept value
/// is corrupted when the retention supply is off, so a copy taken while it is
/// off is not valid and a copy loses validity when it falls.
/// Returns the declarations, the capture statement and the restore statement.
fn retention_kept(
    target: &CorruptSignal,
    guard: Option<&str>,
    index: usize,
    backup: &str,
) -> (String, String, String) {
    let data_type = match target.value {
        CorruptValue::Scalar("0.0") => "real".to_owned(),
        CorruptValue::Scalar("\"\"") => "string".to_owned(),
        _ => format!("logic [{}:0]", target.snapshot_width.saturating_sub(1)),
    };
    let id = format!("upf_kept__{index}");
    let path = &target.path;
    let (dimension, selection) = if target.indices.is_empty() {
        ("", id.clone())
    } else {
        let format = vec!["%0d"; target.indices.len()].join("/");
        let indices = target
            .indices
            .iter()
            .map(|index| index.name.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        (
            " [string]",
            format!("{id}[$sformatf(\"{format}\", {indices})]"),
        )
    };
    let loss = if backup == "1'b1" {
        String::new()
    } else {
        format!("  always @({backup}) if (!({backup})) {id}_valid = 0;\n")
    };
    let declaration = format!("  {data_type} {id}{dimension};\n  bit {id}_valid = 0;\n{loss}");
    let taken = if backup == "1'b1" {
        "1".to_owned()
    } else {
        format!("({backup})")
    };
    let capture = format!(
        "{}        {id}_valid = {taken};\n",
        target.statement(&format!("{selection} = {path}"), guard)
    );
    let loaded = match guard {
        Some(guard) => format!("{id}_valid && ({guard})"),
        None => format!("{id}_valid"),
    };
    let restore = target.statement(&format!("{path} = {selection}"), Some(&loaded));
    (declaration, capture, restore)
}

fn retention_snapshot(
    target: &CorruptSignal,
    guard: Option<&str>,
    index: usize,
    powered: &str,
    backup: &str,
    name: &str,
    save: RetentionEventGlue<'_>,
    restore: RetentionEventGlue<'_>,
    continuous_level_restore: bool,
    retention_condition: Option<&str>,
) -> (String, String) {
    let data_type = match target.value {
        CorruptValue::Scalar("0.0") => "real".to_owned(),
        CorruptValue::Scalar("\"\"") => "string".to_owned(),
        _ => format!("logic [{}:0]", target.snapshot_width.saturating_sub(1)),
    };
    let id = format!("upf_ret__{index}");
    let path = &target.path;
    let (dimension, selection) = if target.indices.is_empty() {
        ("", id.clone())
    } else {
        let format = vec!["%0d"; target.indices.len()].join("/");
        let indices = target
            .indices
            .iter()
            .map(|index| index.name.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        (
            " [string]",
            format!("{id}[$sformatf(\"{format}\", {indices})]"),
        )
    };
    let store = target.statement(&format!("{selection} = {path}"), guard);
    let CorruptValue::Scalar(corrupt) = target.value else {
        unreachable!()
    };
    let load = target.statement(
        &format!("{path} = {id}_valid ? {selection} : {corrupt}"),
        guard,
    );
    let RetentionEventGlue { sense: save_sense, signal: save_signal, condition: save_condition } = save;
    let RetentionEventGlue { sense: restore_sense, signal: restore_signal, condition: restore_condition } = &restore;
    let save_gate = save_condition
        .map(|c| format!(" && ({c})"))
        .unwrap_or_default();
    let restore_gate = restore_condition
        .map(|c| format!(" && ({c})"))
        .unwrap_or_default();
    let loss = if backup == "1'b1" {
        String::new()
    } else {
        format!("  always @({backup}) if (!({backup})) {id}_valid = 0;\n")
    };
    // IEEE 1801 §6.53.1: when -retention_condition is false while the primary
    // supply is not NORMAL, the retained value is corrupted rather than kept.
    let condition_loss = match retention_condition {
        Some(condition) => format!(
            "  always @({powered} or ({condition})) if (!({powered}) && !({condition})) {id}_valid = 0;\n"
        ),
        None => String::new(),
    };
    // §9.7: a save event in the time step the domain powers down (a
    // testbench that ends the save pulse and then calls `supply_off`) was
    // made while it was on. The power-down block records the value before
    // it corrupts the domain, and such a save takes that copy (waiting one
    // `#0` when it runs first, after the domain's power has already fallen).
    let down = selection.replacen(&id, &format!("{id}_down"), 1);
    let store_down = target.statement(&format!("{selection} = {down}"), guard);
    let capture = format!(
        "{}        {id}_off_at = $realtime;\n",
        target.statement(&format!("{down} = {path}"), guard)
    );
    let mut out = String::new();
    let forced_flag = continuous_level_restore.then(|| format!("  bit {id}_forced = 0;\n"));
    out.push_str(&format!(
        "  {data_type} {id}{dimension};\n  {data_type} {id}_down{dimension};\n  bit {id}_valid = 0;\n  realtime {id}_off_at = -1.0;\n{}{loss}{condition_loss}",
        forced_flag.unwrap_or_default()
    ));
    // IEEE 1801 §9.7: an event outside the powered window or with the
    // retention supply off cannot capture or restore state; report it instead
    // of silently dropping it. For a level-sensitive save the save event is
    // the trailing edge of the active level in every revision.
    // An edge at time 0 is the save signal's initialization, not an event.
    out.push_str(&format!(
        "  always @({} {save_signal}) begin\n    if ({powered} && ({backup}){save_gate}) begin\n{store}      {id}_valid = 1;\n    end else begin\n      if ({id}_off_at != $realtime) #0;\n      if ({id}_off_at == $realtime && ({backup}){save_gate}) begin\n{store_down}        {id}_valid = 1;\n      end else begin\n        if (!({powered}){save_gate}) {id}_valid = 0;\n        if ($time != 0{save_gate}) $display(\"[UPF] Warning: Time: %0t, retention '{name}': save event with the domain powered %b and the retention supply %b\", $time, {powered}, {backup});\n      end\n    end\n  end\n",
        save_sense.edge()
    ));
    if continuous_level_restore
        && let RetentionSense::Level { active, .. } = restore_sense
    {
        // IEEE 1801-2024 §6.53: a level-sensitive restore has both leading
        // and trailing events and the restore operation is continuous
        // throughout the restore period. Force the retained value while the
        // restore level is active; releasing only when the domain is powered
        // avoids fighting the domain's own power-down corruption force.
        // Only force once a save has occurred: for a single-control
        // retention cell the save trailing edge and the restore leading edge
        // are the same transition, so forcing an invalid backup first would
        // destroy the value the save event is about to capture.
        // `#0` orders the force/release after the active-region domain
        // release/corruption force on power-up; when power goes OFF the
        // retention force is dropped without releasing the domain's force.
        let restore_body = target.statement(&format!("force {path} = {selection}"), guard);
        let release_body = target.statement(&format!("release {path}"), guard);
        out.push_str(&format!(
            "  always @* begin\n    if (({powered}) && ({backup}) && ({id}_valid) && ({restore_signal} === {active}){restore_gate}) begin\n      #0;\n{restore_body}      {id}_forced = 1;\n    end else if ({id}_forced) begin\n      if ({powered}) begin\n        #0;\n{release_body}      end\n      {id}_forced = 0;\n    end\n  end\n"
        ));
    } else {
        // IEEE 1801-2009/2013/2015/2018 §6.47/§6.50: a level-sensitive
        // restore occurs on the trailing edge of the active level.
        out.push_str(&format!(
            "  always @({} {restore_signal}) begin\n    if ({powered} && ({backup}){restore_gate}) begin\n{load}    end else if ({id}_valid) begin\n      $display(\"[UPF] Warning: Time: %0t, retention '{name}': restore event with the domain powered %b and the retention supply %b\", $time, {powered}, {backup});\n    end\n  end\n",
            restore_sense.edge()
        ));
    }
    (out, capture)
}

/// IEEE 1801 §6.41 `-clamp_value latch`: a keeper cell holds the value the
/// isolated port had when isolation was applied, rather than following a
/// powered-down driver. The glue samples the port into a per-lane register and
/// forces the port to that register; the register is re-sampled on the next
/// activation, so a release followed by a fresh assertion picks up the new
/// driver value.
/// IEEE 1801 §9.8: a latch isolation cell samples the live driver, or the
/// asynchronous set/reset value when that control is asserted.
fn isolation_latch(
    target: &CorruptSignal,
    index: usize,
    guard: Option<&str>,
    async_ctrl: Option<(&str, &str, &str)>,
) -> (String, String) {
    let id = format!("upf_iso__{index}");
    let data_type = format!("logic [{}:0]", target.snapshot_width.saturating_sub(1));
    let (dimension, selection) = if target.indices.is_empty() {
        ("", id.clone())
    } else {
        let format = vec!["%0d"; target.indices.len()].join("/");
        let indices = target
            .indices
            .iter()
            .map(|index| index.name.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        (
            " [string]",
            format!("{id}[$sformatf(\"{format}\", {indices})]"),
        )
    };
    let path = &target.path;
    let capture_expr = match async_ctrl {
        Some((sig, active, value)) => format!("({sig} === {active}) ? {value} : {path}"),
        None => path.clone(),
    };
    let capture = target.statement(&format!("{selection} = {capture_expr}"), guard);
    let hold = target.statement(&format!("force {path} = {selection}"), guard);
    (
        format!("  {data_type} {id}{dimension};\n"),
        format!("{capture}{hold}"),
    )
}

fn within_element(signal: &str, element: &str) -> bool {
    element.is_empty()
        || signal == element
        || signal.strip_prefix(element).is_some_and(|tail| tail.starts_with(['.', '[']))
}

/// IEEE 1801 §5.7.4.3 option-based precedence for isolation strategies.
fn isolation_option_rank(args: &Args, disabled: bool) -> u8 {
    if disabled {
        return 0;
    }
    match (
        args.opts.contains_key("source"),
        args.opts.contains_key("sink"),
    ) {
        (true, true) => 1,
        (true, false) | (false, true) => 2,
        (false, false) => 3,
    }
}

/// IEEE 1801 §5.7.4.2 granularity rank for a strategy's selectors. Smaller
/// numbers have higher precedence: 0 = part of a multi-bit port, 1 = whole
/// port, 2 = instance, 3 = domain (no explicit elements).
fn strategy_granularity(elements: &[String], scope: &str) -> u8 {
    if elements.is_empty() {
        return 3;
    }
    let base = scope.trim_matches('/');
    elements
        .iter()
        .map(|element| {
            let element = element.trim_matches('/');
            let rel = if base.is_empty() {
                element
            } else {
                element.strip_prefix(base).unwrap_or(element).trim_start_matches('/')
            };
            if rel.is_empty() {
                3
            } else if rel.contains('[') {
                0
            } else if rel.contains('/') {
                1
            } else {
                2
            }
        })
        .min()
        .unwrap_or(3)
}

/// Granularity of an element selector list against one concrete target port.
/// `port_path` and `inst_path` are the target's dot- or slash-separated paths;
/// `None` means the selector list does not match this target at all.
fn target_granularity(elements: &[String], port_path: &str, inst_path: &str) -> Option<u8> {
    if elements.is_empty() {
        return Some(3);
    }
    let mut best = None;
    for element in elements {
        let trimmed = element.trim_matches('/');
        if trimmed.is_empty() {
            continue;
        }
        for selector in [trimmed.to_string(), trimmed.replace('/', ".")] {
            let is_part = selector.contains('[');
            for port in [
                port_path.trim_matches('/').to_string(),
                port_path.trim_matches('/').replace('/', "."),
            ] {
                // A whole-port selector must name that port exactly (or a
                // part-select of it); an instance selector is not a port match.
                let exact = port == selector
                    || port
                        .strip_prefix(&selector)
                        .is_some_and(|tail| tail.starts_with('['));
                if exact {
                    let level = if is_part { 0 } else { 1 };
                    best = Some(best.map_or(level, |b: u8| b.min(level)));
                }
            }
            for inst in [
                inst_path.trim_matches('/').to_string(),
                inst_path.trim_matches('/').replace('/', "."),
            ] {
                if within_element(&inst, &selector) {
                    best = Some(best.map_or(2, |b: u8| b.min(2)));
                }
            }
        }
    }
    best
}

/// Expand §6.54 named retention lists before hierarchical include/exclude
/// selection. A bounded recursion keeps a malformed cyclic list loadable.
fn expand_retention_selectors(
    elements: &[String],
    lists: &HashMap<String, Vec<String>>,
) -> Vec<String> {
    fn expand(
        element: &str,
        lists: &HashMap<String, Vec<String>>,
        depth: usize,
        out: &mut Vec<String>,
    ) {
        if let Some(elements) = lists.get(element)
            && depth <= lists.len()
        {
            for element in elements {
                expand(element, lists, depth + 1, out);
            }
        } else if !out.iter().any(|existing| existing == element) {
            out.push(element.to_string());
        }
    }
    let mut out = Vec::new();
    for element in elements {
        expand(element, lists, 0, &mut out);
    }
    out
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
    site_params: UpfParams,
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

    /// IEEE 1801 §9.7: a saved value has the width of the retained storage.
    /// Type references inside a packed aggregate use the aggregate's scope.
    fn snapshot_width(
        &self,
        scope: TypedefScope<'a>,
        ty: &DataType,
        params: Option<&UpfParams>,
        depth: usize,
    ) -> u32 {
        fn collect<'a>(
            design: &Design<'a>,
            scope: TypedefScope<'a>,
            ty: &DataType,
            params: Option<&UpfParams>,
            widths: &mut crate::hasher::HashMap<String, u32>,
            depth: usize,
        ) {
            if depth >= 32 {
                return;
            }
            match ty {
                DataType::TypeReference { name, .. } => {
                    if let Some((td, owner)) = design.resolve_typedef(scope, name) {
                        let width = design.snapshot_width(owner, &td.data_type, params, depth + 1);
                        widths.insert(name.qualified(), width);
                    }
                }
                DataType::Struct(su) => {
                    for member in &su.members {
                        collect(design, scope, &member.data_type, params, widths, depth + 1);
                    }
                }
                DataType::Enum(en) => {
                    if let Some(base) = &en.base_type {
                        collect(design, scope, base, params, widths, depth + 1);
                    }
                }
                _ => {}
            }
        }
        let mut widths = crate::hasher::HashMap::default();
        collect(self, scope, ty, params, &mut widths, depth);
        crate::elaborate::resolve_type_width(ty, params, Some(&widths)).max(1)
    }
    fn scoped_items(
        items: &'a [ModuleItem],
        scope: &str,
        inherited: &UpfParams,
        module_scope: bool,
        visit: &mut impl FnMut(&'a ModuleItem, &str, &UpfParams),
    ) {
        use crate::elaborate::{
            GENERATE_FOR_LIMIT, const_eval_i64_with_params as fold, generate_for_next,
        };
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
                    for _ in 0..GENERATE_FOR_LIMIT {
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
                                site_params: params.clone(),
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
        corrupt_decl(
            self,
            TypedefScope::Module(m),
            None,
            path,
            &m.name.name,
            dims,
            dt,
            &[],
            &[],
            &mut targets,
            0,
        );
        targets
    }

    fn generated_actual(
        &self,
        module: &'a ModuleDeclaration,
        params: &UpfParams,
        instance: &str,
        owner_path: &str,
        actual: &str,
        select: &str,
    ) -> Vec<CorruptSignal> {
        let make_target = |path: String| CorruptSignal {
            path: format!("{path}{select}"),
            model: String::new(),
            value: CorruptValue::Scalar("'x"),
            indices: Vec::new(),
            snapshot_width: 1,
            retention_storage: false,
            pass_through: None,
        };
        let Some((instance_scope, _)) = instance.rsplit_once('.') else {
            let path = Self::child_path(owner_path, actual);
            return if select.is_empty() {
                self.isolation_targets(module, actual, &path)
            } else {
                vec![make_target(path)]
            };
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
            if !select.is_empty() {
                return vec![make_target(path)];
            }
            let mut targets = Vec::new();
            corrupt_decl(
                self,
                TypedefScope::Module(module),
                Some(params),
                &path,
                &module.name.name,
                dims,
                Some(data_type),
                &[],
                &[],
                &mut targets,
                0,
            );
            targets
        } else {
            let path = Self::child_path(owner_path, actual);
            if select.is_empty() {
                self.isolation_targets(module, actual, &path)
            } else {
                vec![make_target(path)]
            }
        }
    }

    /// `prefix.name`, or `name` when `prefix` is empty. The glue sits in the
    /// root module, so with the root as the UPF scope (`-elements {.}`) a
    /// signal is named by itself; joining the empty prefix gave `.clk`, which
    /// the glue parse rejected (IEEE 1801 §6.20).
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
        let first_target = out.len();
        let mut driven = crate::hasher::HashSet::default();
        let mut declared = crate::hasher::HashSet::default();
        let mut continuous = Vec::new();

        // Only a whole object is driven by a claim on its name. A select of
        // a packed variable must not make all its other bits non-retention_storage.
        fn whole_name(expr: &crate::ast::expr::Expression) -> Option<String> {
            match &expr.kind {
                ExprKind::Ident(h)
                    if h.root.is_none() && h.path.iter().all(|seg| seg.selects.is_empty()) =>
                {
                    Some(h.path.iter().map(|seg| seg.name.name.as_str()).collect::<Vec<_>>().join("."))
                }
                ExprKind::MemberAccess(member) => {
                    Some(Design::child_path(&whole_name(&member.expr)?, &member.member.name))
                }
                ExprKind::Paren(inner) => whole_name(inner),
                _ => None,
            }
        }
        fn visit_targets(expr: &crate::ast::expr::Expression, visit: &mut impl FnMut(String)) {
            match &expr.kind {
                ExprKind::Concatenation(parts) => {
                    for part in parts {
                        visit_targets(part, visit);
                    }
                }
                _ => {
                    if let Some(name) = whole_name(expr) {
                        visit(name);
                    }
                }
            }
        }

        let inputs = Self::input_ports(m);
        let mut push_decl = |params: &UpfParams,
                         scope: &str,
                         name: &str,
                         dims: &'a [UnpackedDimension],
                         dt: Option<&'a DataType>,
                         out: &mut Vec<CorruptSignal>| {
            let path = Self::child_path(&Self::child_path(prefix, scope), name);
            declared.insert(path.clone());
            if !scope.is_empty() || !inputs.iter().any(|i| i == name) {
                corrupt_decl(
                    self,
                    TypedefScope::Module(m),
                    Some(params),
                    &path,
                    &m.name.name,
                    dims,
                    dt,
                    skip,
                    &[],
                    out,
                    0,
                );
            }
        };
        if let PortList::Ansi(ps) = &m.ports {
            let mut last = None;
            let mut data_type = None;
            let mut is_net = false;
            for p in ps {
                if p.direction.is_some() {
                    last = p.direction;
                    data_type = p.data_type.as_ref();
                    is_net = p.net_type.is_some()
                        || (!p.var_kw && matches!(data_type, None | Some(DataType::Implicit { .. })));
                } else if p.data_type.is_some() || p.net_type.is_some() || p.var_kw {
                    data_type = p.data_type.as_ref();
                    is_net = p.net_type.is_some()
                        || (!p.var_kw && matches!(data_type, None | Some(DataType::Implicit { .. })));
                }
                if matches!(last, Some(PortDirection::Output)) {
                    push_decl(params, "", &p.name.name, &p.dimensions, data_type, out);
                    if is_net {
                        driven.insert(Self::child_path(prefix, &p.name.name));
                    }
                }
            }
        }
        Self::scoped_items(&m.items, "", params, true, &mut |it, scope, params| {
            match it {
                ModuleItem::NetDeclaration(nd) => {
                    for d in &nd.declarators {
                        driven.insert(Self::child_path(
                            &Self::child_path(prefix, scope),
                            &d.name.name,
                        ));
                        // IEEE 1800 §6.7. A net initializer is a continuous driver.
                        if let Some(rhs) = &d.init {
                            continuous.push((scope.to_owned(), d.name.name.to_string(), whole_name(rhs)));
                        }
                        push_decl(
                            params,
                            scope,
                            &d.name.name,
                            &d.dimensions,
                            Some(&nd.data_type),
                            out,
                        );
                    }
                }
                ModuleItem::DataDeclaration(dd) => {
                    for d in &dd.declarators {
                        push_decl(
                            params,
                            scope,
                            &d.name.name,
                            &d.dimensions,
                            Some(&dd.data_type),
                            out,
                        );
                    }
                }
                ModuleItem::ContinuousAssign(assign) => {
                    for (lhs, rhs) in &assign.assignments {
                        let source = whole_name(lhs).and_then(|_| whole_name(rhs));
                        visit_targets(lhs, &mut |name| {
                            continuous.push((scope.to_owned(), name, source.clone()));
                        });
                    }
                }
                ModuleItem::PortDeclaration(pd) if pd.direction == PortDirection::Output => {
                    for d in &pd.declarators {
                        if pd.net_type.is_some() {
                            driven.insert(Self::child_path(
                                &Self::child_path(prefix, scope),
                                &d.name.name,
                            ));
                        }
                        push_decl(
                            params,
                            scope,
                            &d.name.name,
                            &d.dimensions,
                            Some(&pd.data_type),
                            out,
                        );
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
        let mut sources = HashMap::new();
        for (mut scope, name, source) in continuous {
            let source = source.map(|name| Self::child_path(&Self::child_path(prefix, &scope), &name));
            let root = name.split('.').next().unwrap_or(&name);
            loop {
                let qualified_scope = Self::child_path(prefix, &scope);
                if declared.contains(&Self::child_path(&qualified_scope, root)) {
                    let path = Self::child_path(&qualified_scope, &name);
                    // Multiple drivers are not a transparent connection.
                    sources.entry(path.clone()).and_modify(|s| *s = None).or_insert(source);
                    driven.insert(path);
                    break;
                }
                if scope.is_empty() {
                    break;
                }
                scope.truncate(scope.rfind('.').unwrap_or(0));
            }
        }
        // Driven signals can still be corrupted while power is off. Once
        // power returns their drivers compute the value (IEEE 1801 §6.49).
        for target in &mut out[first_target..] {
            if target.model.is_empty() {
                target.model = m.name.name.clone();
            }
            let path = &target.path;
            if driven.contains(path)
                || path
                    .match_indices(['.', '['])
                    .any(|(end, _)| driven.contains(&path[..end]))
            {
                target.retention_storage = false;
                if let Some(source) = sources.remove(path) {
                    target.pass_through = source;
                }
            }
        }
    }

    /// Parent-side net and constant lane selection connected to an output.
    fn port_actual(
        hi: &crate::ast::decl::HierarchicalInstance,
        sub: &ModuleDeclaration,
        port: &str,
        params: &UpfParams,
    ) -> Option<(String, String)> {
        use crate::ast::expr::{Expression, RangeKind};
        use crate::elaborate::const_eval_i64_with_params as fold;

        fn output_net(expr: &Expression, params: &UpfParams) -> Option<(String, String)> {
            let evaluate = |expr| fold(expr, Some(params));
            match &expr.kind {
                ExprKind::Ident(h) if h.root.is_none() && h.path.len() == 1 => {
                    let segment = &h.path[0];
                    let mut suffix = String::new();
                    for select in &segment.selects {
                        let text = match &select.kind {
                            ExprKind::Range(left, right) => {
                                format!("[{}:{}]", evaluate(left)?, evaluate(right)?)
                            }
                            _ => format!("[{}]", evaluate(select)?),
                        };
                        suffix.push_str(&text);
                    }
                    Some((segment.name.name.clone(), suffix))
                }
                ExprKind::Index { expr, index } => {
                    let (name, suffix) = output_net(expr, params)?;
                    Some((name, format!("{suffix}[{}]", evaluate(index)?)))
                }
                ExprKind::RangeSelect(sel) => {
                    let (name, suffix) = output_net(&sel.expr, params)?;
                    let op = match &sel.kind {
                        RangeKind::Constant => ":",
                        RangeKind::IndexedUp => " +: ",
                        RangeKind::IndexedDown => " -: ",
                    };
                    Some((name, format!("{suffix}[{}{op}{}]", evaluate(&sel.left)?, evaluate(&sel.right)?)))
                }
                _ => None,
            }
        }

        let order = Self::port_order(sub);
        let wildcard = hi
            .connections
            .iter()
            .any(|c| matches!(c, PortConnection::Wildcard));
        for (idx, c) in hi.connections.iter().enumerate() {
            let expr = match c {
                PortConnection::Wildcard => continue,
                PortConnection::Named {
                    name,
                    expr,
                    implicit,
                } if name.name == port => {
                    if *implicit {
                        return Some((port.to_owned(), String::new()));
                    }
                    expr.as_deref()?
                }
                PortConnection::NamedIdent { name, actual, .. } if name.name == port => {
                    return Some((actual.name.clone(), String::new()));
                }
                PortConnection::Ordered(e) if order.get(idx).is_some_and(|n| n == port) => {
                    e.as_deref()?
                }
                _ => continue,
            };
            return output_net(expr, params);
        }
        wildcard.then(|| (port.to_owned(), String::new()))
    }
}

// ---------------------------------------------------------------------------
// Generation
// ---------------------------------------------------------------------------

fn mangle(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

fn sv_str(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

/// Rewrite the bare identifiers of a UPF boolean expression
/// (`-save_condition`, `-restore_condition`) so it reads the scope-relative
/// signals of the generated glue. Sized literals (`1'b0`) and numeric literals
/// are kept.
fn scope_expression(expr: &str, hier: &impl Fn(&str) -> String) -> String {
    let mut out = String::new();
    let mut token = String::new();
    let mut prev = '\0';
    for c in expr.chars() {
        if c.is_alphanumeric() || c == '_' || c == '$' || c == '.' {
            token.push(c);
        } else {
            flush_identifier(&mut token, &mut out, prev, hier);
            out.push(c);
        }
        prev = c;
    }
    flush_identifier(&mut token, &mut out, prev, hier);
    out
}

fn flush_identifier(
    token: &mut String,
    out: &mut String,
    prev: char,
    hier: &impl Fn(&str) -> String,
) {
    if token.is_empty() {
        return;
    }
    let text = std::mem::take(token);
    let literal = prev == '\'' || text.chars().all(|c| c.is_ascii_digit() || c == '.');
    if literal {
        out.push_str(&text);
    } else {
        out.push_str(&hier(&text));
    }
}

/// Prefer a scoped or exact name, then an unambiguous unqualified name.
fn resolve_upf_name<'a, T>(
    name: &str,
    scope: Option<&str>,
    items: impl Iterator<Item = (&'a str, T)> + Clone,
) -> Option<T> {
    let absolute = name.starts_with('/');
    let name = name.trim_start_matches('/');
    if !absolute && !name.contains('/') && let Some(scope) = scope {
        let scoped = format!("{scope}/{name}");
        if let Some((_, value)) = items.clone().find(|(key, _)| *key == scoped) {
            return Some(value);
        }
    }
    if let Some((_, value)) = items.clone().find(|(key, _)| *key == name) {
        return Some(value);
    }
    if absolute || name.contains('/') {
        return None;
    }
    let mut matches = items.filter(|(key, _)| key.rsplit('/').next() == Some(name));
    let (_, value) = matches.next()?;
    matches.next().is_none().then_some(value)
}

/// The supply set a domain handle names: its own primary supply set.
fn domain_supply_set<'a>(model: &'a Model, domain: &Domain) -> Option<&'a SupplySet> {
    let key = domain.primary_supply_set.as_ref()?;
    let scope = domain.name.rsplit_once('/').map(|(scope, _)| scope);
    model.supply_set_named(key, scope).map(|(_, set)| set)
}

/// Resolve one operand of a `-supply_expr` (`power`, `ground`,
/// `PD.primary.power`, `SS.power`, `VDD`) to the supply net it reads
/// (IEEE 1801 §6.5 with the §6.10 supply-set handle functions).
fn supply_operand_net(
    model: &Model,
    domain: &Domain,
    operand: &str,
    net_of: &impl Fn(&str) -> Option<String>,
) -> Option<String> {
    let set = domain_supply_set(model, domain);
    let power = domain
        .power
        .clone()
        .or_else(|| set.and_then(|s| s.power.clone()));
    let ground = domain
        .ground
        .clone()
        .or_else(|| set.and_then(|s| s.ground.clone()));
    supply_operand_net_with(
        model,
        set.map_or(&[][..], |s| s.bias.as_slice()),
        power,
        ground,
        domain.name.rsplit_once('/').map(|(scope, _)| scope),
        operand,
        net_of,
    )
}

/// Resolve one operand of a supply expression whose own supply set provides
/// `own_power`/`own_ground` for the bare `power`/`ground` functions.
fn supply_operand_net_with(
    model: &Model,
    own_bias: &[(String, String)],
    own_power: Option<String>,
    own_ground: Option<String>,
    scope: Option<&str>,
    operand: &str,
    net_of: &impl Fn(&str) -> Option<String>,
) -> Option<String> {
    let bare = operand.to_ascii_lowercase();
    if bare == "power" || bare == "ground" {
        let own = if bare == "power" { own_power } else { own_ground };
        // Keep the declaring port for state lookup. Only the live rail
        // signals use the connected net (IEEE 1801 §6.5).
        return own;
    }
    if let Some((_, net)) = own_bias
        .iter()
        .find(|(role, _)| role.eq_ignore_ascii_case(&bare))
    {
        return net_of(net).or_else(|| Some(net.clone()));
    }
    if let Some(net) = net_of(operand) {
        return Some(net);
    }
    let (owner, function) = operand.rsplit_once('.')?;
    let function = function.to_ascii_lowercase();
    if !matches!(function.as_str(), "power" | "ground")
        && !model
            .supply_sets
            .values()
            .any(|set| set.bias.iter().any(|(role, _)| role.eq_ignore_ascii_case(&function)))
    {
        return None;
    }
    // Resolve either the explicit set or the domain's primary handle.
    let set = model.resolve_supply_set_in(owner, scope)?;
    let net = if matches!(function.as_str(), "power" | "ground") {
        model.supply_set_rail(&set, function == "power")?
    } else {
        model.supply_set_function(&set, &function)?
    };
    net_of(&net).or(Some(net))
}

/// Rewrite supply-value forms in a power-state expression to parseable tokens.
/// IEEE 1801 §6.5.4 permits `` `{STATE, VOLTAGE} `` (the legacy comma form),
/// `{STATE nom_voltage}` and `{STATE min_voltage max_voltage}` (the 2013
/// voltage-range form); all become `STATE@VOLTAGE` or `STATE@MIN..MAX` so the
/// condition builder checks the voltage too. A bare state name with no voltage
/// leaves the voltage as a don't-care.
fn normalize_state_values(expr: &str) -> String {
    let mut out = String::new();
    let mut chars = expr.chars().peekable();
    while let Some(c) = chars.next() {
        let braced = if c == '`' && chars.peek() == Some(&'{') {
            chars.next();
            true
        } else {
            c == '{'
        };
        if !braced {
            out.push(c);
            continue;
        }
        let mut inner = String::new();
        let mut depth = 1;
        for d in chars.by_ref() {
            match d {
                '{' => {
                    depth += 1;
                    inner.push(d);
                }
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                    inner.push(d);
                }
                _ => inner.push(d),
            }
        }
        let parts: Vec<&str> = if inner.contains(',') {
            inner.split(',').map(str::trim).collect()
        } else {
            inner.split_whitespace().collect()
        };
        let mut parts = parts.into_iter().filter(|p| !p.is_empty());
        let Some(state) = parts.next() else {
            continue;
        };
        out.push_str(state);
        match (parts.next(), parts.next(), parts.next()) {
            (Some(min), Some(max), None) => {
                out.push('@');
                out.push_str(min);
                out.push_str("..");
                out.push_str(max);
            }
            (Some(voltage), None, _) => {
                out.push('@');
                out.push_str(voltage);
            }
            _ => {}
        }
    }
    out
}

/// Translate a `-supply_expr` / `-logic_expr` into an SV condition following
/// IEEE 1801 §5.4. `operand` resolves a supply reference, `condition` turns
/// (net, value) into the predicate for that value, `voltage` returns the SV
/// voltage field of a supply reference (for supply expressions), and `simple`
/// evaluates an object name standing alone as a simple expression.
fn supply_expr_predicate(
    expr: &str,
    operand: &impl Fn(&str) -> Option<String>,
    simple: &impl Fn(&str) -> Result<String, String>,
    condition: &impl Fn(&str, &str) -> Result<String, String>,
    voltage: &impl Fn(&str) -> Option<String>,
) -> Result<String, String> {
    let expr = normalize_state_values(expr);
    let mut tokens: Vec<String> = Vec::new();
    let chars: Vec<char> = expr.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
        } else if c == '(' || c == ')' {
            tokens.push(c.to_string());
            i += 1;
        } else if c == '~' {
            // IEEE 1801 §5.4 accepts `!` or `~` as the negation operator.
            tokens.push("!".to_string());
            i += 1;
        } else if matches!(c, '=' | '!' | '&' | '|' | '<' | '>') {
            let mut op = c.to_string();
            i += 1;
            if c == '!' && i < chars.len() && chars[i] == '=' {
                // IEEE 1801 §5.4: `!=` is a relational operator, not `!`
                // followed by `=`.
                op.push('=');
                i += 1;
            } else if i < chars.len() && chars[i] == c {
                op.push(c);
                i += 1;
            } else if matches!(c, '<' | '>') && i < chars.len() && chars[i] == '=' {
                op.push('=');
                i += 1;
            }
            tokens.push(op);
        } else if c == '^' {
            tokens.push("^".to_string());
            i += 1;
        } else {
            let mut word = String::new();
            while i < chars.len()
                && !chars[i].is_whitespace()
                && !"()=!&|~<>^".contains(chars[i])
            {
                word.push(chars[i]);
                i += 1;
            }
            tokens.push(word);
        }
    }

    type Resolver<'a> = (
        &'a dyn Fn(&str) -> Option<String>,
        &'a dyn Fn(&str) -> Result<String, String>,
        &'a dyn Fn(&str, &str) -> Result<String, String>,
        &'a dyn Fn(&str) -> Option<String>,
    );

    fn level(
        tokens: &[String],
        pos: &mut usize,
        ops: &[&str],
        next: fn(&[String], &mut usize, Resolver<'_>) -> Result<String, String>,
        r: Resolver<'_>,
    ) -> Result<String, String> {
        let mut parts = vec![next(tokens, pos, r)?];
        while ops.contains(&tokens.get(*pos).map(String::as_str).unwrap_or("")) {
            let op = tokens[*pos].clone();
            *pos += 1;
            parts.push(next(tokens, pos, r)?);
            let right = parts.pop().unwrap();
            let left = parts.pop().unwrap();
            parts.push(format!("({left} {op} {right})"));
        }
        Ok(parts.remove(0))
    }

    fn parse_or(tokens: &[String], pos: &mut usize, r: Resolver<'_>) -> Result<String, String> {
        level(tokens, pos, &["||"], parse_and, r)
    }
    fn parse_and(tokens: &[String], pos: &mut usize, r: Resolver<'_>) -> Result<String, String> {
        level(tokens, pos, &["&&"], parse_bit_or, r)
    }
    fn parse_bit_or(tokens: &[String], pos: &mut usize, r: Resolver<'_>) -> Result<String, String> {
        level(tokens, pos, &["|"], parse_bit_xor, r)
    }
    fn parse_bit_xor(tokens: &[String], pos: &mut usize, r: Resolver<'_>) -> Result<String, String> {
        level(tokens, pos, &["^"], parse_bit_and, r)
    }
    fn parse_bit_and(tokens: &[String], pos: &mut usize, r: Resolver<'_>) -> Result<String, String> {
        level(tokens, pos, &["&"], parse_unary, r)
    }

    /// IEEE 1801 §5.4: a simple expression is an optional `!`/`~` followed by
    /// a single object name, or a parenthesized Boolean expression.
    fn parse_unary(tokens: &[String], pos: &mut usize, r: Resolver<'_>) -> Result<String, String> {
        match tokens.get(*pos).map(String::as_str) {
            Some("!") => {
                *pos += 1;
                let negated_simple = match (
                    tokens.get(*pos).map(String::as_str),
                    tokens.get(*pos + 1).map(String::as_str),
                ) {
                    (Some(word), Some(op))
                        if word != "("
                            && word != "!"
                            && word != ")"
                            && !["==", "!=", "<", "<=", ">", ">="].contains(&op) =>
                    {
                        let word = tokens[*pos].clone();
                        *pos += 1;
                        Some(r.1(&word)?)
                    }
                    _ => None,
                };
                Ok(match negated_simple {
                    Some(pred) => format!("!({pred})"),
                    None => format!("!({})", parse_unary(tokens, pos, r)?),
                })
            }
            Some("(") => {
                *pos += 1;
                let inner = parse_or(tokens, pos, r)?;
                if tokens.get(*pos).map(String::as_str) != Some(")") {
                    return Err("unbalanced parentheses".into());
                }
                *pos += 1;
                Ok(format!("({inner})"))
            }
            Some(")") | None => Err("missing operand".into()),
            Some(_) => {
                let left = tokens[*pos].clone();
                *pos += 1;
                let Some(op) = tokens.get(*pos).map(String::as_str) else {
                    return r.1(&left);
                };
                if !["==", "!=", "<", "<=", ">", ">="].contains(&op) {
                    return Err(format!("unsupported operator '{op}' after '{left}'"));
                }
                let op = op.to_string();
                *pos += 1;
                let Some(right) = tokens.get(*pos).cloned() else {
                    return Err(format!("missing value after '{left}{op}'"));
                };
                *pos += 1;
                // `<object>.voltage` / `<object>.state` field references
                // (IEEE 1801 §5.4 example). Other dotted names are ordinary
                // hierarchical supply-set handle functions such as
                // `PD.primary.power`.
                if let Some((base, field)) = left
                    .rsplit_once('.')
                    .filter(|(_, field)| matches!(*field, "voltage" | "state"))
                {
                    let net = r.0(base.trim())
                        .ok_or_else(|| format!("cannot resolve supply reference '{left}'"))?;
                    if field == "state" && matches!(op.as_str(), "==" | "!=") {
                        let cond = r.2(&net, &right)?;
                        return Ok(if op == "!=" { format!("!({cond})") } else { cond });
                    }
                    let sv = r.3(base.trim())
                        .ok_or_else(|| format!("cannot compare '{left}' in this expression"))?;
                    let other = right
                        .strip_suffix(".voltage")
                        .and_then(|base| r.3(base.trim()))
                        .unwrap_or(right);
                    return Ok(format!("({sv} {op} {other})"));
                }
                let net = r.0(&left)
                    .ok_or_else(|| format!("cannot resolve supply reference '{left}'"))?;
                if matches!(op.as_str(), "==" | "!=") {
                    let cond = r.2(&net, &right)?;
                    return Ok(if op == "!=" { format!("!({cond})") } else { cond });
                }
                // Relational comparisons of a supply value use its voltage.
                let sv = r.3(&left)
                    .ok_or_else(|| format!("cannot compare '{left}' with '{op}'"))?;
                let other = right
                    .strip_suffix(".voltage")
                    .and_then(|base| r.3(base.trim()))
                    .unwrap_or(right);
                Ok(format!("({sv} {op} {other})"))
            }
        }
    }

    let r: Resolver<'_> = (operand, simple, condition, voltage);
    let mut pos = 0;
    let predicate = parse_or(&tokens, &mut pos, r)?;
    if pos != tokens.len() {
        return Err(format!("unexpected '{}'", tokens[pos]));
    }
    Ok(predicate)
}

/// Length of a Verilog numeric literal starting at `chars[i]`, such as
/// `1'b1`, `2'b10`, `32'hff`, `'0` or `1'bx`. Control expressions in UPF
/// (§6.22) are HDL Boolean expressions, so these are constants, not control
/// port names.
fn sv_literal_len(chars: &[char], i: usize) -> Option<usize> {
    let mut j = i;
    while j < chars.len() && chars[j].is_ascii_digit() {
        j += 1;
    }
    let has_size = j > i;
    if j < chars.len() && chars[j] == '\'' {
        j += 1;
        if j < chars.len() && matches!(chars[j], 's' | 'S') {
            j += 1;
        }
        let base = *chars.get(j)?;
        if !has_size && matches!(base, '0' | '1' | 'x' | 'X' | 'z' | 'Z') {
            return Some(j + 1 - i);
        }
        if !matches!(base, 'b' | 'B' | 'o' | 'O' | 'd' | 'D' | 'h' | 'H') {
            return None;
        }
        j += 1;
        let start = j;
        while j < chars.len()
            && (chars[j].is_ascii_alphanumeric() || matches!(chars[j], '_' | 'x' | 'X' | 'z' | 'Z' | '?'))
        {
            j += 1;
        }
        return (j > start).then_some(j - i);
    }
    has_size.then_some(j - i)
}

fn is_sv_literal(s: &str) -> bool {
    let chars: Vec<char> = s.chars().collect();
    sv_literal_len(&chars, 0) == Some(chars.len())
}

/// Translate a UPF `-on_state` boolean (`!ctrl_alu_sd`, `a && !b`) into SV,
/// mapping control port names to their hierarchical signals.
fn bool_expr(
    expr: &str,
    ctrl: &HashMap<String, String>,
    warnings: &mut Vec<String>,
) -> (String, String) {
    let mut out = String::new();
    let mut unknown = Vec::new();
    let chars: Vec<char> = expr.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if let Some(len) = sv_literal_len(&chars, i) {
            out.extend(&chars[i..i + len]);
            i += len;
        } else if c.is_alphanumeric() || c == '_' {
            let mut j = i + 1;
            while j < chars.len() && (chars[j].is_alphanumeric() || chars[j] == '_') {
                j += 1;
            }
            let word: String = chars[i..j].iter().collect();
            if let Some(sig) = ctrl.get(&word) {
                out.push_str(sig);
                let condition = format!("(^{sig} === 1'bx)");
                if !unknown.contains(&condition) {
                    unknown.push(condition);
                }
            } else if word.chars().all(|c| c.is_ascii_digit()) {
                out.push_str(&word);
            } else {
                warnings.push(format!(
                    "power switch state uses unknown control port '{word}'"
                ));
                out.push_str("1'bx");
                unknown.push("1'b1".into());
            }
            i = j;
        } else {
            out.push(c);
            i += 1;
        }
    }
    (
        out,
        if unknown.is_empty() {
            "1'b0".into()
        } else {
            unknown.join(" || ")
        },
    )
}

fn unique_glue_name(
    used: &mut crate::hasher::HashSet<String>,
    base: &str,
    suffixes: &[&str],
) -> String {
    for index in 0.. {
        let candidate = if index == 0 {
            base.to_owned()
        } else {
            format!("{base}__{index}")
        };
        let names: Vec<_> = suffixes
            .iter()
            .map(|suffix| format!("{candidate}{suffix}"))
            .collect();
        if names.iter().all(|name| !used.contains(name)) {
            used.extend(names);
            return candidate;
        }
    }
    unreachable!()
}

struct Glue {
    package: String,
    items: String,
    report: Vec<String>,
    isolated_ports: crate::hasher::HashSet<String>,
}

/// IEEE 1801-2024 Annex A.12/A.12.1: a compact native HDL information
/// model. Handles are stable integers, so object properties and iterator
/// state work without a simulator-specific class ABI.
fn information_model_package(
    model: &Model,
    top_name: &str,
    emitted: &[String],
    root: &str,
    has_pst: impl Fn(&str) -> bool,
) -> String {
    const NAME: i64 = 1;
    const CREATION_SCOPE: i64 = 2;
    const CURRENT_VALUE: i64 = 3;
    const VOLTAGE: i64 = 11;
    let mut objects: Vec<(i64, &str, String, String)> = Vec::new();
    let mut states: Vec<(i64, i64, String, String)> = Vec::new();
    let mut type_cases = String::new();
    let mut path_cases = String::new();
    let mut string_cases = String::new();
    let mut real_cases = String::new();
    let mut int_cases = String::new();
    let mut state_counts = String::new();
    let mut next_id = 1000_i64;
    let mut add_object = |class: &'static str,
                          upf_name: &str,
                          current: Option<String>,
                          state_names: Vec<String>,
                          objects: &mut Vec<(i64, &'static str, String, String)>,
                          states: &mut Vec<(i64, i64, String, String)>,
                          type_cases: &mut String,
                          path_cases: &mut String,
                          string_cases: &mut String,
                          int_cases: &mut String,
                          state_counts: &mut String| {
        let id = next_id;
        next_id += 1000;
        let pathname = format!("{root}/{}", upf_name.trim_start_matches('/'));
        let scope = pathname.rsplit_once('/').map_or(root, |(prefix, _)| prefix);
        objects.push((id, class, upf_name.to_string(), pathname.clone()));
        type_cases.push_str(&format!("      {id}: return {class};\n"));
        path_cases.push_str(&format!("      {id}: return \"{}\";\n", sv_str(&pathname)));
        string_cases.push_str(&format!(
            "      {}: return \"{}\";\n      {}: return \"{}\";\n",
            id * 1000 + NAME,
            sv_str(upf_name),
            id * 1000 + CREATION_SCOPE,
            sv_str(scope)
        ));
        if let Some(current) = current {
            string_cases.push_str(&format!(
                "      {}: return {current};\n",
                id * 1000 + CURRENT_VALUE
            ));
        }
        state_counts.push_str(&format!(
            "      {}: upf_iter_count = {};\n",
            id,
            state_names.len()
        ));
        for (index, state) in state_names.into_iter().enumerate() {
            let handle = id * 100 + index as i64 + 1;
            states.push((id, handle, state.clone(), upf_name.to_string()));
            type_cases.push_str(&format!("      {handle}: return upfPowerState;\n"));
            path_cases.push_str(&format!(
                "      {handle}: return \"{}::{}\";\n",
                sv_str(&pathname),
                sv_str(&state)
            ));
            string_cases.push_str(&format!(
                "      {}: return \"{}\";\n      {}: return \"{}\";\n",
                handle * 1000 + NAME,
                sv_str(&state),
                handle * 1000 + CREATION_SCOPE,
                sv_str(&pathname)
            ));
            if let Some(current) = emitted.iter().position(|name| name == upf_name).map(|index| {
                format!("({top_name}.upf_ps__{index} == \"{}\")", sv_str(&state))
            }) {
                int_cases.push_str(&format!(
                    "      {}: return {current};\n",
                    handle * 1000 + CURRENT_VALUE
                ));
            }
        }
        id
    };
    for domain in &model.domains {
        let object = &domain.name;
        let current = emitted.iter().position(|name| name == object).map(|index| {
            format!("{top_name}.upf_ps__{index}")
        });
        let names = model
            .state_objects
            .iter()
            .find(|candidate| candidate.object == *object)
            .map(|object| object.states.iter().map(|(name, _)| name.clone()).collect())
            .unwrap_or_else(Vec::new);
        add_object("upfPowerDomain", object, current, names, &mut objects, &mut states, &mut type_cases, &mut path_cases, &mut string_cases, &mut int_cases, &mut state_counts);
    }
    for group in &model.state_groups {
        let current = emitted.iter().position(|name| name == group).map(|index| format!("{top_name}.upf_ps__{index}"));
        let names = model
            .state_objects
            .iter()
            .find(|candidate| candidate.object == *group)
            .map(|object| object.states.iter().map(|(name, _)| name.clone()).collect())
            .unwrap_or_else(Vec::new);
        add_object("upfPowerStateGroup", group, current, names, &mut objects, &mut states, &mut type_cases, &mut path_cases, &mut string_cases, &mut int_cases, &mut state_counts);
    }
    let mut supplies: Vec<_> = model.supply_sets.keys().collect();
    supplies.sort_unstable();
    for supply in supplies {
        let current = emitted.iter().position(|name| name == supply).map(|index| format!("{top_name}.upf_ps__{index}"));
        let names = model
            .state_objects
            .iter()
            .find(|candidate| candidate.object == *supply)
            .map(|object| object.states.iter().map(|(name, _)| name.clone()).collect())
            .unwrap_or_else(Vec::new);
        add_object("upfSupplySet", supply, current, names, &mut objects, &mut states, &mut type_cases, &mut path_cases, &mut string_cases, &mut int_cases, &mut state_counts);
    }
    for pst in &model.psts {
        let names = pst.states.iter().map(|(name, _)| name.clone()).collect();
        let current = has_pst(&pst.name)
            .then(|| format!("UPF::get_pst_state(\"{}\")", sv_str(&pst.name)));
        add_object("upfPowerStateTable", &pst.name, current, names, &mut objects, &mut states, &mut type_cases, &mut path_cases, &mut string_cases, &mut int_cases, &mut state_counts);
    }
    for net_name in &model.nets {
        let id = add_object("upfSupplyNet", net_name, None, Vec::new(), &mut objects, &mut states, &mut type_cases, &mut path_cases, &mut string_cases, &mut int_cases, &mut state_counts);
        let native = format!("{top_name}.upf__{}", mangle(net_name));
        real_cases.push_str(&format!(
            "      {}: return {native}_v;\n",
            id * 1000 + VOLTAGE
        ));
        string_cases.push_str(&format!(
            "      {}: return $sformatf(\"%0.6f\", {native}_v);\n",
            id * 1000 + CURRENT_VALUE
        ));
    }
    let _ = objects;
    let _ = states;
    format!(r#"
  typedef longint upfHandleT;
  typedef enum int {{ upfPowerDomain = 1, upfPowerStateGroup = 2, upfSupplySet = 3, upfPowerStateTable = 4, upfSupplyNet = 5, upfPowerState = 6 }} upfClassIdE;
  typedef enum int {{ UPF_NAME = 1, UPF_CREATION_SCOPE = 2, UPF_CURRENT_VALUE = 3, UPF_POWER_STATES = 10, UPF_VOLTAGE = 11 }} upfPropertyIdE;
  const upfHandleT upf_null = 0;
  // Each traversal owns a cursor, even for the same object and property.
  longint upf_iter_serial = 0;
  longint upf_iter_object[longint];
  longint upf_iter_cursor[longint];
  function automatic upfClassIdE upf_query_object_type(upfHandleT handle);
    case (handle)
{type_cases}      default: begin $error("[UPF] invalid object handle %0d", handle); return upfClassIdE'(0); end
    endcase
  endfunction
  function automatic string upf_query_object_pathname(upfHandleT handle);
    case (handle)
{path_cases}      default: begin $error("[UPF] invalid object handle %0d", handle); return ""; end
    endcase
  endfunction
  function automatic bit upf_object_in_class(upfHandleT handle, upfClassIdE class_id);
    return upf_query_object_type(handle) == class_id;
  endfunction
  function automatic upfHandleT upf_query_object_properties(upfHandleT handle, upfPropertyIdE property_id);
    upfHandleT property_handle;
    property_handle = handle * 1000 + property_id;
    if (property_id == UPF_POWER_STATES) begin
      upf_iter_serial = upf_iter_serial + 1;
      property_handle = 64'd4294967296 + upf_iter_serial;
      upf_iter_object[property_handle] = handle;
      upf_iter_cursor[property_handle] = 0;
    end
    return property_handle;
  endfunction
  function automatic string upf_get_value_str(upfHandleT property_handle);
    case (property_handle)
{string_cases}      default: begin $error("[UPF] invalid or non-string property handle %0d", property_handle); return ""; end
    endcase
  endfunction
  function automatic int upf_get_value_int(upfHandleT property_handle);
    case (property_handle)
{int_cases}      default: begin $error("[UPF] invalid or non-integer property handle %0d", property_handle); return 0; end
    endcase
  endfunction
  function automatic real upf_get_value_real(upfHandleT property_handle);
    case (property_handle)
{real_cases}      default: begin $error("[UPF] invalid or non-real property handle %0d", property_handle); return 0.0; end
    endcase
  endfunction
  function automatic upfHandleT upf_iter_get_next(upfHandleT iter_handle);
    longint object_handle;
    longint cursor;
    longint upf_iter_count;
    if (!upf_iter_cursor.exists(iter_handle)) begin
      if (iter_handle > 64'd4294967296 && iter_handle <= 64'd4294967296 + upf_iter_serial)
        return upf_null;
      $error("[UPF] invalid iterator handle %0d", iter_handle);
      return upf_null;
    end
    object_handle = upf_iter_object[iter_handle];
    cursor = upf_iter_cursor[iter_handle];
    upf_iter_count = 0;
    case (object_handle)
{state_counts}      default: upf_iter_count = 0;
    endcase
    if (cursor >= upf_iter_count) begin
      upf_iter_cursor.delete(iter_handle);
      upf_iter_object.delete(iter_handle);
      return upf_null;
    end
    upf_iter_cursor[iter_handle] = cursor + 1;
    return object_handle * 100 + cursor + 1;
  endfunction
"#)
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
    for (display, path) in &model.load_scopes {
        let target = path.replace('/', ".");
        if design
            .find_instance(scope_mod, &scope_params, &target)
            .is_none()
        {
            warnings.push(format!(
                "load_upf -scope '{display}': instance not found (IEEE 1801 §6.35)"
            ));
        }
    }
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
    // IEEE 1801 §6.56: element rules are more specific than model rules,
    // which in turn are more specific than library/global defaults. Dynamic
    // array selectors stay as simulation predicates until their indices run.
    let mut behavior_rules = model.simstate_behaviors.clone();
    for rule in &mut behavior_rules {
        if let Some(domain) = &rule.domain
            && let Some(domain) = model.domains.iter().find(|d| d.name == *domain)
        {
            rule.elements.extend(domain.elements.iter().cloned());
            rule.exclude_elements.extend(domain.exclude_elements.iter().cloned());
        }
    }
    let simstate_enabled = |target: &CorruptSignal| -> String {
        let mut selected = "1'b1".to_string();
        let mut precedence = -1;
        for rule in &behavior_rules {
            let model_matches = rule.models.is_empty()
                || rule.models.iter().any(|name| *name == target.model);
            let lib_matches = rule.lib.as_ref().is_none_or(|lib| {
                target.model.strip_prefix(lib).is_some_and(|tail| tail.starts_with('.'))
            });
            if !model_matches || !lib_matches {
                continue;
            }
            let includes: Vec<String> = rule.elements.iter().map(|e| hier(e)).collect();
            let excludes: Vec<String> = rule.exclude_elements.iter().map(|e| hier(e)).collect();
            let included = if includes.is_empty() {
                Some("1'b1".to_string())
            } else {
                target.matches_any(&includes)
            };
            let Some(included) = included else { continue };
            if target.matches_any(&excludes).as_deref() == Some("1'b1") {
                continue;
            }
            let included = match target.matches_any(&excludes) {
                Some(excluded) => format!("(({included}) && !({excluded}))"),
                None => included,
            };
            let specificity = if !includes.is_empty() {
                3
            } else if !rule.models.is_empty() {
                2
            } else if rule.lib.is_some() {
                1
            } else {
                0
            };
            if specificity >= precedence {
                precedence = specificity;
                selected = if matches!(rule.behavior.as_str(), "ENABLE" | "SIMSTATE_ONLY") {
                    included
                } else if included == "1'b1" {
                    "1'b0".to_string()
                } else {
                    format!("!({included})")
                };
            }
        }
        selected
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
    let switch_supply_net = |sw: &Switch, port: &str, net: &str| -> String {
        if !net.is_empty() {
            return net.to_owned();
        }
        let path = format!("{}/{port}", sw.name);
        model
            .high_supply_connections
            .get(&path)
            .or_else(|| model.low_supply_connections.get(&path))
            .cloned()
            .unwrap_or_default()
    };

    let mut report = model.query_results.clone();
    let mut nets = model.nets.clone();
    let mut supply_aliases = HashMap::new();
    let mut supply_drivers: HashMap<String, String> = HashMap::new();
    for (port, direction) in &model.ports {
        let high = model.high_supply_connections.get(port);
        let low = model
            .low_supply_connections
            .get(port)
            .or_else(|| (nets.contains(port) || direction == "out").then_some(port))
            .or(high)
            .unwrap_or(port);
        if !nets.contains(low) {
            nets.push(low.clone());
        }
        supply_aliases.insert(port.clone(), low.clone());
        // IEEE 1801 §§4.3.8–4.3.9: a supply port bridges a HighConn
        // in its parent and a LowConn within the instance.
        if let Some(high) = high.filter(|high| *high != low) {
            if !nets.contains(high) {
                nets.push(high.clone());
            }
            let (source, sink) = if direction == "out" {
                (low, high)
            } else {
                (high, low)
            };
            // IEEE 1801 §9.1 b): an unresolved supply subnet shall have
            // exactly one supply source. Keep the first driver deterministically
            // and report the conflict instead of silently overwriting it.
            if let Some(previous) = supply_drivers.get(sink)
                && previous != source
            {
                report.push(format!(
                    "error: supply net '{}' has multiple sources ('{}' and '{}'); IEEE 1801 §9.1 b) requires a single source for an unresolved supply subnet",
                    sink, previous, source
                ));
            } else {
                supply_drivers.insert(sink.clone(), source.clone());
            }
        }
    }
    let mut switched = crate::hasher::HashSet::default();
    for sw in &model.switches {
        // IEEE 1801-2024 §6.23: a fine-grain switch drives no supply net.
        if !sw.switch_type.drives_output() {
            continue;
        }
        for (port, net) in sw.inputs.iter().chain(std::iter::once(&sw.output)) {
            let net = switch_supply_net(sw, port, net);
            let net = supply_aliases.get(&net).cloned().unwrap_or(net);
            if !net.is_empty() && !nets.contains(&net) {
                nets.push(net);
            }
        }
        let net = switch_supply_net(sw, &sw.output.0, &sw.output.1);
        let net = supply_aliases.get(&net).cloned().unwrap_or(net);
        if !net.is_empty() {
            switched.insert(net);
        }
    }

    for repeater in &model.repeaters {
        for power in [true, false] {
            if let Some(net) = model.supply_set_rail(&repeater.supply_set, power)
                && !nets.contains(&net)
            {
                nets.push(net);
            }
        }
    }

    let mut glue_names = crate::hasher::HashSet::default();
    let supply_names: HashMap<_, _> = nets
        .iter()
        .map(|net| {
            (
                net.as_str(),
                unique_glue_name(
                    &mut glue_names,
                    &format!("upf__{}", mangle(net)),
                    &["", "_v", "_partial"],
                ),
            )
        })
        .collect();
    let sup = |net: &str| {
        let net = supply_aliases.get(net).map_or(net, String::as_str);
        supply_names
            .get(net)
            .cloned()
            .unwrap_or_else(|| format!("upf__{}", mangle(net)))
    };
    let fully_on = |net: &str| {
        let net = sup(net);
        if model.partial_on_translation == Some(true) {
            format!("({net} === 1'b1)")
        } else {
            format!("({net} === 1'b1 && !{net}_partial)")
        }
    };
    let supply_is_on = |set: Option<&str>, power: Option<&String>, ground: Option<&String>| {
        let ss = set.and_then(|s| model.supply_sets.get(s));
        let nets = [
            power.or_else(|| ss.and_then(|ss| ss.power.as_ref())),
            ground.or_else(|| ss.and_then(|ss| ss.ground.as_ref())),
        ];
        let conditions: Vec<_> = nets
            .into_iter()
            .flatten()
            .map(|net| fully_on(net))
            .collect();
        if set.is_some() && conditions.is_empty() {
            "1'b0".into()
        } else if conditions.is_empty() {
            "1'b1".into()
        } else {
            conditions.join(" && ")
        }
    };
    let state_name = |net: &str| {
        format!(
            "({net} === 1'b1 ? ({net}_partial ? \"PARTIAL_ON\" : \"FULL_ON\") : ({net} === 1'b0 ? \"OFF\" : \"UNDETERMINED\"))"
        )
    };

    let mut items = String::new();
    items.push_str("  // ---- IEEE 1801 power intent (generated by xezim from UPF) ----\n");
    for n in &nets {
        let name = &supply_names[n.as_str()];
        let initial = if switched.contains(n) || supply_drivers.contains_key(n) {
            ""
        } else {
            " = 1'b0"
        };
        items.push_str(&format!(
            "  logic {name}{initial};\n  bit {name}_partial;\n  real {name}_v = 0.0;\n"
        ));
        let path = sv_str(&slash_path(n));
        items.push_str(&format!(
            "  always @({name} or {name}_partial) begin\n    if ({name} === 1'b1) $display(\"[UPF] Time: %0t, Supply net '{path}' toggled to '{{%s %0.2f V}}'\", $time, {state}, {name}_v);\n    else if ({name} === 1'b0) $display(\"[UPF] Time: %0t, Supply net '{path}' toggled to '{{OFF 0 V}}'\", $time);\n    else $display(\"[UPF] Time: %0t, Supply net '{path}' toggled to '{{UNDETERMINED}}'\", $time);\n  end\n",
            state = state_name(name),
        ));
        if let Some(source) = supply_drivers.get(n) {
            let source = &supply_names[source.as_str()];
            items.push_str(&format!(
                "  assign {name} = {source};\n  assign {name}_partial = {source}_partial;\n  always_comb {name}_v = {source}_v;\n"
            ));
        }
    }

    // IEEE 1801 §6.22 evaluates each ON contribution before resolving the
    // result. A known true expression cannot hide an unknown control or a
    // conflicting contribution from a different input.
    for sw in &model.switches {
        // IEEE 1801-2024 §6.23: a fine-grain switch has no supply port of its
        // own; the leaf cells named by -instances implement the switching, so
        // there is nothing for the four-state model to drive.
        if !sw.switch_type.drives_output() {
            report.push(format!(
                "power switch {}: fine grain, implemented by {} instance(s): {}",
                sw.name,
                sw.instances.len(),
                sw.instances.join(",")
            ));
            continue;
        }
        let output = switch_supply_net(sw, &sw.output.0, &sw.output.1);
        let inputs: Vec<_> = sw
            .inputs
            .iter()
            .map(|(port, net)| (port, switch_supply_net(sw, port, net)))
            .collect();
        if output.is_empty() || inputs.is_empty() || inputs.iter().any(|(_, net)| net.is_empty()) {
            warnings.push(format!(
                "power switch '{}': supply port is not connected",
                sw.name
            ));
            continue;
        }
        let mut ctrl = HashMap::new();
        for (port, sig) in &sw.controls {
            let resolved = if sig.is_empty() {
                model
                    .logic_connections
                    .get(&format!("{}/{port}", sw.name))
                    .map(String::as_str)
            } else {
                Some(sig.as_str())
            };
            if let Some(resolved) = resolved {
                ctrl.insert(port.clone(), hier(resolved));
            } else {
                warnings.push(format!(
                    "power switch '{}': control port '{port}' is not connected",
                    sw.name
                ));
                ctrl.insert(port.clone(), "1'bx".into());
            }
        }

        let mut contributions = String::new();
        let mut enabled = Vec::new();
        // Expressions that are known (not x/z) let the anonymous-error report
        // distinguish a real control combination from an undriven control.
        let mut known = Vec::new();
        for (port, expr, partial) in &sw.on_states {
            let Some((_, net)) = inputs.iter().find(|(input, _)| *input == port) else {
                warnings.push(format!(
                    "power switch '{}': unknown input port '{port}'",
                    sw.name
                ));
                continue;
            };
            let (expr, unknown) = bool_expr(expr, &ctrl, &mut warnings);
            let input = sup(net);
            let partial = if *partial {
                "1'b1".into()
            } else {
                format!("{input}_partial")
            };
            enabled.push(format!("(({expr}) === 1'b1)"));
            known.push(format!("!({unknown})"));
            contributions.push_str(&format!(
                "    if (({input} !== 1'b0) && ({unknown})) invalid = 1;\n    else if (({expr}) === 1'b1) begin\n      if ({input} !== 1'b0 && {input} !== 1'b1) invalid = 1;\n      else if ({input} === 1'b1) begin\n        if (conducting && voltage != {input}_v) invalid = 1;\n        voltage = {input}_v;\n        conducting = 1;\n        if (!({partial})) full_on = 1;\n      end\n    end\n"
            ));
        }
        let output_id = sup(&output);
        let switch_name = sv_str(&sw.name);
        let mut errors = Vec::new();
        for expr in &sw.error_states {
            let (expr, unknown) = bool_expr(expr, &ctrl, &mut warnings);
            known.push(format!("!({unknown})"));
            errors.push(format!("(({expr}) === 1'b1)"));
            contributions.push_str(&format!("    if (({expr}) === 1'b1) invalid = 1;\n"));
        }
        let mut offs = Vec::new();
        for expr in &sw.off_states {
            let (off, unknown) = bool_expr(expr, &ctrl, &mut warnings);
            known.push(format!("!({unknown})"));
            offs.push(off);
        }
        if !enabled.is_empty() {
            let on = enabled.join(" || ");
            for off in &offs {
                contributions.push_str(&format!(
                    "    if (({on}) && (({off}) === 1'b1)) begin\n      invalid = 1;\n      $error(\"[UPF] Time: %0t, power switch '{switch_name}': off_state is True while an on_state is also True (IEEE 1801-2018 6.22)\", $time);\n    end\n",
                ));
            }
        }
        // IEEE 1801-2024 §6.23: with an explicit -off_state the on, on_partial,
        // off and error states must cover every control combination; any other
        // combination is an anonymous error state, and an error state makes the
        // output supply undetermined. Without -off_state the off state defaults
        // to the complement, so every combination is covered. The rule is in
        // all five revisions - 2009 states it for the on, off and error states,
        // on_partial was added in 2013 - so the guard is not version gated.
        if !sw.off_states.is_empty() {
            let covered: Vec<String> = enabled
                .iter()
                .cloned()
                .chain(offs.iter().map(|off| format!("(({off}) === 1'b1)")))
                .chain(errors.iter().cloned())
                .collect();
            if !covered.is_empty() {
                let known_all = if known.is_empty() {
                    "1'b1".to_string()
                } else {
                    known.join(" && ")
                };
                let clause = switch_clause(model.std_version);
                contributions.push_str(&format!(
                    "    if (!({})) begin\n      invalid = 1;\n      if ({known_all}) $error(\"[UPF] Time: %0t, power switch '{switch_name}': control state is not covered by any on, on_partial, off or error state (IEEE 1801 §{clause} anonymous error state)\", $time);\n    end\n",
                    covered.join(" || ")
                ));
            }
        }
        items.push_str(&format!(
            "  bit {output_id}_invalid;\n  always_comb begin\n    bit invalid, conducting, full_on;\n    real voltage;\n    invalid = 0;\n    conducting = 0;\n    full_on = 0;\n    voltage = 0.0;\n{contributions}    {output_id}_v = invalid ? 0.0 : voltage;\n    {output_id}_partial = !invalid && conducting && !full_on;\n    {output_id} = invalid ? 1'bx : conducting;\n    {output_id}_invalid = invalid;\n  end\n"
        ));
        // IEEE 1801 §6.23 / §9.2.2: an acknowledge port is driven with the
        // inertial -ack_delay, inverted at time 0 (OFF), and immediately
        // corrupted when the switch enters an ERROR state.
        for (port, net, expr) in &sw.ack_ports {
            if net.is_empty() {
                continue;
            }
            let ack_net = hier(net);
            let ack_id = unique_glue_name(
                &mut glue_names,
                &format!("upf_ack__{}_{}", mangle(&sw.name), mangle(port)),
                &[],
            );
            let delay = sw
                .ack_delays
                .iter()
                .find(|(p, _)| p == port)
                .map(|(_, d)| d.trim().to_string())
                .unwrap_or_else(|| "0".to_string());
            let const_ack = match expr.trim() {
                "0" | "1'b0" => Some("1'b0"),
                "1" | "1'b1" => Some("1'b1"),
                _ => None,
            };
            let (ack_value, initial) = if let Some(c) = const_ack {
                items.push_str(&format!(
                    "  bit {ack_id}_was_on = 0;\n  always @({output_id} or {output_id}_partial) begin\n    if ({output_id} === 1'b1 && !{output_id}_partial) {ack_id}_was_on = 1'b1;\n    else if ({output_id} === 1'b0) {ack_id}_was_on = 1'b0;\n  end\n"
                ));
                (
                    format!(
                        "(({output_id} === 1'b1 && !{output_id}_partial) || ({output_id}_partial && !{ack_id}_was_on)) ? {c} : ~{c}"
                    ),
                    format!("~{c}"),
                )
            } else {
                let (sv_expr, unknown) = bool_expr(expr, &ctrl, &mut warnings);
                (format!("({unknown}) ? 1'bx : ({sv_expr})"), "1'bx".to_string())
            };
            items.push_str(&format!(
                "  logic {ack_id}_value;\n  wire {ack_id}_delayed;\n  bit {ack_id}_settled;\n  initial begin\n    {ack_id}_settled = 0;\n    #({delay}) {ack_id}_settled = 1;\n  end\n  always @* begin\n    {ack_id}_value = {ack_value};\n  end\n  assign #({delay}) {ack_id}_delayed = {ack_id}_value;\n  assign {ack_net} = {output_id}_invalid ? 1'bx : ({ack_id}_settled ? {ack_id}_delayed : {initial});\n"
            ));
        }
        let state = state_name(&output_id);
        if let [(port, _)] = sw.controls.as_slice() {
            let sig = &ctrl[port];
            let port = sv_str(port);
            items.push_str(&format!(
                "  always @({output_id} or {output_id}_partial) $display(\"[UPF] Time: %0t, Power switch '{switch_name}': control '{port}' = %b, state %s\", $time, {sig}, {state});\n"
            ));
        } else {
            items.push_str(&format!(
                "  always @({output_id} or {output_id}_partial) $display(\"[UPF] Time: %0t, Power switch '{switch_name}': state %s\", $time, {state});\n"
            ));
        }
        report.push(format!(
            "power switch {}: {} -> {} controlled by {}",
            sw.name,
            inputs
                .iter()
                .map(|(_, net)| net.as_str())
                .collect::<Vec<_>>()
                .join(","),
            output,
            sw.controls
                .iter()
                .map(|(p, s)| {
                    format!("{}={}", p, if s.is_empty() { ctrl[p].as_str() } else { s })
                })
                .collect::<Vec<_>>()
                .join(",")
        ));
    }

    // Each strategy subtracts its own exclusions from its selected storage.
    // IEEE 1801 §6.49/§6.50: when -elements is omitted the strategy targets
    // the elements list that defines the referenced power domain.
    let retention: Vec<_> = model
        .retentions
        .iter()
        .map(|r| {
            let selected: Vec<String> = if r.elements.is_empty() {
                model
                    .domains
                    .iter()
                    .find(|d| d.name == r.domain)
                    .map(|d| d.elements.clone())
                    .unwrap_or_default()
            } else {
                r.elements.clone()
            };
            let selected = expand_retention_selectors(&selected, &model.retention_element_lists);
            let excluded = expand_retention_selectors(
                &r.exclude_elements,
                &model.retention_element_lists,
            );
            let includes: Vec<_> = selected.iter().map(|e| hier(e)).collect();
            let excludes: Vec<_> = excluded.iter().map(|e| hier(e)).collect();
            (r, includes, excludes)
        })
        .collect();

    // Isolation: resolve ports to parent nets.
    /// IEEE 1801 §6.41/§6.48 `-clamp_value`. `0`/`1`/`z` and user-defined
    /// enumeration values force a constant for as long as the isolation
    /// control is active; `latch` is a keeper cell, so the port holds the
    /// value it had when isolation was applied instead of following the
    /// powered-down driver.
    #[derive(Clone)]
    enum Clamp {
        Const(String),
        Latch,
    }
    #[derive(Clone)]
    struct IsoRule {
        implicit_supply: bool,
        signal: String,
        active: &'static str,
        /// `None` means -clamp_value was omitted; resolve from the
        /// UPF_clamp_value attribute of each target port.
        clamp: Option<Clamp>,
        powered: String,
    }
    struct IsoPort {
        strategy: String,
        port_path: String,
        /// Port path relative to the current UPF scope (`u_b/q`), as written
        /// in `-elements` and in `set_port_attributes`.
        port_key: String,
        targets: Vec<(CorruptSignal, Option<String>)>,
        rules: Vec<IsoRule>,
        async_ctrl: Option<(String, &'static str, String)>,
    }
    let mut iso_ports: Vec<IsoPort> = Vec::new();
    let mut isolated_ports = crate::hasher::HashSet::default();
    // (port key, granularity, option rank, strategy name) for §5.7.4 conflict
    // diagnostics and precedence resolution.
    let mut covered: Vec<(String, u8, u8, String)> = Vec::new();
    let veto_rules: Vec<_> = model.isolations.iter().filter(|rule| rule.disabled).map(|rule| {
        // A veto in a loaded scope can name the parent actual or the
        // formal as seen from the design top.
        let selectors = |elements: &[String]| {
            elements.iter().flat_map(|element| {
                [hier(element), element.trim_matches('/').replace('/', ".")]
            }).collect::<Vec<_>>()
        };
        (rule, selectors(&rule.elements), selectors(&rule.exclude_elements))
    }).collect();
    let parse_clamp = |raw: &str| -> Option<Clamp> {
        let s = raw.trim();
        match s.to_ascii_lowercase().as_str() {
            "0" => Some(Clamp::Const("'0".into())),
            "1" => Some(Clamp::Const("'1".into())),
            "z" => Some(Clamp::Const("'z".into())),
            "latch" => Some(Clamp::Latch),
            "any" | "" => None,
            other => {
                // IEEE 1801 §6.48/§9.8: a user-defined clamp value is any
                // legal value of the port's type (e.g. an enum literal).
                if is_sv_literal(other)
                    || other
                        .chars()
                        .all(|c| c.is_alphanumeric() || c == '_' || c == ':')
                {
                    Some(Clamp::Const(s.to_string()))
                } else {
                    None
                }
            }
        }
    };
    let clamp_equal = |left: &Clamp, right: &Clamp| match (left, right) {
        (Clamp::Latch, Clamp::Latch) => true,
        (Clamp::Const(a), Clamp::Const(b)) => {
            let normalize = |s: &str| s.trim().trim_start_matches('\'').to_ascii_lowercase();
            normalize(a) == normalize(b)
        }
        _ => false,
    };
    let resolve_clamp = |specified: Option<&Clamp>,
                         target: &CorruptSignal,
                         port_key: &str,
                         port_path: &str|
     -> (Clamp, Option<String>) {
        let path = &target.path;
        let base = path.rsplit_once('.').map(|(_, b)| b).unwrap_or(path);
        // `set_port_attributes` attributes are keyed by the UPF port that
        // received them (for example `u_b/q`), while the isolation target is
        // the connected parent net (`out_sig`). Match both the port key and
        // the connected net path, normalising slash/dot hierarchy spellings.
        let normalize = |value: &str| value.trim_matches('/').replace('.', "/");
        let port_norm = normalize(port_key);
        let absolute_port_norm = normalize(port_path);
        for (key, (clamp_attr, _)) in &model.port_clamp_attributes {
            let key_norm = normalize(key);
            let key_matches_port = !key_norm.is_empty()
                && (key_norm == port_norm
                    || key_norm == absolute_port_norm
                    || port_norm
                        .strip_prefix(&key_norm)
                        .is_some_and(|tail| tail.starts_with('/'))
                    || absolute_port_norm
                        .strip_prefix(&key_norm)
                        .is_some_and(|tail| tail.starts_with('/')));
            if (key == path
                || key == base
                || path.starts_with(&format!("{key}/"))
                || path.starts_with(&format!("{key}."))
                || key_matches_port)
                && let Some(raw) = clamp_attr
                && let Some(clamp) = parse_clamp(raw)
            {
                // IEEE 1801-2024 §6.48: an explicit -clamp_value shall be an
                // error if it conflicts with the UPF_clamp_value attribute.
                let conflict = if model.std_version.is_some_and(|v| v >= V4_0)
                    && let Some(specified) = specified
                    && !clamp_equal(&clamp, specified)
                {
                    Some(format!(
                        "error: isolation on '{port_path}': -clamp_value conflicts with the UPF_clamp_value attribute '{raw}' (IEEE 1801-2024 §6.48)"
                    ))
                } else {
                    None
                };
                return (specified.cloned().unwrap_or(clamp), conflict);
            }
        }
        (specified.cloned().unwrap_or(Clamp::Const("'0".into())), None)
    };
    let mut iso_sorted: Vec<&Isolation> = model.isolations.iter().collect();
    // IEEE 1801 §5.7.4: granularity-based precedence first, then option-based
    // precedence; declaration order is the stable tie-breaker.
    iso_sorted.sort_by_key(|s| (strategy_granularity(&s.elements, &model.scope), s.option_rank));
    for iso in iso_sorted {
        if iso.disabled {
            continue;
        }
        if iso.requirements.is_empty()
            || iso.requirements.iter().any(|r| r.signal.is_empty())
        {
            warnings.push(format!(
                "isolation strategy '{}' has no -isolation_signal; not simulated",
                iso.name
            ));
            continue;
        }
        let Some(dom) = model.domains.iter().find(|d| d.name == iso.domain) else {
            warnings.push(format!(
                "isolation strategy '{}': unknown domain '{}'",
                iso.name, iso.domain
            ));
            continue;
        };
        let mut rules = Vec::new();
        for req in &iso.requirements {
            let clamp = if req.clamp.is_empty() {
                None
            } else if let Some(parsed) = parse_clamp(&req.clamp) {
                Some(parsed)
            } else {
                warnings.push(format!(
                    "isolation strategy '{}': clamp value '{}' not simulated",
                    iso.name, req.clamp
                ));
                continue;
            };
            // An empty supply depends on the location of each target port.
            let powered = supply_is_on(
                req.supply_set.as_deref(),
                iso.power.as_ref(),
                iso.ground.as_ref(),
            );
            let active = if req.sense.eq_ignore_ascii_case("low") {
                "1'b0"
            } else {
                "1'b1"
            };
            rules.push(IsoRule {
                implicit_supply: req.supply_empty,
                signal: hier(&req.signal),
                active,
                clamp,
                powered,
            });
        }
        if rules.is_empty() {
            continue;
        }
        let any_latch = rules.iter().any(|r| matches!(r.clamp, Some(Clamp::Latch)));
        // IEEE 1801-2024 §6.48 / §9.8: -async_set_reset is legal only with
        // -clamp_value latch, with the async value from -async_clamp_value or
        // the UPF_async_clamp_value attribute.
        let mut async_ctrl: Option<(String, &'static str, String)> = None;
        if let Some((net, sense)) = &iso.async_set_reset {
            let non_latch = rules.iter().any(|r| match &r.clamp {
                Some(Clamp::Latch) => false,
                Some(Clamp::Const(_)) => true,
                None => !model.port_clamp_attributes.iter().any(|entry| {
                    entry
                        .1
                         .0
                        .as_deref()
                        .is_some_and(|attr| attr.eq_ignore_ascii_case("latch"))
                }),
            });
            if non_latch {
                warnings.push(format!(
                    "error: isolation strategy '{}': -async_set_reset requires -clamp_value latch (IEEE 1801 §6.48)",
                    iso.name
                ));
            }
            // IEEE 1801 §6.48/§6.51: UPF_async_clamp_value is attached to
            // a port by `set_port_attributes`, which may name the port
            // relative to its instance (for example `q` for `u_b/q`).
            let find_async_attr = || -> Option<String> {
                let normalize = |value: &str| value.trim_matches('/').replace('.', "/");
                iso.elements.iter().find_map(|element| {
                    let key = model.scoped(element);
                    let elem_norm = normalize(&key);
                    let elem_base = key.rsplit(['/', '.']).next().unwrap_or(&key);
                    model.port_clamp_attributes.iter().find_map(|(k, (_, v))| {
                        let k_norm = normalize(k);
                        let k_base = k.rsplit(['/', '.']).next().unwrap_or(k);
                        let matches = *k == key
                            || k == elem_base
                            || k_base == elem_base
                            || (!k_norm.is_empty()
                                && elem_norm
                                    .strip_prefix(&k_norm)
                                    .is_some_and(|tail| tail.starts_with('/')));
                        matches.then(|| v.clone()).flatten()
                    })
                })
            };
            // IEEE 1801-2024 §6.48: an explicit -async_clamp_value shall be
            // an error if it conflicts with the UPF_async_clamp_value attribute.
            if let Some(specified) = &iso.async_clamp_value
                && model.std_version.is_some_and(|v| v >= V4_0)
                && let Some(attr) = find_async_attr()
                && attr.trim_start_matches('\'') != specified.trim_start_matches('\'')
            {
                warnings.push(format!(
                    "error: isolation strategy '{}': -async_clamp_value conflicts with the UPF_async_clamp_value attribute '{attr}' (IEEE 1801-2024 §6.48)",
                    iso.name
                ));
            }
            let async_value = iso.async_clamp_value.clone().or_else(find_async_attr);
            match async_value.as_deref() {
                Some("0" | "1") => {
                    let active = if sense == "high" { "1'b1" } else { "1'b0" };
                    let value = if async_value.as_deref() == Some("1") {
                        "'1"
                    } else {
                        "'0"
                    };
                    async_ctrl = Some((hier(net), active, value.to_string()));
                }
                _ => warnings.push(format!(
                    "error: isolation strategy '{}': -async_set_reset requires -async_clamp_value or UPF_async_clamp_value (IEEE 1801 §6.48)",
                    iso.name
                )),
            }
        }
        for req in &iso.requirements {
            report.push(format!(
                "isolation {} on {}: clamp {} control {} sense {}",
                iso.name, iso.domain, req.clamp, req.signal, req.sense
            ));
        }
        if let Some((net, sense)) = &iso.async_set_reset {
            report.push(format!(
                "isolation {} on {}: async_set_reset {} {}",
                iso.name, iso.domain, net, sense
            ));
        }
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
            let inst_path = formal.rsplit_once('.').map(|(parent, _)| parent).unwrap_or("");
            let iso_gran = target_granularity(&iso.elements, &formal, inst_path).unwrap_or(3);
            if let Some((_, prev_gran, prev_rank, prev_name)) =
                covered.iter().find(|(k, ..)| *k == key)
            {
                if *prev_gran == iso_gran
                    && *prev_rank == iso.option_rank
                    && *prev_name != iso.name
                {
                    report.push(format!(
                        "error: isolation strategies '{prev_name}' and '{}' have equal precedence on '{}' (IEEE 1801 §5.7.4)",
                        iso.name,
                        slash_path(&key)
                    ));
                }
                continue;
            }
            let (mut targets, actual_name) = if input {
                (design.isolation_targets(sub_mod, &port, &formal), None)
            } else {
                let Some((actual, select)) =
                    Design::port_actual(hi, sub_mod, &port, &instance.site_params)
                else {
                    warnings.push(format!(
                        "isolation strategy '{}': port '{}' needs a net or constant select",
                        iso.name, key
                    ));
                    continue;
                };
                if !hi.dimensions.is_empty() {
                    warnings.push(format!("isolation strategy '{}': output '{}' needs instance-array port lane mapping", iso.name, key));
                    continue;
                }
                (design.generated_actual(
                    parent_mod,
                    &owner_params,
                    &instance.path,
                    &owner_path,
                    &actual,
                    &select,
                ), Some(actual))
            };
            if any_latch {
                // A keeper cell needs one register per storage lane, so only
                // storage with a static shape can be sampled. Dynamic arrays
                // keep the corrupt/release behaviour and are reported.
                let before = targets.len();
                targets.retain(|target| matches!(target.value, CorruptValue::Scalar(_)));
                if targets.len() != before {
                    warnings.push(format!(
                        "isolation strategy '{}': -clamp_value latch on dynamic storage of port '{}' not simulated",
                        iso.name, key
                    ));
                }
            }
            if targets.is_empty() {
                warnings.push(format!("isolation strategy '{}': port '{}' has no supported storage to clamp", iso.name, key));
                continue;
            }
            // A veto belongs to the selected storage lane. Put a dynamic
            // veto inside that lane's generated loop so its indices are live.
            let targets: Vec<_> = targets.into_iter().filter_map(|target| {
                let formal_path = actual_name.as_deref().and_then(|actual| {
                    let prefix = Design::child_path(&owner_path, actual);
                    let suffix = target.path.strip_prefix(&prefix).or_else(|| {
                        target.path.rsplit_once(&format!(".{actual}")).map(|(_, suffix)| suffix)
                    })?;
                    if suffix.is_empty() || suffix.starts_with(['[', '.']) {
                        Some(format!("{formal}{suffix}"))
                    } else {
                        None
                    }
                });
                let match_selectors = |selectors: &[String]| {
                    let checks: Vec<_> = selectors.iter().filter_map(|selector| {
                        target.matches_path(&target.path, selector).or_else(|| {
                            target.matches_path(formal_path.as_deref().unwrap_or(&formal), selector)
                        })
                    }).collect();
                    if checks.iter().any(|c| c == "1'b1") {
                        Some("1'b1".to_string())
                    } else if checks.is_empty() {
                        None
                    } else {
                        Some(format!("({})", checks.join(") || (")))
                    }
                };
                let mut vetoes = Vec::new();
                for (rule, includes, excludes) in &veto_rules {
                    if rule.domain != iso.domain
                        || matches!(rule.applies_to.as_deref(), Some("inputs")) && !input
                        || matches!(rule.applies_to.as_deref(), Some("outputs")) && input
                    {
                        continue;
                    }
                    let include = if includes.is_empty() {
                        "1'b1".to_string()
                    } else if let Some(include) = match_selectors(includes) {
                        include
                    } else {
                        continue;
                    };
                    // IEEE 1801 §5.7.4.2: a veto only suppresses isolation at
                    // the same or finer granularity. A coarser -no_isolation
                    // cannot override a port-level strategy.
                    let veto_port = formal_path.as_deref().unwrap_or(&formal);
                    let veto_inst = veto_port.rsplit_once('.').map(|(p, _)| p).unwrap_or("");
                    let veto_gran = [
                        target_granularity(&rule.elements, &formal, inst_path),
                        target_granularity(&rule.elements, veto_port, veto_inst),
                    ]
                    .into_iter()
                    .flatten()
                    .min();
                    if veto_gran.is_some_and(|gran| gran > iso_gran) {
                        continue;
                    }
                    match match_selectors(excludes).as_deref() {
                        Some("1'b1") => {}
                        Some(exclude) => vetoes.push(format!("(({include}) && !({exclude}))")),
                        None if include == "1'b1" => return None,
                        None => vetoes.push(format!("({include})")),
                    }
                }
                let guard = (!vetoes.is_empty()).then(|| format!("!({})", vetoes.join(" || ")));
                Some((target, guard))
            }).collect();
            if targets.is_empty() {
                continue;
            }
            let mut rules = rules.clone();
            if rules.iter().any(|r| r.implicit_supply) {
                // IEEE 1801 §6.48: the cell is powered by its location
                // domain. A strategy can cover children of different parents.
                let location = match iso.location.as_deref().unwrap_or("self") {
                    "self" => Some(dom),
                    "parent" if !inst_rel.is_empty() => model.enclosing_domain(&inst_rel),
                    _ => None,
                };
                let ss = location.and_then(|d| domain_supply_set(model, d));
                let power = location.and_then(|d| d.power.as_ref())
                    .or_else(|| ss.and_then(|s| s.power.as_ref()));
                let ground = location.and_then(|d| d.ground.as_ref())
                    .or_else(|| ss.and_then(|s| s.ground.as_ref()));
                for rule in rules.iter_mut().filter(|r| r.implicit_supply) {
                    let mut gates = Vec::new();
                    for (needed, rail, kind) in [
                        (!matches!(&rule.clamp, Some(Clamp::Const(v)) if v == "'0"), power, "power"),
                        (!matches!(&rule.clamp, Some(Clamp::Const(v)) if v == "'1"), ground, "ground"),
                    ] {
                        if !needed { continue; }
                        if let Some(net) = rail {
                            gates.push(fully_on(net));
                        } else {
                            warnings.push(format!(
                                "isolation strategy '{}': -isolation_supply {{}} cannot determine the primary {kind} rail at location '{}' for '{key}' (IEEE 1801 §6.48)",
                                iso.name, iso.location.as_deref().unwrap_or("self")
                            ));
                            gates.push("1'b0".to_owned());
                        }
                    }
                    rule.powered = gates.join(" && ");
                }
            }
            // IEEE 1801 §6.48: it is erroneous if an isolation strategy
            // isolates its own isolation control signal.
            let normalize = |s: &str| s.trim_start_matches('/').replace(['/', '.'], ".");
            let self_control = targets.iter().any(|(target, _)| {
                let path = normalize(&target.path);
                let port_key = normalize(&key);
                rules.iter().any(|r| {
                    let sig = normalize(&r.signal);
                    sig == path || sig == port_key
                })
            });
            if self_control {
                let msg = format!(
                    "error: isolation strategy '{}': isolates its own isolation control signal (IEEE 1801 §6.48)",
                    iso.name
                );
                if !warnings.contains(&msg) {
                    warnings.push(msg);
                }
            }
            isolated_ports.insert(formal);
            covered.push((key.clone(), iso_gran, iso.option_rank, iso.name.clone()));
            iso_ports.push(IsoPort {
                strategy: iso.name.clone(),
                port_path: slash_path(&key),
                port_key: key.clone(),
                targets,
                rules,
                async_ctrl: async_ctrl.clone(),
            });
        }
    }
    // Cells sharing the same ordered isolation requirements can share one
    // process. IEEE 1801 §6.44: when several positional tuples are given, the
    // right-most active tuple supplies the clamp value.
    let iso_items_start = items.len();
    let mut groups: Vec<Vec<&IsoPort>> = Vec::new();
    let mut latch_decls = String::new();
    let mut latch_index = 0usize;
    for p in &iso_ports {
        if let Some(group) = groups.iter_mut().find(|group| {
            let first = &group[0].rules;
            group[0].async_ctrl == p.async_ctrl
                && first.len() == p.rules.len()
                && first.iter().zip(&p.rules).all(|(a, b)| {
                    a.signal == b.signal && a.active == b.active && a.powered == b.powered
                })
        }) {
            group.push(p);
        } else {
            groups.push(vec![p]);
        }
    }
    for ports in groups {
        let first = &ports[0].rules;
        // Build the clamp/corrupt/release body once and use it in both the
        // initial block and the always block. Two IEEE 1801 rules:
        //  - `always @(sig)` does not fire for a variable's time-0 initializer,
        //    so a signal already active at time 0 must be handled by `initial`.
        //  - §9.8: an unknown isolation_signal produces the corrupted value
        //    (x), not the driver value. Only a known inactive level releases.
        let enabled: Vec<String> = first
            .iter()
            .map(|r| format!("({}) && ({} === {})", r.powered, r.signal, r.active))
            .collect();
        let inactive: Vec<String> = first
            .iter()
            .map(|r| {
                let level = if r.active == "1'b1" { "1'b0" } else { "1'b1" };
                format!("({}) && ({} === {level})", r.powered, r.signal)
            })
            .collect();
        let async_ctrl = ports[0].async_ctrl.as_ref();
        let mut body = String::new();
        for index in (0..first.len()).rev() {
            let head = if body.is_empty() { "if" } else { "end else if" };
            body.push_str(&format!("    {head} ({}) begin\n", enabled[index]));
            for p in &ports {
                let specified = p.rules[index].clamp.as_ref();
                let display_clamp = p
                    .targets
                    .first()
                    .map(|(target, _)| {
                        match resolve_clamp(specified, target, &p.port_key, &p.port_path) {
                            (Clamp::Const(value), conflict) => {
                                if let Some(msg) = conflict
                                    && !warnings.contains(&msg)
                                {
                                    warnings.push(msg);
                                }
                                value.trim_start_matches('\'').to_string()
                            }
                            (Clamp::Latch, conflict) => {
                                if let Some(msg) = conflict
                                    && !warnings.contains(&msg)
                                {
                                    warnings.push(msg);
                                }
                                "latch".to_string()
                            }
                        }
                    })
                    .unwrap_or_else(|| "0".to_string());
                for (target, guard) in &p.targets {
                    match resolve_clamp(specified, target, &p.port_key, &p.port_path) {
                        (Clamp::Const(value), _) => body.push_str(
                            &target.isolation_statement(Some(&value), guard.as_deref()),
                        ),
                        (Clamp::Latch, _) => {
                            // Capture before forcing: the first entry samples the
                            // live driver value, later entries re-read the keeper.
                            let async_arg = async_ctrl
                                .map(|(sig, active, value)| (sig.as_str(), *active, value.as_str()));
                            let (decl, statement) =
                                isolation_latch(target, latch_index, guard.as_deref(), async_arg);
                            latch_index += 1;
                            latch_decls.push_str(&decl);
                            body.push_str(&statement);
                        }
                    }
                }
                body.push_str(&format!(
                    "      $display(\"[UPF] Time: %0t, Isolation enabled (strategy {}) on port '{}', clamp {}\", $time);\n",
                    p.strategy, p.port_path, display_clamp
                ));
            }
        }
        body.push_str(&format!(
            "    end else if ({}) begin\n",
            inactive.join(" && ")
        ));
        for p in &ports {
            for (target, guard) in &p.targets {
                body.push_str(&target.isolation_statement(None, guard.as_deref()));
            }
            body.push_str(&format!(
                "      $display(\"[UPF] Time: %0t, Isolation disabled (strategy {}) on port '{}'\", $time);\n",
                p.strategy, p.port_path
            ));
        }
        // x/z control: corrupt the isolated net to x (IEEE 1801 §9.8).
        body.push_str("    end else begin\n");
        for p in &ports {
            for (target, guard) in &p.targets {
                body.push_str(&target.isolation_statement(Some("'x"), guard.as_deref()));
            }
        }
        body.push_str("    end\n");
        items.push_str(&format!("  initial begin\n{body}  end\n"));
        let mut terms: Vec<String> = Vec::new();
        for r in first {
            if !terms.contains(&r.signal) {
                terms.push(r.signal.clone());
            }
            if r.powered != "1'b1" {
                let term = format!("({})", r.powered);
                if !terms.contains(&term) {
                    terms.push(term);
                }
            }
        }
        if let Some((sig, _, _)) = async_ctrl
            && !terms.contains(sig)
        {
            terms.push(sig.clone());
        }
        let sensitivity = terms.join(" or ");
        items.push_str(&format!("  always @({sensitivity}) begin\n{body}  end\n"));
    }
    // Keeper registers for `-clamp_value latch` must be declared before the
    // initial/always blocks that capture and force them: xezim elaborates
    // module items sequentially, so a reference before the declaration fails.
    items.insert_str(iso_items_start, &latch_decls);

    // Power domains: state, corruption, messages.
    struct RuntimeTarget {
        signal: CorruptSignal,
        retained: String,
        enabled: String,
    }
    struct RuntimeDomain {
        name: String,
        supply_set: String,
        pd: String,
        targets: Vec<RuntimeTarget>,
    }
    let mut runtime_domains: Vec<RuntimeDomain> = Vec::new();
    let mut snapshot_index = 0;
    // IEEE 1801-2009 §6.47 allows a retention strategy with no save or restore
    // signal. 2013 §6.49, 2015 §6.49 and 2018 §6.50 make it an error unless
    // -retention_condition is given, and 2024 §6.53 requires the signals. It is
    // still modelled (the value at power-down comes back at power-up), as the
    // reference simulator does, and reported.
    for rule in model.retentions.iter().filter(|r| !r.disabled && r.is_uncontrolled()) {
        if model.std_version.is_some_and(|v| v < V2_1) {
            report.push(format!(
                "set_retention '{}': no -save_signal/-restore_signal; IEEE 1801-2009 §6.47 allows it, the register keeps its power-down value while the retention supply stays on",
                rule.name
            ));
        } else {
            report.push(format!(
                "set_retention '{}': no -save_signal/-restore_signal and no -retention_condition is an error in IEEE 1801-2013 §6.49, 2015 §6.49 and 2018 §6.50, and 2024 §6.53 requires the signals; modelled as keeping the power-down value across power-down",
                rule.name
            ));
        }
    }
    for dom in &model.domains {
        let ss = dom.primary_supply_set.as_deref().and_then(|k| {
            model
                .supply_sets
                .get(k)
                .or_else(|| k.rsplit_once('/').and_then(|(_, b)| model.supply_sets.get(b)))
        });
        let dom_pw = dom.power.as_ref().or_else(|| ss.and_then(|s| s.power.as_ref()));
        let dom_gd = dom.ground.as_ref().or_else(|| ss.and_then(|s| s.ground.as_ref()));
        // IEEE 1801 §4.5.4.7: required supply functions are the functions the
        // supply set actually uses. A primary supply set with only a power (or
        // only a ground) function is powered by those rails, not always on.
        let domain_rails: Vec<&String> = dom_pw.into_iter().chain(dom_gd).collect();
        if domain_rails.is_empty() {
            report.push(format!(
                "power domain {}: no primary supplies (always on)",
                dom.name
            ));
            continue;
        }
        let pd = unique_glue_name(
            &mut glue_names,
            &format!("upf_pd__{}", mangle(&dom.name)),
            &["", "__startup_done"],
        );
        items.push_str(&format!(
            "  wire {pd} = {};\n  bit {pd}__startup_done = 0;\n",
            domain_rails
                .iter()
                .map(|net| fully_on(net))
                .collect::<Vec<_>>()
                .join(" && ")
        ));
        let mut domain_exclusions: Vec<_> =
            dom.exclude_elements.iter().map(|e| hier(e)).collect();
        // IEEE 1801 §6.20: an instance already in another power domain is not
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
        let mut runtime_targets = Vec::new();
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
        let iso_checks: Vec<String> = iso_ports
            .iter()
            .filter(|p| model.isolations.iter().any(|s| s.name == p.strategy && s.domain == dom.name))
            .flat_map(|p| {
                p.rules
                    .iter()
                    .map(move |r| (r.signal.clone(), r.active, p.strategy.clone()))
            })
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .map(|(sig, active, strat)| format!(
                "      if ({sig} !== {active}) $display(\"[UPF] Warning: Time: %0t, Isolation control '{sig}' (%b) is not enabled when power domain '{d}' is switched OFF (strategy {strat})\", $time, {sig});\n",
                sig = sig, active = active, d = dom.name, strat = strat
            ))
            .collect();
        let mut forces = String::new();
        let mut collection_watches = String::new();
        let mut holds = String::new();
        let mut releases = String::new();
        // IEEE 1801-2024 §9.6.7: on the transition to NORMAL the level-sensitive
        // logic is re-evaluated. A released variable keeps its value (IEEE 1800-2023
        // §10.6.2), so each release gets a request to re-run the level-sensitive
        // blocks that write it. The requests follow every release, so the blocks
        // see all the released inputs.
        let mut reevals = String::new();
        // §6.50 limits a strategy to its own domain and makes
        // -no_retention override positive selections.
        let mut corruptible_count = 0;
        // §6.53. Propagate storage identity through single-driver aliases.
        // Start only at storage so cycles without a source stay corruptible.
        let mut storage = HashMap::new();
        let mut aliases = HashMap::<&str, Vec<&str>>::new();
        let mut pending = Vec::new();
        for t in &targets {
            if !t.indices.is_empty() {
                continue;
            }
            let path = t.path.as_str();
            if t.retention_storage {
                pending.push((path, path));
            } else if let Some(source) = t.pass_through.as_deref() {
                aliases.entry(source).or_default().push(path);
            }
        }
        while let Some((path, root)) = pending.pop() {
            if let Some(outputs) = aliases.remove(path) {
                for output in outputs {
                    storage.insert(output, root);
                    pending.push((output, root));
                }
            }
        }
        for target in &targets {
            let enabled = simstate_enabled(target);
            if enabled == "1'b0" {
                continue;
            }
            let selected_by = |includes: &[String], excludes: &[String]| {
                let include = target.matches_any(includes)?;
                let exclude = target.matches_any(excludes);
                match exclude.as_deref() {
                    Some("1'b1") => None,
                    Some(exclude) => Some(format!("(({include}) && !({exclude}))")),
                    None => Some(include),
                }
            };
            // §6.53: never snapshot a driven output as storage. When a
            // strategy covers both ends of an alias chain, leave the
            // output driven by its held register instead of forcing it to X.
            let source = storage.get(target.path.as_str()).copied();
            let strategies: Vec<_> = retention
                .iter()
                .filter(|(rule, _, _)| rule.domain == dom.name)
                .filter(|(rule, includes, excludes)| {
                    target.retention_storage || source.is_some_and(|path| {
                        let matches = |list: &[String]| list.iter().any(|e| within_element(path, e));
                        matches(includes) && !matches(excludes) && (rule.disabled ||
                            !retention.iter().any(|(r, i, e)| r.disabled && r.domain == dom.name && matches(i) && !matches(e)))
                    })
                })
                .filter_map(|(rule, i, e)| Some((*rule, selected_by(i, e)?)))
                .collect();
            let disabled = strategies
                .iter()
                .filter(|(r, _)| r.disabled)
                .map(|(_, condition)| condition.as_str())
                .collect::<Vec<_>>();
            let excluded = target
                .matches_any(&domain_exclusions)
                .unwrap_or_else(|| "1'b0".into());
            let disabled_all = disabled.contains(&"1'b1");
            let veto = if disabled.is_empty() {
                "1'b0".into()
            } else {
                disabled.join(" || ")
            };
            let kept: Vec<_> = strategies
                .iter()
                .filter(|(r, _)| !r.disabled && !disabled_all)
                .map(|(rule, include)| (*rule, include.as_str()))
                .collect();

            let retained = if kept.is_empty() {
                "1'b0".into()
            } else {
                let selected = kept
                    .iter()
                    .map(|(rule, condition)| {
                        rule.powerdown_period_condition.as_deref().map_or_else(
                            || (*condition).to_string(),
                            |gate| {
                                format!(
                                    "({condition}) && ({})",
                                    scope_expression(gate, &hier)
                                )
                            },
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(" || ");
                if veto == "1'b0" && selected == "1'b1" {
                    "1'b1".to_string()
                } else {
                    format!("!({veto}) && ({selected})")
                }
            };
            runtime_targets.push(RuntimeTarget {
                signal: target.clone(),
                retained: retained.clone(),
                enabled: enabled.clone(),
            });
            let scalar = matches!(target.value, CorruptValue::Scalar(_));
            // IEEE 1801 §6.49 / §9.7: under a strategy with save and restore
            // controls the retained state is the saved copy (the snapshot
            // below), so the register itself reads X from power-down until a
            // restore loads it (or, once powered, the design writes it).
            // A strategy with no control at all behaves the same way, with
            // the value at power-down as the saved copy and power-up as the
            // restore (`retention_kept`).
            let held = {
                let controlled: Vec<&str> = kept
                    .iter()
                    .filter(|(r, _)| {
                        scalar
                            && target.retention_storage
                            && ((r.save.is_some() && r.restore.is_some())
                                || r.is_uncontrolled())
                    })
                    .map(|(_, condition)| *condition)
                    .collect();
                if controlled.is_empty() {
                    retained.clone()
                } else if controlled.contains(&"1'b1") {
                    "1'b0".to_string()
                } else {
                    format!("({retained}) && !({})", controlled.join(" || "))
                }
            };
            if target.indices.is_empty() {
                if kept.is_empty() {
                    corruptible_count += 1;
                    let guard = (enabled != "1'b1").then_some(enabled.as_str());
                    forces.push_str(&target.corruption_statement(guard));
                    collection_watches.push_str(&target.collection_watch(guard));
                } else if scalar && target.retention_storage {
                    ret_targets.push(target.path.clone());
                    if held != "1'b0" {
                        let hold = format!("force {0} = {0}", target.path);
                        let guard = (held != "1'b1").then_some(held.as_str());
                        holds.push_str(&target.statement(&hold, guard));
                    }
                    if held == "1'b0" {
                        forces.push_str(&target.corruption_statement(None));
                    } else if held != "1'b1" {
                        forces.push_str(&target.corruption_statement(Some(&format!("!({held})"))));
                    }
                } else {
                    // §9.7: collections and transparent connections are
                    // exempt from corruption without an independent snapshot.
                    ret_targets.push(target.path.clone());
                    if retained != "1'b1" {
                        let corrupt = target.corruption_statement(Some(&format!("!({retained})")));
                        forces.push_str(&corrupt);
                        collection_watches.push_str(&target.collection_watch(Some(&format!("!({retained})"))));
                    }
                }
                if scalar {
                    releases.push_str(&target.statement(&format!("release {}", target.path), None));
                    reevals.push_str(&target.statement(&format!("$__xz_upf_reeval({})", target.path), None));
                }
            } else {
                corruptible_count += 1;
                let corrupt = format!("({enabled}) && !({excluded}) && !({held})");
                forces.push_str(&target.corruption_statement(Some(&corrupt)));
                collection_watches.push_str(&target.collection_watch(Some(&corrupt)));
                if scalar {
                    let release = format!("release {}", target.path);
                    releases.push_str(&target.statement(&release, Some(&format!("!({excluded})"))));
                    let reeval = format!("$__xz_upf_reeval({})", target.path);
                    reevals.push_str(&target.statement(&reeval, Some(&format!("!({excluded})"))));
                    if !kept.is_empty() {
                        let hold = format!("force {0} = {0}", target.path);
                        holds.push_str(
                            &target.statement(&hold, Some(&format!("!({excluded}) && ({held})"))),
                        );
                    }
                }
            }
            // A retention strategy can hold the observed value while power
            // is off. Continuously driven signals have no independent state
            // to write back on an explicit restore (IEEE 1801 §9.7).
            if scalar && target.retention_storage {
                for (rule, selected) in kept {
                    if rule.is_uncontrolled() {
                        let guard = (!target.indices.is_empty())
                            .then(|| format!("!({excluded}) && !({veto}) && ({selected})"));
                        let backup = supply_is_on(
                            rule.supply_set.as_deref(),
                            rule.power.as_ref(),
                            rule.ground.as_ref(),
                        );
                        let (declaration, capture, restore) =
                            retention_kept(target, guard.as_deref(), snapshot_index, &backup);
                        items.push_str(&declaration);
                        holds.push_str(&capture);
                        releases.push_str(&restore);
                        snapshot_index += 1;
                        continue;
                    }
                    let (Some(save), Some(restore)) = (&rule.save, &rule.restore) else {
                        continue;
                    };
                    let guard = (!target.indices.is_empty())
                        .then(|| format!("!({excluded}) && !({veto}) && ({selected})"));
                    let backup = supply_is_on(
                        rule.supply_set.as_deref(),
                        rule.power.as_ref(),
                        rule.ground.as_ref(),
                    );
                    // IEEE 1801 §9.7 (UPF 3.1): `-save_condition` and
                    // `-restore_condition` gate one event, `-retention_condition`
                    // gates both.
                    let retention_condition = rule
                        .retention_condition
                        .as_deref()
                        .map(|c| scope_expression(c, &hier));
                    let gate = |own: Option<String>, retention: &Option<String>| match (retention, own)
                    {
                        (Some(all), Some(own)) => Some(format!("({all}) && ({own})")),
                        (Some(all), None) => Some(all.clone()),
                        (None, own) => own,
                    };
                    let save_condition = gate(
                        rule.save_condition
                            .as_deref()
                            .map(|c| scope_expression(c, &hier)),
                        &retention_condition,
                    );
                    let restore_condition = gate(
                        rule.restore_condition
                            .as_deref()
                            .map(|c| scope_expression(c, &hier)),
                        &retention_condition,
                    );
                    let restore_condition = match (
                        restore_condition,
                        rule.restore_period_condition.as_deref(),
                    ) {
                        (Some(event), Some(period)) => Some(format!(
                            "({event}) && ({})",
                            scope_expression(period, &hier)
                        )),
                        (None, Some(period)) => Some(scope_expression(period, &hier)),
                        (event, None) => event,
                    };
                    let (snapshot, capture) = retention_snapshot(
                        target,
                        guard.as_deref(),
                        snapshot_index,
                        &pd,
                        &backup,
                        &rule.name,
                        RetentionEventGlue {
                            sense: save.sense,
                            signal: &hier(&save.signal),
                            condition: save_condition.as_deref(),
                        },
                        RetentionEventGlue {
                            sense: restore.sense,
                            signal: &hier(&restore.signal),
                            condition: restore_condition.as_deref(),
                        },
                        model.std_version.is_some_and(|v| v >= V4_0),
                        retention_condition.as_deref(),
                    );
                    items.push_str(&snapshot);
                    holds.push_str(&capture);
                    // IEEE 1801-2024 §6.53: retention fails if the power-down
                    // period condition is false while the domain is off.
                    if let Some(period) = rule.powerdown_period_condition.as_deref() {
                        let period = scope_expression(period, &hier);
                        items.push_str(&format!(
                            "  always @(({pd}) or ({period})) if (!({pd}) && !({period})) upf_ret__{snapshot_index}_valid = 0;\n"
                        ));
                    }
                    snapshot_index += 1;
                }
            }
        }
        if !collection_watches.is_empty() {
            items.push_str(&format!(
                "  always @* begin\n    if ({pd}__startup_done && {pd} !== 1'b1) begin\n{collection_watches}    end\n  end\n"
            ));
        }
        // Wait for active-region supply calls before corrupting a domain
        // that may already power up in the first simulation slot.
        items.push_str(&format!(
            "  always @({pd}) begin\n    if ({pd} === 1'b1) begin\n{rel}      $display(\"[UPF] Time: %0t, Power domain '{d}' is powered up\", $time);\n    end else if ({pd}__startup_done) begin\n      if ($time != 0) begin\n{iso}{hold}      end\n{frc}      if ($time != 0) $display(\"[UPF] Time: %0t, Power domain '{d}' is powered down\", $time);\n    end\n  end\n  initial begin\n    #0;\n    {pd}__startup_done = 1;\n    if ({pd} !== 1'b1) begin\n{frc}    end\n  end\n",
            pd = pd, d = dom.name, rel = format!("{releases}{reevals}"), frc = forces, iso = iso_checks.concat(), hold = holds
        ));
        runtime_domains.push(RuntimeDomain {
            name: dom.name.clone(),
            supply_set: model
                .resolve_supply_set(&format!("{}.primary", dom.name))
                .or_else(|| dom.primary_supply_set.clone())
                .unwrap_or_default(),
            pd: pd.clone(),
            targets: runtime_targets,
        });
        report.push(format!(
            "power domain {}: elements [{}], power {}, ground {}, {} corruptible signals{}",
            dom.name,
            dom.elements.join(", "),
            dom_pw.map_or("-", String::as_str),
            dom_gd.map_or("-", String::as_str),
            corruptible_count,
            if ret_targets.is_empty() {
                String::new()
            } else {
                format!(", retention exempt: {}", ret_targets.join(","))
            }
        ));
    }
    // IEEE 1801 §6.10: report associated supply sets and their handle
    // bindings so the implicit function equivalence is visible.
    for group in &model.supply_associations {
        report.push(format!(
            "associate_supply_set {{{}}}: corresponding functions connected",
            group.join(" ")
        ));
    }
    // IEEE 1801 §6.5: the declared power states, in declaration order.
    for object in &model.state_objects {
        if object.states.is_empty() {
            continue;
        }
        let (subject, kind) = match object.kind {
            StateKind::Domain => ("power state", "domain"),
            StateKind::SupplySet => ("supply state", "supply set"),
            StateKind::Group => ("power state", "power state group"),
        };
        let names = object
            .states
            .iter()
            .map(|(n, _)| n.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        report.push(format!(
            "{} {} ({}): {}{} declared; {}",
            subject,
            object.object,
            kind,
            names,
            if object.complete { " with -complete" } else { "" },
            if object.complete {
                "a combination that matches no declared state is an error (IEEE 1801 §6.5.6 n)"
            } else if object.kind != StateKind::SupplySet {
                "the single active state is current, parallel unrelated states are the predefined ERROR state (IEEE 1801 §9.3)"
            } else {
                "the single active state is current, an unmatched supply combination is the predefined OFF state (IEEE 1801 §4.7.4)"
            }
        ));
        for (state, decl) in &object.states {
            let expr = decl
                .logic_expr
                .as_ref()
                .map(|e| format!("-logic_expr {e}"))
                .or_else(|| decl.supply_expr.clone())
                .unwrap_or_else(|| "-power_expr only".to_string());
            let mut line = format!("  {} <- {}", state, expr);
            if let Some(simstate) = &decl.simstate {
                line.push_str(&format!(" (simstate {simstate})"));
            }
            if decl.illegal {
                line.push_str(" [illegal]");
            }
            report.push(line);
        }
        let illegal = object
            .states
            .iter()
            .filter(|(_, d)| d.illegal)
            .map(|(n, _)| n.as_str())
            .collect::<Vec<_>>();
        if !illegal.is_empty() {
            report.push(format!(
                "{} {}: state(s) {} declared -illegal and reported when they become active",
                subject,
                object.object,
                illegal.join(", ")
            ));
        }
    }
    // A PST state names one port state per PST supply and a port state is either
    // "off" or a voltage, so the state is a predicate over the supply nets: the
    // first state whose supplies all match wins, anything else is UNDETERMINED.
    // Re-evaluate the predicates whenever a supply changes and report the
    // transitions; `UPF::get_pst_state` exposes the same evaluation.
    let net_of = |supply: &str| -> Option<String> {
        supply_aliases.get(supply).cloned().or_else(|| {
            resolve_upf_name(supply, None, nets.iter().map(|net| (net.as_str(), net.clone())))
        })
    };
    // IEEE 1801 §6.4: `off` is a symbolic port state, distinct from a
    // declared state at 0.0 V (a ground rail at FULL_ON is 0.0 V).
    #[derive(Clone, Copy)]
    enum PortStateValue {
        Off,
        Voltage(f64),
        Range { min: f64, max: f64 },
        PartialOn(f64),
        Undetermined(f64),
    }
    let port_state_value = |supply: &str, state: &str| -> Option<PortStateValue> {
        if state.eq_ignore_ascii_case("off") {
            return Some(PortStateValue::Off);
        }
        let states = resolve_upf_name(
            supply,
            None,
            model
                .port_states
                .iter()
                .chain(model.supply_states.iter())
                .map(|(key, states)| (key.as_str(), states)),
        )?;
        let value = states.iter().find(|(name, _)| name == state)?.1.trim();
        if value.eq_ignore_ascii_case("off") {
            Some(PortStateValue::Off)
        } else if let Some((kind, voltage)) = value.split_once('@') {
            let v = voltage.parse::<f64>().ok().filter(|v| v.is_finite())?;
            if kind.eq_ignore_ascii_case("PARTIAL_ON") {
                Some(PortStateValue::PartialOn(v))
            } else if kind.eq_ignore_ascii_case("UNDETERMINED") {
                Some(PortStateValue::Undetermined(v))
            } else if kind.eq_ignore_ascii_case("OFF") {
                Some(PortStateValue::Off)
            } else if kind.eq_ignore_ascii_case("FULL_ON") {
                Some(PortStateValue::Voltage(v))
            } else {
                None
            }
        } else {
            let numbers: Vec<f64> = value
                .split_whitespace()
                .map(|token| token.parse::<f64>().ok().filter(|v| v.is_finite()))
                .collect::<Option<Vec<_>>>()?;
            match numbers.as_slice() {
                [v] => Some(PortStateValue::Voltage(*v)),
                [min, max] => Some(PortStateValue::Range { min: *min, max: *max }),
                [min, _, max] => Some(PortStateValue::Range { min: *min, max: *max }),
                _ => None,
            }
        }
    };
    let supply_is_off = |rail: &str| {
        if model.partial_on_translation == Some(false) {
            format!("({rail} === 1'b0 || ({rail} === 1'b1 && {rail}_partial))")
        } else {
            format!("({rail} === 1'b0)")
        }
    };
    /// One PST: its name, each state with the predicate over the supply nets, and
    /// the supply nets the predicates read (the transition sensitivity list).
    type PstPredicate = (String, Vec<(String, String)>, Vec<String>);
    let pst_predicates = |qualified: bool| -> Vec<PstPredicate> {
        let mut out = Vec::new();
        for p in &model.psts {
            let mut states: Vec<(String, String)> = Vec::new();
            let mut touched: Vec<String> = Vec::new();
            for (state, entries) in &p.states {
                let mut terms: Vec<String> = Vec::new();
                let mut resolved = entries.len() == p.supplies.len();
                if resolved {
                    for (supply, entry) in p.supplies.iter().zip(entries) {
                        let Some(net) = net_of(supply) else {
                            resolved = false;
                            break;
                        };
                        let s = sup(&net);
                        let q = if qualified {
                            format!("{top_name}.{s}")
                        } else {
                            s
                        };
                        if !touched.contains(&net) {
                            touched.push(net.clone());
                        }
                        // IEEE 1801 §6.6: `*` is a don't-care entry for that
                        // supply, so it contributes no predicate term.
                        if entry == "*" {
                            continue;
                        }
                        let Some(value) = port_state_value(supply, entry) else {
                            resolved = false;
                            break;
                        };
                        // IEEE 1801 §6.14/§6.46: a PST state matches the port
                        // states declared by add_port_state. `off` is the rail
                        // being down; a declared 0.0 V state is a rail that is
                        // on at 0.0 V (a ground net). `set_partial_on_translation`
                        // only translates PARTIAL_ON for *power state* evaluation
                        // (§6.46), not for PST port-state matching.
                        terms.push(match value {
                            PortStateValue::Off => format!("({q} === 1'b0)"),
                            PortStateValue::Voltage(voltage) => format!(
                                "({q} === 1'b1 && !{q}_partial && {q}_v == {voltage:?})"
                            ),
                            PortStateValue::Range { min, max } => format!(
                                "({q} === 1'b1 && !{q}_partial && {q}_v >= {min:?} && {q}_v <= {max:?})"
                            ),
                            PortStateValue::PartialOn(voltage) => format!(
                                "({q} === 1'b1 && {q}_partial && {q}_v == {voltage:?})"
                            ),
                            PortStateValue::Undetermined(voltage) => format!(
                                "({q} !== 1'b0 && {q} !== 1'b1 && {q}_v == {voltage:?})"
                            ),
                        });
                    }
                }
                if resolved {
                    states.push((
                        state.clone(),
                        if terms.is_empty() { "1'b1".to_string() } else { terms.join(" && ") },
                    ));
                }
            }
            if !states.is_empty() {
                out.push((p.name.clone(), states, touched));
            }
        }
        out
    };
    let pst_unqualified = pst_predicates(false);
    for (index, (name, states, touched)) in pst_unqualified.iter().enumerate() {
        let sensitivity = touched
            .iter()
            .map(|net| {
                let rail = sup(net);
                format!("{rail} or {rail}_partial or {rail}_v")
            })
            .collect::<Vec<_>>()
            .join(" or ");
        let mut chain = String::new();
        for (i, (state, cond)) in states.iter().enumerate() {
            chain.push_str(&format!(
                "    {} ({cond}) begin\n      if (upf_pst__{index} != {i}) begin\n        upf_pst__{index} = {i};\n        $display(\"[UPF] Time: %0t, PST '{name}' state '{state}'\", $time);\n      end\n",
                if i == 0 { "if" } else { "end else if" }
            ));
        }
        chain.push_str(&format!(
            "    end else begin\n      if (upf_pst__{index} != -1) begin\n        upf_pst__{index} = -1;\n        $display(\"[UPF] Time: %0t, PST '{name}' state UNDETERMINED\", $time);\n      end\n    end\n"
        ));
        // IEEE 1801 §9.3: the PST state is defined at time 0 from the initial
        // supply states. An `always @(sensitivity)` alone never fires for the
        // initial variable values, so evaluate once at #0 as well.
        items.push_str(&format!(
            "  int upf_pst__{index} = -1;\n  initial begin\n    #0;\n{chain}  end\n  always @({sensitivity}) begin\n{chain}  end\n"
        ));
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
        if pst_unqualified.iter().any(|(name, _, _)| *name == p.name) {
            report.push(format!(
                "PST {}: states advance with the supply nets (first match in declaration order, otherwise UNDETERMINED)",
                p.name
            ));
        } else {
            report.push(format!(
                "PST {}: parsed and reported only, its supplies cannot be resolved to supply nets",
                p.name
            ));
        }
    }
    // IEEE 1801 §6.5 / §9.3: a power state is active while its defining
    // expression holds. The current state is the single active state, or the
    // most refined one when the active states are related by refinement (`ON`
    // and `ON.TURBO`), and the predefined ERROR state when several unrelated
    // states are active at once. A supply set that matches no state is in the
    // predefined OFF state, a domain that matches none is UNDEFINED, which
    // `-complete` turns into an error (§6.5.6 n).
    let supply_voltage_signal = |qualified: bool, net: &str| {
        let s = sup(net_of(net).as_deref().unwrap_or(net));
        if qualified {
            format!("{top_name}.{s}_v")
        } else {
            format!("{s}_v")
        }
    };
    let supply_condition = |qualified: bool, source: &str, value: &str| -> String {
        let resolved = net_of(source);
        let net = resolved.as_deref().unwrap_or(source);
        let g = if qualified {
            format!("{top_name}.{}", sup(net))
        } else {
            sup(net)
        };
        // `{STATE nom}` / `` `{STATE, VOLTAGE} `` normalize to `STATE@VOLTAGE`
        // and `{STATE min max}` to `STATE@MIN..MAX` (IEEE 1801 §6.5.4). An
        // explicit voltage must match; a bare state name leaves it a don't-care.
        let (state, explicit) = value
            .split_once('@')
            .unwrap_or((value, ""));
        let range = explicit.split_once("..");
        let explicit = if range.is_some() {
            None
        } else {
            explicit.parse::<f64>().ok()
        };
        let declared = port_state_value(source, state).or_else(|| port_state_value(net, state));
        let (declared_voltage, declared_range) = match &declared {
            Some(PortStateValue::Voltage(v))
            | Some(PortStateValue::PartialOn(v))
            | Some(PortStateValue::Undetermined(v)) => (Some(*v), None),
            Some(PortStateValue::Range { min, max }) => (None, Some((*min, *max))),
            _ => (None, None),
        };
        let voltage = explicit
            .or(declared_voltage)
            .or_else(|| state.parse::<f64>().ok());
        let state_pred = if state.eq_ignore_ascii_case("off") || matches!(declared, Some(PortStateValue::Off)) {
            supply_is_off(&g)
        } else if state.eq_ignore_ascii_case("partial_on")
            || matches!(declared, Some(PortStateValue::PartialOn(_)))
        {
            voltage.map_or_else(
                || format!("({g} === 1'b1 && {g}_partial)"),
                |v| format!("({g} === 1'b1 && {g}_partial && {g}_v == {v:?})"),
            )
        } else if state.eq_ignore_ascii_case("undetermined")
            || matches!(declared, Some(PortStateValue::Undetermined(_)))
        {
            voltage.map_or_else(
                || format!("({g} !== 1'b0 && {g} !== 1'b1)"),
                |v| format!("({g} !== 1'b0 && {g} !== 1'b1 && {g}_v == {v:?})"),
            )
        } else if let Some((min, max)) = declared_range {
            format!("({g} === 1'b1 && !{g}_partial && {g}_v >= {min:?} && {g}_v <= {max:?})")
        } else if state.eq_ignore_ascii_case("full_on")
            && model.partial_on_translation != Some(true)
        {
            voltage.map_or_else(
                || format!("({g} === 1'b1 && !{g}_partial)"),
                |v| format!("({g} === 1'b1 && !{g}_partial && {g}_v == {v:?})"),
            )
        } else if let Some(v) = voltage {
            if state.eq_ignore_ascii_case("full_on")
                && model.partial_on_translation == Some(true)
            {
                format!("({g} === 1'b1 && {g}_v == {v:?})")
            } else {
                format!("({g} === 1'b1 && !{g}_partial && {g}_v == {v:?})")
            }
        } else {
            format!("({g} === 1'b1)")
        };
        match range {
            Some((min, max)) => format!("({state_pred} && {g}_v >= {min} && {g}_v <= {max})"),
            None => state_pred,
        }
    };
    /// One object's compiled states, in declaration order: the state name, the
    /// predicate that makes it active, and whether it is declared `-illegal`.
    struct CompiledStates {
        object: String,
        kind: StateKind,
        // name, activation predicate, -illegal.
        states: Vec<(String, String, bool)>,
        /// Number of explicitly declared non-illegal states that compiled.
        declared: usize,
        complete: bool,
        unresolved: Vec<String>,
    }
    // IEEE 1801 §6.5.2: a -logic_expr may reference control signals directly
    // (e.g. `enable == 1'b1`). Collect them so the power-state process is
    // sensitive to them as well as to the supply nets.
    let logic_signals = RefCell::new(Vec::<String>::new());
    // IEEE 1801 §4.7.4 / §4.5.4.7: the predefined ON state of a supply set is
    // active while all of its required supply functions are FULL_ON.
    let predefined_on_predicate = |key: &str| -> Option<String> {
        let target = model
            .resolve_supply_set_in(key, None)
            .unwrap_or_else(|| key.to_owned());
        let nets = if let Some((_, set)) = model.supply_set_named(&target, None) {
            set.function_nets()
        } else if let Some((owner, "primary")) = key.rsplit_once('.')
            && let Some(domain) = model.domain_named(owner, None)
        {
            [domain.power.as_ref(), domain.ground.as_ref()]
                .into_iter()
                .flatten()
                .cloned()
                .collect::<Vec<_>>()
        } else {
            Vec::new()
        };
        if nets.is_empty() {
            return None;
        }
        Some(
            nets.iter()
                .map(|net| fully_on(net))
                .collect::<Vec<_>>()
                .join(" && "),
        )
    };
    let compile_states = |qualified: bool| -> Vec<CompiledStates> {
        let mut out: Vec<CompiledStates> = Vec::new();
        let mut set_preds: HashMap<(String, String), String> = HashMap::new();
        let mut domain_preds: HashMap<(String, String), String> = HashMap::new();
        // Pre-populate the predefined ON/OFF states of every supply set and
        // domain primary handle so expressions may reference them before any
        // add_power_state of that object is compiled (IEEE 1801 §4.7.4).
        let mut predefined_keys: Vec<String> = model.supply_sets.keys().cloned().collect();
        for domain in &model.domains {
            let key = model
                .resolve_supply_set_in(&format!("{}.primary", domain.name), None)
                .unwrap_or_else(|| format!("{}.primary", domain.name));
            if !predefined_keys.contains(&key) {
                predefined_keys.push(key);
            }
        }
        for key in &predefined_keys {
            if let Some(on) = predefined_on_predicate(key) {
                set_preds.insert((key.clone(), "ON".to_string()), on.clone());
                set_preds.insert((key.clone(), "OFF".to_string()), format!("!({on})"));
            }
        }
        // Supply sets first: a domain `-logic_expr` names them as
        // `<handle> == <state>`.
        for object in model
            .state_objects
            .iter()
            .filter(|o| o.kind == StateKind::SupplySet)
        {
            let mut states = Vec::new();
            let mut unresolved = Vec::new();
            let mut declared_count = 0;
            let predefined_on = predefined_on_predicate(&object.object);
            let declares_on = object.states.iter().any(|(name, _)| name == "ON");
            if let Some(predefined) = &predefined_on {
                set_preds.insert((object.object.clone(), "ON".to_string()), predefined.clone());
            }
            for (state, decl) in &object.states {
                if state == "ON" && decl.supply_expr.is_none() && decl.logic_expr.is_none() {
                    if let Some(predefined) = &predefined_on {
                        if !decl.illegal {
                            declared_count += 1;
                        }
                        states.push((state.clone(), predefined.clone(), decl.illegal));
                    } else if !decl.illegal {
                        unresolved.push(format!("{state} (no expression to evaluate)"));
                    }
                    continue;
                }
                let mut supply_pred: Option<String> = None;
                let mut logic_pred: Option<String> = None;
                let mut failed = false;
                if let Some(expr) = &decl.supply_expr {
                    let own_bias = model
                        .supply_set_named(
                            &object.object,
                            object.object.rsplit_once('/').map(|(scope, _)| scope),
                        )
                        .map(|(_, set)| set.bias.clone())
                        .unwrap_or_default();
                    let operand = |reference: &str| {
                        supply_operand_net_with(
                            model,
                            &own_bias,
                            model.supply_set_rail(&object.object, true),
                            model.supply_set_rail(&object.object, false),
                            object.object.rsplit_once('/').map(|(scope, _)| scope),
                            reference,
                            &net_of,
                        )
                    };
                    let condition = |net: &str, value: &str| {
                        Ok::<String, String>(supply_condition(qualified, net, value))
                    };
                    let simple = |reference: &str| {
                        let net = operand(reference).ok_or_else(|| {
                            format!("cannot resolve supply reference '{reference}'")
                        })?;
                        Ok::<String, String>(supply_condition(qualified, &net, "full_on"))
                    };
                    let voltage = |reference: &str| {
                        operand(reference).map(|net| supply_voltage_signal(qualified, &net))
                    };
                    match supply_expr_predicate(expr, &operand, &simple, &condition, &voltage) {
                        Ok(predicate) => supply_pred = Some(predicate),
                        Err(why) => {
                            unresolved.push(format!("{state} ({why})"));
                            failed = true;
                        }
                    }
                }
                if let Some(expr) = &decl.logic_expr {
                    // §6.5.6 b): a supply set state may only name power states
                    // of the same set, logic nets and intervals.
                    let operand = |reference: &str| {
                        Some(
                            model
                                .resolve_supply_set(reference)
                                .unwrap_or_else(|| hier(reference)),
                        )
                    };
                    let condition = |object: &str, state: &str| {
                        let state = state.split('@').next().unwrap_or(state);
                        if let Some(pred) = set_preds.get(&(object.to_string(), state.to_string())) {
                            return Ok(pred.clone());
                        }
                        // §6.5.2: `enable == 1'b1` compares a control signal
                        // against a literal, not a power state name.
                        if is_sv_literal(state)
                            && !model.state_objects.iter().any(|o| o.object == object)
                        {
                            let mut signals = logic_signals.borrow_mut();
                            if !signals.iter().any(|s| s == object) {
                                signals.push(object.to_string());
                            }
                            return Ok(format!("({object} == {state})"));
                        }
                        Err(format!("no power state '{state}' is declared on '{object}'"))
                    };
                    let simple = |reference: &str| {
                        let signal = operand(reference).ok_or_else(|| {
                            format!("cannot resolve logic signal '{reference}'")
                        })?;
                        let mut signals = logic_signals.borrow_mut();
                        if !signals.iter().any(|s| s == &signal) {
                            signals.push(signal.clone());
                        }
                        Ok(format!("({signal} == 1'b1)"))
                    };
                    let voltage = |_: &str| None::<String>;
                    match supply_expr_predicate(expr, &operand, &simple, &condition, &voltage) {
                        Ok(predicate) => logic_pred = Some(predicate),
                        Err(why) => {
                            unresolved.push(format!("{state} ({why})"));
                            failed = true;
                        }
                    }
                }
                // §6.5.1: `A.S` is the conjunction of `O == A` and the
                // expression of `A.S`.
                if let Some(abstract_state) = refinement_of(state) {
                    let preds = logic_pred.as_mut().or(supply_pred.as_mut());
                    match (preds, set_preds.get(&(object.object.clone(), abstract_state.to_string()))) {
                        (Some(predicate), Some(abstract_pred)) => {
                            *predicate = format!("({abstract_pred}) && ({predicate})");
                        }
                        _ => {
                            unresolved.push(format!(
                                "{state} (refines '{abstract_state}', which is not an earlier state of the same object)"
                            ));
                            failed = true;
                        }
                    }
                }
                // §9.3.2: a state is active iff its defining expression and
                // its supply expression (if present) both evaluate to True.
                let condition = match (logic_pred, supply_pred) {
                    (Some(logic), Some(supply)) => format!("({logic}) && ({supply})"),
                    (Some(logic), None) => logic,
                    (None, Some(supply)) => supply,
                    (None, None) => {
                        if !failed {
                            unresolved.push(format!("{state} (no expression to evaluate)"));
                        }
                        continue;
                    }
                };
                if failed {
                    continue;
                }
                if !decl.illegal {
                    declared_count += 1;
                    set_preds.insert((object.object.clone(), state.clone()), condition.clone());
                }
                states.push((state.clone(), condition, decl.illegal));
            }
            // IEEE 1801 §4.7.4: ON and OFF are predefined for every supply
            // set. ON follows its explicit definition if one was given, else
            // all required supply functions must be FULL_ON. OFF is active
            // when its defining expression holds or when no other named state
            // of the set is active.
            if !declares_on
                && let Some(predefined) = &predefined_on
                && !states.iter().any(|(name, _, _)| name == "ON")
            {
                states.push(("ON".to_string(), predefined.clone(), false));
                set_preds.insert((object.object.clone(), "ON".to_string()), predefined.clone());
            }
            let declared_off = states
                .iter()
                .position(|(name, _, illegal)| name == "OFF" && !*illegal);
            if let Some(off_index) = declared_off {
                let others = states
                    .iter()
                    .enumerate()
                    .filter(|(index, (name, _, illegal))| {
                        *index != off_index && name != "OFF" && !*illegal
                    })
                    .map(|(_, (_, condition, _))| condition.clone())
                    .collect::<Vec<_>>();
                let no_other = if others.is_empty() {
                    "1'b1".to_string()
                } else {
                    format!("!({})", others.join(" || "))
                };
                let explicit = states[off_index].1.clone();
                let combined = format!("({explicit}) || ({no_other})");
                states[off_index].1 = combined.clone();
                set_preds.insert((object.object.clone(), "OFF".to_string()), combined);
            } else {
                let others = states
                    .iter()
                    .filter(|(_, _, illegal)| !*illegal)
                    .map(|(_, condition, _)| condition.clone())
                    .collect::<Vec<_>>();
                let no_other = if others.is_empty() {
                    "1'b1".to_string()
                } else {
                    format!("!({})", others.join(" || "))
                };
                states.push(("OFF".to_string(), no_other.clone(), false));
                set_preds.insert((object.object.clone(), "OFF".to_string()), no_other);
            }
            if !states.is_empty() || !unresolved.is_empty() {
                out.push(CompiledStates {
                    object: object.object.clone(),
                    kind: StateKind::SupplySet,
                    states,
                    declared: declared_count,
                    complete: object.complete,
                    unresolved,
                });
            }
        }
        for object in model
            .state_objects
            .iter()
            .filter(|o| o.kind != StateKind::SupplySet)
        {
            let domain = model.domains.iter().find(|d| d.name == object.object);
            if object.kind == StateKind::Domain && domain.is_none() {
                continue;
            }
            let mut states = Vec::new();
            let mut unresolved = Vec::new();
            for (state, decl) in &object.states {
                let mut supply_pred: Option<String> = None;
                let mut logic_pred: Option<String> = None;
                let mut failed = false;
                if let Some(expr) = &decl.supply_expr {
                    let operand = |reference: &str| {
                        domain.and_then(|domain| supply_operand_net(model, domain, reference, &net_of))
                    };
                    let condition = |net: &str, value: &str| {
                        Ok::<String, String>(supply_condition(qualified, net, value))
                    };
                    let simple = |reference: &str| {
                        let net = operand(reference).ok_or_else(|| {
                            format!("cannot resolve supply reference '{reference}'")
                        })?;
                        Ok::<String, String>(supply_condition(qualified, &net, "full_on"))
                    };
                    let voltage = |reference: &str| {
                        operand(reference).map(|net| supply_voltage_signal(qualified, &net))
                    };
                    match supply_expr_predicate(expr, &operand, &simple, &condition, &voltage) {
                        Ok(predicate) => supply_pred = Some(predicate),
                        Err(why) => {
                            unresolved.push(format!("{state} ({why})"));
                            failed = true;
                        }
                    }
                }
                if let Some(expr) = &decl.logic_expr {
                    let key_of = |reference: &str| -> Option<String> {
                        let scope = object.object.rsplit_once('/').map(|(scope, _)| scope);
                        model
                            .resolve_supply_set_in(reference, scope)
                            .or_else(|| model.domain_named(reference, scope).map(|d| d.name.clone()))
                            .or_else(|| {
                                resolve_upf_name(
                                    reference,
                                    scope,
                                    model.state_groups.iter().map(|name| (name.as_str(), name.clone())),
                                )
                            })
                    };
                    let operand = |reference: &str| {
                        Some(key_of(reference).unwrap_or_else(|| hier(reference)))
                    };
                    let condition = |object: &str, state: &str| -> Result<String, String> {
                        let state = state.split('@').next().unwrap_or(state);
                        if let Some(pred) = set_preds
                            .get(&(object.to_string(), state.to_string()))
                            .or_else(|| domain_preds.get(&(object.to_string(), state.to_string())))
                        {
                            return Ok(pred.clone());
                        }
                        // §6.5.2: a logic expression may also test a control
                        // signal against a literal (`enable == 1'b1`).
                        if is_sv_literal(state)
                            && !model.state_objects.iter().any(|o| o.object == object)
                        {
                            let mut signals = logic_signals.borrow_mut();
                            if !signals.iter().any(|s| s == object) {
                                signals.push(object.to_string());
                            }
                            return Ok(format!("({object} == {state})"));
                        }
                        Err(format!("no power state '{state}' is declared on '{object}'"))
                    };
                    let simple = |reference: &str| {
                        let signal = operand(reference)
                            .ok_or_else(|| format!("cannot resolve logic signal '{reference}'"))?;
                        {
                            let mut signals = logic_signals.borrow_mut();
                            if !signals.iter().any(|s| s == &signal) {
                                signals.push(signal.clone());
                            }
                        }
                        Ok::<String, String>(format!("({signal} == 1'b1)"))
                    };
                    let voltage = |_: &str| None::<String>;
                    match supply_expr_predicate(expr, &operand, &simple, &condition, &voltage) {
                        Ok(predicate) => logic_pred = Some(predicate),
                        Err(why) => {
                            unresolved.push(format!("{state} ({why})"));
                            failed = true;
                        }
                    }
                }
                if let Some(abstract_state) = refinement_of(state) {
                    let preds = logic_pred.as_mut().or(supply_pred.as_mut());
                    match (preds, domain_preds.get(&(object.object.clone(), abstract_state.to_string()))) {
                        (Some(predicate), Some(abstract_pred)) => {
                            *predicate = format!("({abstract_pred}) && ({predicate})");
                        }
                        _ => {
                            unresolved.push(format!(
                                "{state} (refines '{abstract_state}', which is not an earlier state of the same object)"
                            ));
                            failed = true;
                        }
                    }
                }
                // §9.3.2: conjoin the defining expression and -supply_expr.
                let condition = match (logic_pred, supply_pred) {
                    (Some(logic), Some(supply)) => format!("({logic}) && ({supply})"),
                    (Some(logic), None) => logic,
                    (None, Some(supply)) => supply,
                    (None, None) => {
                        if !failed {
                            unresolved.push(format!("{state} (-power_expr only)"));
                        }
                        continue;
                    }
                };
                if failed {
                    continue;
                }
                if !decl.illegal {
                    domain_preds.insert((object.object.clone(), state.clone()), condition.clone());
                }
                states.push((state.clone(), condition, decl.illegal));
            }
            if !states.is_empty() || !unresolved.is_empty() {
                out.push(CompiledStates {
                    object: object.object.clone(),
                    kind: object.kind,
                    states,
                    declared: 0,
                    complete: object.complete,
                    unresolved,
                });
            }
        }
        out
    };
    let compiled = compile_states(false);
    let mut sense: Vec<String> = nets
        .iter()
        .map(|net| {
            let g = sup(net);
            format!("{g} or {g}_partial or {g}_v")
        })
        .collect();
    sense.extend(logic_signals.into_inner());
    let sensitivity = sense.join(" or ");
    let mut emitted: Vec<String> = Vec::new();
    for object in &compiled {
        for entry in &object.unresolved {
            report.push(format!(
                "power state {}: state {} reported only",
                object.object, entry
            ));
        }
        if object.states.is_empty() {
            continue;
        }
        let index = emitted.len();
        emitted.push(object.object.clone());
        let name = sv_str(&object.object);
        for k in 0..object.states.len() {
            items.push_str(&format!("  bit upf_ps_act__{index}_{k};\n"));
        }
        items.push_str(&format!(
            "  integer upf_ps_cnt__{index};\n  integer upf_ps_best__{index};\n  string upf_ps_deep__{index};\n  bit upf_ps_chain__{index};\n  string upf_ps_next__{index};\n  string upf_ps__{index} = \"UNDETERMINED\";\n  string upf_ps_prev__{index} = \"\";\n  bit upf_ps_transition_illegal__{index};\n  bit upf_ps_transition_legal__{index};\n"
        ));
        // IEEE 1801 §9.3: the current state is defined at time 0, before any
        // supply transition. An `always @(sensitivity)` alone never fires for
        // the initial value of a variable, so compute once at #0 as well (the
        // same pattern the domain and isolation processes use).
        let mut ps_body = String::new();
        for (k, (_, condition, _)) in object.states.iter().enumerate() {
            ps_body.push_str(&format!("    upf_ps_act__{index}_{k} = ({condition});\n"));
        }
        let legal: Vec<usize> = object
            .states
            .iter()
            .enumerate()
            .filter(|(_, (_, _, illegal))| !*illegal)
            .map(|(k, _)| k)
            .collect();
        let counted = if legal.is_empty() {
            "0".to_string()
        } else {
            legal
                .iter()
                .map(|k| format!("upf_ps_act__{index}_{k}"))
                .collect::<Vec<_>>()
                .join(" + ")
        };
        ps_body.push_str(&format!("    upf_ps_cnt__{index} = {counted};\n"));
        for (k, (state, _, illegal)) in object.states.iter().enumerate() {
            if !*illegal {
                continue;
            }
            ps_body.push_str(&format!(
                "    if (upf_ps_act__{index}_{k}) $error(\"[UPF] Time: %0t, power state '%s' of '{name}' is active but declared -illegal\", $time, \"{}\");\n",
                sv_str(state)
            ));
        }
        let predefined = if object.kind == StateKind::SupplySet {
            "OFF"
        } else {
            "UNDEFINED"
        };
        ps_body.push_str(&format!(
            "    if (upf_ps_cnt__{index} == 0) begin\n      upf_ps_next__{index} = \"{predefined}\";\n"
        ));
        if object.complete {
            ps_body.push_str(&format!(
                "      $error(\"[UPF] Time: %0t, power state of '{name}' matches none of the declared states, and the command is -complete\", $time);\n"
            ));
        }
        ps_body.push_str("    end");
        if !legal.is_empty() {
            let mut one = format!(
                "\"{}\"",
                sv_str(&object.states[*legal.last().expect("not empty")].0)
            );
            for k in legal.iter().rev().skip(1) {
                one = format!(
                    "upf_ps_act__{index}_{k} ? \"{}\" : {one}",
                    sv_str(&object.states[*k].0)
                );
            }
            ps_body.push_str(&format!(
                " else if (upf_ps_cnt__{index} == 1) begin\n      upf_ps_next__{index} = {one};\n    end"
            ));
        }
        if legal.len() > 1 {
            ps_body.push_str(&format!(
                " else begin\n      upf_ps_best__{index} = -1;\n      upf_ps_deep__{index} = \"\";\n"
            ));
            for k in &legal {
                let (state, _, _) = &object.states[*k];
                let dots = state.matches('.').count();
                ps_body.push_str(&format!(
                    "      if (upf_ps_act__{index}_{k} && {dots} > upf_ps_best__{index}) begin upf_ps_best__{index} = {dots}; upf_ps_deep__{index} = \"{}\"; end\n",
                    sv_str(state)
                ));
            }
            ps_body.push_str(&format!("      upf_ps_chain__{index} = 1'b1;\n"));
            for k in &legal {
                let (state, _, _) = &object.states[*k];
                ps_body.push_str(&format!(
                    "      if (upf_ps_act__{index}_{k} && upf_ps_deep__{index} != \"{}\" && !UPF::upf_refines(upf_ps_deep__{index}, \"{}\")) upf_ps_chain__{index} = 1'b0;\n",
                    sv_str(state),
                    sv_str(state)
                ));
            }
            ps_body.push_str(&format!(
                "      if (upf_ps_chain__{index}) begin\n        upf_ps_next__{index} = upf_ps_deep__{index};\n      end else begin\n        upf_ps_next__{index} = \"ERROR\";\n        $error(\"[UPF] Time: %0t, power state of '{name}': several unrelated states are active at once\", $time);\n      end\n    end\n"
            ));
        }
        let transition_set = model
            .state_transitions
            .iter()
            .find(|set| set.object == object.object);
        let mut transition_checks = String::new();
        if let Some(set) = transition_set {
            transition_checks.push_str(&format!(
                "      if (upf_ps__{index} != \"UNDEFINED\" && upf_ps__{index} != \"UNDETERMINED\") begin\n        if (upf_ps_prev__{index} != \"\" && upf_ps_prev__{index} != upf_ps__{index}) begin\n          upf_ps_transition_illegal__{index} = 1'b0;\n          upf_ps_transition_legal__{index} = 1'b0;\n"
            ));
            for transition in &set.transitions {
                for (from, to) in &transition.pairs {
                    let from = sv_str(from);
                    let to = sv_str(to);
                    if transition.illegal {
                        transition_checks.push_str(&format!(
                            "          if (upf_ps_prev__{index} == \"{from}\" && upf_ps__{index} == \"{to}\") begin\n            upf_ps_transition_illegal__{index} = 1'b1;\n            $error(\"[UPF] Time: %0t, illegal power state transition '{tname}' on '{name}': '%s' -> '%s'\", $time, upf_ps_prev__{index}, upf_ps__{index});\n          end\n",
                            tname = sv_str(&transition.name)
                        ));
                    } else {
                        transition_checks.push_str(&format!(
                            "          if (upf_ps_prev__{index} == \"{from}\" && upf_ps__{index} == \"{to}\") upf_ps_transition_legal__{index} = 1'b1;\n"
                        ));
                    }
                }
            }
            if set.complete {
                transition_checks.push_str(&format!(
                    "          if (!upf_ps_transition_illegal__{index} && !upf_ps_transition_legal__{index}) $error(\"[UPF] Time: %0t, power state transition on '{name}': '%s' -> '%s' has no declared legal transition and the command is -complete\", $time, upf_ps_prev__{index}, upf_ps__{index});\n"
                ));
            }
            transition_checks.push_str(&format!(
                "        end\n        upf_ps_prev__{index} = upf_ps__{index};\n      end\n"
            ));
        }
        ps_body.push_str(&format!(
            "\n    if (upf_ps_next__{index} != upf_ps__{index}) begin\n      upf_ps__{index} = upf_ps_next__{index};\n      $display(\"[UPF] Time: %0t, Power state '{name}' is '%s'\", $time, upf_ps__{index});\n{transition_checks}    end\n"
        ));
        // Compute at #0 (initial variable values) and on every supply change.
        items.push_str(&format!(
            "  initial begin\n    #0;\n{ps_body}  end\n  always @({sensitivity}) begin\n{ps_body}  end\n"
        ));
        if object.kind == StateKind::SupplySet
            && let Some(declared) = model
                .state_objects
                .iter()
                .find(|candidate| candidate.object == object.object)
            && declared.states.iter().any(|(_, decl)| decl.simstate.is_some())
        {
            let simstate = format!("upf_simstate__{index}");
            items.push_str(&format!("  string {simstate} = \"UNSPECIFIED\";\n"));
            // §9.5.8 NOTE 2: multiple power states can match the same supply
            // nets simultaneously, so the effective simstate is the most
            // corrupting one among all active states, not the last one listed.
            let mut rules: Vec<(u8, String, String)> = Vec::new();
            let mut senses = vec![format!("upf_ps__{index}")];
            for (k, (_, decl)) in declared.states.iter().enumerate() {
                if let Some(value) = &decl.simstate {
                    let value = if value == "NOT_NORMAL" { "CORRUPT" } else { value.as_str() };
                    rules.push((
                        simstate_corruption_rank(value),
                        format!("upf_ps_act__{index}_{k}"),
                        value.to_owned(),
                    ));
                    senses.push(format!("upf_ps_act__{index}_{k}"));
                }
            }
            rules.sort_by_key(|(rank, _, _)| *rank);
            let mut cases = String::new();
            for (i, (_, condition, value)) in rules.iter().enumerate() {
                let head = if i == 0 { "if" } else { "else if" };
                cases.push_str(&format!("    {head} ({condition}) {simstate} = \"{value}\";\n"));
            }
            // Predefined states apply only when no declared state matched.
            let head = if rules.is_empty() { "if" } else { "else if" };
            cases.push_str(&format!(
                "    {head} (upf_ps__{index} == \"OFF\" || upf_ps__{index} == \"ERROR\") {simstate} = \"CORRUPT\";\n"
            ));
            cases.push_str(&format!(
                "    else if (upf_ps__{index} == \"ON\") {simstate} = \"NORMAL\";\n"
            ));
            items.push_str(&format!(
                "  always @({}) begin\n    {simstate} = \"UNSPECIFIED\";\n{cases}  end\n",
                senses.join(" or ")
            ));
            for domain in runtime_domains
                .iter()
                .filter(|domain| domain.supply_set == object.object)
            {
                let mut releases = String::new();
                let mut corrupt = String::new();
                let mut activity = String::new();
                let mut state_activity = String::new();
                let mut monitors = Vec::new();
                for target in &domain.targets {
                    let guard = format!(
                        "({}) && !({})",
                        target.enabled, target.retained
                    );
                    if matches!(target.signal.value, CorruptValue::Scalar(_)) {
                        releases.push_str(&target.signal.statement(
                            &format!("release {}", target.signal.path),
                            Some(&guard),
                        ));
                    }
                    corrupt.push_str(&target.signal.corruption_statement(Some(&guard)));
                    activity.push_str(&target.signal.corruption_statement(Some(&guard)));
                    if target.signal.retention_storage {
                        state_activity.push_str(&target.signal.corruption_statement(Some(&guard)));
                    }
                    let monitor = target.signal.indices.first().map_or_else(
                        || target.signal.path.clone(),
                        |index| index.array.clone(),
                    );
                    if !monitors.contains(&monitor) {
                        monitors.push(monitor);
                    }
                }
                // A simstate change releases only this layer's force while the
                // domain itself is powered. A simultaneously powered-down
                // domain keeps ownership of its own corruption.
                items.push_str(&format!(
                    "  always @({simstate}) begin\n    if ({pd}) begin\n{releases}    end\n    if ({pd} && {simstate} == \"CORRUPT\") begin\n{corrupt}    end\n  end\n",
                    pd = domain.pd
                ));
                for target in &domain.targets {
                    let monitor = target.signal.indices.first().map_or_else(
                        || target.signal.path.clone(),
                        |index| index.array.clone(),
                    );
                    let guard = format!("({}) && !({})", target.enabled, target.retained);
                    let change = target.signal.corruption_statement(Some(&guard));
                    items.push_str(&format!(
                        "  always @({monitor}) begin\n    if ({pd} && {simstate} == \"CORRUPT_ON_CHANGE\") begin\n{change}    end\n  end\n",
                        pd = domain.pd
                    ));
                    if target.signal.retention_storage {
                        items.push_str(&format!(
                            "  always @({monitor}) begin\n    if ({pd} && {simstate} == \"CORRUPT_STATE_ON_CHANGE\") begin\n{change}    end\n  end\n",
                            pd = domain.pd
                        ));
                    }
                }
                if !monitors.is_empty() {
                    let sensitivity = monitors.join(" or ");
                    items.push_str(&format!(
                        "  always @({sensitivity}) begin\n    if ({pd} && {simstate} == \"CORRUPT_ON_ACTIVITY\") begin\n{activity}    end\n    if ({pd} && {simstate} == \"CORRUPT_STATE_ON_ACTIVITY\") begin\n{state_activity}    end\n  end\n",
                        pd = domain.pd
                    ));
                }
                report.push(format!(
                    "simstate {} on {}: NORMAL/CORRUPT, change/activity and state-only corruption evaluated for {}",
                    object.object, domain.name,
                    domain.targets.len()
                ));
            }
        }
        report.push(format!(
            "power state {} ({}): {} state(s) evaluated, {}{}",
            object.object,
            match object.kind {
                StateKind::Domain => "domain",
                StateKind::SupplySet => "supply set",
                StateKind::Group => "power state group",
            },
            if object.kind == StateKind::SupplySet {
                object.declared
            } else {
                legal.len()
            },
            if object.complete { "-complete, " } else { "" },
            if object.kind == StateKind::SupplySet {
                "unmatched supplies select the predefined OFF state"
            } else {
                "one active state is current, parallel unrelated states are the predefined ERROR state"
            }
        ));
        if let Some(set) = transition_set {
            report.push(format!(
                "power state transitions {}: {} named rule(s), {}{}",
                object.object,
                set.transitions.len(),
                if set.complete { "-complete, " } else { "" },
                "explicit illegal transitions and undeclared complete transitions are checked at runtime"
            ));
        }
    }
    // IEEE 1801 §6.45/§9.9: level shifters are transparent while their
    // supplies are NORMAL, corrupt their shifted ports otherwise, and a
    // shifter whose input rail is above its output rail is reported.
    let mut shifter_targets = crate::hasher::HashSet::default();
    for shifter in &model.level_shifters {
        let scope = if shifter.domain.is_empty() {
            String::new()
        } else {
            format!(" on {}", shifter.domain)
        };
        let mut options = [
            shifter.applies_to.as_ref().map(|v| format!("applies_to {v}")),
            shifter
                .applies_to_boundary
                .as_ref()
                .map(|v| format!("applies_to_boundary {v}")),
            shifter.location.as_ref().map(|v| format!("location {v}")),
        ]
        .into_iter()
        .flatten()
        .collect::<Vec<_>>();
        let elements = shifter
            .elements
            .iter()
            .filter(|e| !e.is_empty())
            .cloned()
            .collect::<Vec<_>>();
        if !elements.is_empty() {
            options.push(format!("elements [{}]", elements.join(", ")));
        }
        let options = if options.is_empty() {
            String::new()
        } else {
            format!(" ({})", options.join(", "))
        };
        // The rail options name supply sets (IEEE 1801 §6.45), so compare the
        // power nets those sets provide.
        let rail_net = |reference: &Option<String>| -> Option<String> {
            let reference = reference.as_deref()?;
            model
                .supply_set_rail(reference, true)
                .and_then(|net| net_of(&net).or(Some(net)))
                .or_else(|| net_of(reference))
        };
        match (
            rail_net(&shifter.input_supply),
            rail_net(&shifter.output_supply),
        ) {
            (Some(input), Some(output)) => {
                let (gi, go) = (sup(&input), sup(&output));
                items.push_str(&format!(
                    "  always @({gi}_v or {go}_v) begin\n    if ({gi} === 1'b1 && {go} === 1'b1 && {gi}_v > {go}_v) $display(\"[UPF] Warning: Time: %0t, level shifter '{name}': input '{input}' (%0.2f V) is above output '{output}' (%0.2f V); the subset keeps level shifters transparent\", $time, {gi}_v, {go}_v);\n  end\n",
                    name = shifter.name
                ));
                report.push(format!(
                    "level shifter {}{}{}: transparent, input {} / output {} compared",
                    shifter.name, scope, options, input, output
                ));
            }
            _ => report.push(format!(
                "level shifter {}{}{}: transparent",
                shifter.name, scope, options
            )),
        }
        // §9.9: a bound `use_interface_cell`/`map_level_shifter_cell` supplies
        // its own simulation model, so no generic corruption glue is added.
        if model
            .cell_mappings
            .iter()
            .any(|m| m.names.iter().any(|n| n == &shifter.name))
        {
            continue;
        }
        let mut rails = Vec::new();
        let mut normal = Vec::new();
        for reference in [
            &shifter.input_supply,
            &shifter.output_supply,
            &shifter.internal_supply,
        ]
        .into_iter()
        .flatten()
        {
            let Some(set) = model.supply_sets.get(reference) else {
                continue;
            };
            for net in [set.power.as_ref(), set.ground.as_ref()].into_iter().flatten() {
                let g = sup(net);
                if !rails.contains(&g) {
                    rails.extend([g.clone(), format!("{g}_partial"), format!("{g}_v")]);
                }
                normal.push(fully_on(net));
            }
        }
        if rails.is_empty() {
            continue;
        }
        let Some(domain) = model.domains.iter().find(|d| d.name == shifter.domain) else {
            continue;
        };
        let mut candidates = shifter.elements.clone();
        if candidates.is_empty() {
            // IEEE 1801 §6.49: when -elements is omitted, every port on the
            // interface of the domain is a candidate: the boundary ports of
            // the instances/root in the domain's extent (not the ports of the
            // module that contains the domain declaration).
            let applies_inputs = shifter.applies_to.as_deref() != Some("outputs")
                && shifter.applies_to_boundary.as_deref() != Some("upper");
            let applies_outputs = shifter.applies_to.as_deref() != Some("inputs")
                && shifter.applies_to_boundary.as_deref() != Some("lower");
            let domain_path = if domain.scope.is_empty() {
                Vec::new()
            } else {
                domain.scope.split('/').map(str::to_owned).collect()
            };
            if domain.elements.is_empty() {
                let domain_module = design
                    .module_at(top, &domain_path)
                    .map(|(m, _)| m)
                    .unwrap_or(scope_mod);
                let prefix = if domain.scope.is_empty() {
                    String::new()
                } else {
                    format!("{}/", domain.scope)
                };
                if applies_inputs {
                    candidates.extend(
                        Design::input_ports(domain_module)
                            .into_iter()
                            .map(|p| format!("{prefix}{p}")),
                    );
                }
                if applies_outputs {
                    candidates.extend(
                        Design::output_ports(domain_module)
                            .into_iter()
                            .map(|p| format!("{prefix}{p}")),
                    );
                }
            } else {
                for element in &domain.elements {
                    let segs: Vec<String> = element
                        .split('/')
                        .filter(|s| !s.is_empty())
                        .map(str::to_owned)
                        .collect();
                    let Some((m, _)) =
                        design.module_at_with_params(scope_mod, scope_params.clone(), &segs)
                    else {
                        continue;
                    };
                    let prefix = if element.is_empty() || element == "." {
                        String::new()
                    } else {
                        format!("{element}/")
                    };
                    if applies_inputs {
                        candidates.extend(
                            Design::input_ports(&m)
                                .into_iter()
                                .map(|p| format!("{prefix}{p}")),
                        );
                    }
                    if applies_outputs {
                        candidates.extend(
                            Design::output_ports(&m)
                                .into_iter()
                                .map(|p| format!("{prefix}{p}")),
                        );
                    }
                }
            }
        }
        // IEEE 1801 §4.2.7 / §6.49: -exclude_elements removes either a whole
        // instance (all of its ports) or an individual port.
        candidates.retain(|p| {
            !shifter.exclude_elements.iter().any(|ex| {
                let ex = ex.trim_matches('/');
                p == ex
                    || p.strip_prefix(ex)
                        .is_some_and(|tail| tail.starts_with(['/', '.']))
                    || p.rsplit_once('/').is_some_and(|(inst, _)| inst == ex)
            })
        });
        let sensitivity = rails.join(" or ");
        let on = normal.join(" && ");
        for candidate in candidates {
            if !shifter_targets.insert(candidate.clone()) {
                continue;
            }
            let target = hier(&candidate);
            let block = mangle(&format!("{}_{}", shifter.name, candidate));
            items.push_str(&format!(
                "  always @({sensitivity}) begin : upf_shifter__{block}\n    if (!({on})) force {target} = 'x; else release {target};\n  end\n"
            ));
        }
    }
    // IEEE 1801 §6.54/§6.52/§6.18: metadata that is validated and reported but
    // deliberately carries no runtime effect.
    if let Some(version) = &model.upf_version {
        report.push(format!(
            "upf_version {} ({}): the options of the parsed commands are checked against it",
            version,
            model
                .std_version
                .map(|v| v.revision())
                .unwrap_or("an unlisted revision")
        ));
    }
    for rule in &model.simstate_behaviors {
        let mut selectors = Vec::new();
        if !rule.models.is_empty() {
            selectors.push(format!("models [{}]", rule.models.join(", ")));
        }
        if !rule.elements.is_empty() {
            selectors.push(format!("elements [{}]", rule.elements.join(", ")));
        }
        if let Some(domain) = &rule.domain {
            selectors.push(format!("domain {domain} (compatibility selector)"));
        }
        if let Some(lib) = &rule.lib {
            selectors.push(format!("lib {lib}"));
        }
        let effect = match rule.behavior.as_str() {
            "DISABLE" => "disables simstate and internal corruption",
            "PORT_CORR_ONLY" => "hard-macro port corruption only; internal corruption disabled",
            _ => "applied to internal corruption",
        };
        report.push(format!(
            "simstate behavior {}{}: {}{}",
            rule.behavior,
            selectors
                .is_empty()
                .then(String::new)
                .unwrap_or_else(|| format!(" on {}", selectors.join(", "))),
            effect,
            if rule.behavior == "PORT_CORR_ONLY" {
                "; hard-macro pin attributes remain report-only"
            } else {
                ""
            }
        ));
    }
    if !model.logic_nets.is_empty() || !model.logic_ports.is_empty() {
        report.push(format!(
            "logic nets [{}], logic ports [{}]: connection metadata (no runtime effect)",
            model.logic_nets.join(", "),
            model
                .logic_ports
                .iter()
                .map(|(n, _)| n.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    for w in &warnings {
        report.push(format!("warning: {}", w));
    }

    // IEEE 1801 §9.1 b): an unresolved supply subnet may have only one root
    // supply source. Distinct top-level supply ports aliased onto the same net
    // are separate sources, even though they share the net's state.
    // Ordered by net, so that the report is the same in every run.
    let mut port_sources = std::collections::BTreeMap::<&str, Vec<&str>>::new();
    for (port, _) in &model.ports {
        if let Some(net) = supply_aliases.get(port)
            && !switched.contains(net.as_str())
            && !supply_drivers.contains_key(net.as_str())
        {
            port_sources
                .entry(net.as_str())
                .or_default()
                .push(port.as_str());
        }
    }
    for (net, mut ports) in port_sources {
        if ports.len() > 1 {
            ports.sort_unstable();
            report.push(format!(
                "error: supply net '{}' has multiple sources [{}]; IEEE 1801 §9.1 b) requires a single source for an unresolved supply subnet",
                net,
                ports.join(", ")
            ));
        }
    }
    // A supply port connected to a net names the same supply state.
    let mut supply_paths: Vec<(&str, &str)> = nets
        .iter()
        .map(|net| (net.as_str(), net.as_str()))
        .collect();
    for (port, _) in &model.ports {
        if let Some(net) = supply_aliases.get(port)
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
    // IEEE 1801 §9.9: a repeater is logically transparent, but its output
    // follows the simstate of the repeater supply set. Explicit strategies
    // select ports; an empty element list means the complete upper interface.
    let mut repeater_targets = crate::hasher::HashSet::default();
    for repeater in &model.repeaters {
        report.push(format!("repeater {} on {}: supply {} source {} sink {}", repeater.name, repeater.domain, repeater.supply_set, repeater.source.as_deref().unwrap_or("any"), repeater.sink.as_deref().unwrap_or("any")));
        let Some(domain) = model.domains.iter().find(|d| d.name == repeater.domain) else { continue };
        let domain_path = if domain.scope.is_empty() { Vec::new() } else { domain.scope.split('/').map(str::to_owned).collect() };
        let domain_module = design.module_at(top, &domain_path).map(|(m, _)| m).unwrap_or(scope_mod);
        let mut candidates = repeater.elements.clone();
        if candidates.is_empty() {
            if repeater.applies_to.as_deref() != Some("outputs") {
                candidates.extend(Design::input_ports(domain_module).iter().map(|p| if domain.scope.is_empty() { p.clone() } else { format!("{}/{p}", domain.scope) }));
            }
            if repeater.applies_to.as_deref() != Some("inputs") {
                candidates.extend(Design::output_ports(domain_module).iter().map(|p| if domain.scope.is_empty() { p.clone() } else { format!("{}/{p}", domain.scope) }));
            }
        }
        candidates.retain(|p| !repeater.exclude_elements.contains(p));
        for candidate in candidates {
            if !repeater_targets.insert(candidate.clone()) { continue; }
            let target = hier(&candidate);

            let mut rails = Vec::new();
            let mut on = Vec::new();
            for power in [true, false] {
                if let Some(source) = model.supply_set_rail(&repeater.supply_set, power) {
                    let net = net_of(&source).unwrap_or(source);
                    let g = sup(&net);
                    // §9.10: a PARTIAL_ON rail has a non-NORMAL simstate, and
                    // `supply_partial_on` changes only `_partial` while the
                    // rail state stays 1'b1.
                    rails.extend([g.clone(), format!("{g}_partial")]);
                    on.push(fully_on(&net));
                }
            }
            if rails.is_empty() { continue; }
            let block = mangle(&format!("{}_{candidate}", repeater.name));
            items.push_str(&format!(
                "  always @({}) begin : upf_repeater__{block}\n    if (!({})) force {target} = 'x; else release {target};\n  end\n",
                rails.join(" or "), on.join(" && ")
            ));
        }
    }
    for mapping in &model.cell_mappings {
        report.push(format!(
            "{} {}: domain {} cells {{{}}} type {} model {} elements {} excludes {} port-map entries {}",
            mapping.kind, mapping.names.join(" "), mapping.domain.as_deref().unwrap_or("-"), mapping.lib_cells.join(" "),
            mapping.lib_cell_type.as_deref().unwrap_or("-"), mapping.lib_model_name.as_deref().unwrap_or("-"), mapping.elements.len(), mapping.exclude_elements.len(), mapping.port_map.len()
        ));
    }
    for definition in &model.pmu_cells {
        report.push(format!("{}: cells {{{}}} ({} options)", definition.kind, definition.cells.join(" "), definition.options.len() + definition.flags.len()));
    }

    // Every supply path names the state of its upstream root driver; the same
    // mapping backs `upf_apply()` and the §11.2.3.3.7 state setter.
    let supply_case_paths: Vec<(&str, String)> = supply_paths
        .iter()
        .map(|&(path, net)| {
            let mut driver = net;
            for _ in 0..supply_drivers.len() {
                let Some(upstream) = supply_drivers.get(driver) else {
                    break;
                };
                driver = upstream;
            }
            (path, sup(driver))
        })
        .collect();
    let mut pkg = String::new();
    pkg.push_str("package UPF;\n");
    pkg.push_str(
        "  typedef enum { OFF, FULL_ON, PARTIAL_ON, UNDETERMINED } upfSupplyStateE;\n",
    );
    pkg.push_str(
        "  function automatic int upf_apply(string fn_name, string path, bit on, bit partial_on, real v);\n    case (path)\n",
    );
    for (path, s) in &supply_case_paths {
        let (s, t) = (s.as_str(), top_name);
        // IEEE 1801-2015 §9.3.1 / 2024 §11.2.3.3.5: `supply_off()` changes the
        // supply state to OFF and leaves the voltage unchanged. IEEE 1801-2018
        // §11.2.3.3.5 (UPF 3.1) instead specifies that the voltage is set to 0,
        // so keep the legacy zeroing only for that revision.
        let voltage_update = if model.std_version == Some(V3_1) {
            format!("{t}.{s}_v = on ? v : 0.0;")
        } else {
            format!("{t}.{s}_v = (fn_name == \"supply_off\") ? {t}.{s}_v : (on ? v : 0.0);")
        };
        pkg.push_str(&format!(
            "      \"{}\", \"{}\", \"{}\": begin\n        {voltage_update}\n        {t}.{s}_partial = partial_on;\n        {t}.{s} = on ? 1'b1 : 1'b0;\n      end\n",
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
    pkg.push_str("  function automatic int supply_on(string path, real value = 1.0);\n    if (!upf_apply(\"supply_on\", path, 1'b1, 1'b0, value)) return 0;\n    $display(\"[UPF] Time: %0t, Supply ON applied on '%s', Voltage = %0f\", $time, path, value);\n    return 1;\n  endfunction\n");
    pkg.push_str("  function automatic int supply_partial_on(string path, real value = 1.0);\n    if (!upf_apply(\"supply_partial_on\", path, 1'b1, 1'b1, value)) return 0;\n    $display(\"[UPF] Time: %0t, Supply PARTIAL_ON applied on '%s', Voltage = %0f\", $time, path, value);\n    return 1;\n  endfunction\n");
    pkg.push_str("  function automatic int supply_off(string path);\n    if (!upf_apply(\"supply_off\", path, 1'b0, 1'b0, 0.0)) return 0;\n    $display(\"[UPF] Time: %0t, Supply OFF applied on '%s'\", $time, path);\n    return 1;\n  endfunction\n");
    // IEEE 1801 §9.3.1 / §11.2.3.3.7: set_supply_state assigns the state
    // field of a supply object and leaves the voltage field unchanged.
    pkg.push_str(&format!(
        "  function automatic int upf_set_supply_state(string fn_name, string path, upfSupplyStateE state);\n    case (path)\n"
    ));
    for (path, s) in &supply_case_paths {
        pkg.push_str(&format!(
            "      \"{}\", \"{}\", \"{}\": begin\n        case (state)\n          OFF: begin {t}.{s} = 1'b0; {t}.{s}_partial = 1'b0; end\n          FULL_ON: begin {t}.{s} = 1'b1; {t}.{s}_partial = 1'b0; end\n          PARTIAL_ON: begin {t}.{s} = 1'b1; {t}.{s}_partial = 1'b1; end\n          UNDETERMINED: begin {t}.{s} = 1'bx; {t}.{s}_partial = 1'b0; end\n        endcase\n      end\n",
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
    pkg.push_str("  function automatic int set_supply_state(string object_name, upfSupplyStateE supply_state);\n    if (!upf_set_supply_state(\"set_supply_state\", object_name, supply_state)) return 0;\n    $display(\"[UPF] Time: %0t, Supply state '%s' applied on '%s'\", $time, supply_state.name(), object_name);\n    return 1;\n  endfunction\n");
    // IEEE 1801-2018 §11.2.3.2.9 / IEEE 1801-2024 §11.2.3.2.9:
    // get_supply_state() returns the upfSupplyStateE state of a supply net.
    if model.std_version.is_none_or(|v| v >= V3_1) {
        pkg.push_str(
            "  function automatic upfSupplyStateE get_supply_state(string path);\n    case (path)\n",
        );
        for &(path, net) in &supply_paths {
            let s = sup(net);
            pkg.push_str(&format!(
                "      \"{}\", \"{}\", \"{}\": begin\n        if ({t}.{s} === 1'b1) return {t}.{s}_partial ? PARTIAL_ON : FULL_ON;\n        if ({t}.{s} === 1'b0) return OFF;\n        return UNDETERMINED;\n      end\n",
                sv_str(&slash_path(path)),
                sv_str(&slash_path(path).trim_start_matches('/').replace('/', ".")),
                sv_str(path),
                t = top_name,
                s = s
            ));
        }
        pkg.push_str(
            "      default: begin $error(\"[UPF] get_supply_state: unknown supply '%s'\", path); return UNDETERMINED; end\n    endcase\n  endfunction\n",
        );
    }
    pkg.push_str("  function automatic int get_supply_on_state(string path);\n    case (path)\n");
    for &(path, net) in &supply_paths {
        let s = sup(net);
        let full = if model.partial_on_translation == Some(true) {
            String::new()
        } else {
            format!(" && !{top_name}.{s}_partial")
        };
        pkg.push_str(&format!(
            "      \"{}\", \"{}\", \"{}\": return ({t}.{s} === 1'b1{full}) ? 1 : 0;\n",
            sv_str(&slash_path(path)),
            sv_str(&slash_path(path).trim_start_matches('/').replace('/', ".")),
            sv_str(path),
            t = top_name,
            s = s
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
    let pst_qualified = pst_predicates(true);
    if !pst_qualified.is_empty() {
        let known_psts = pst_qualified
            .iter()
            .map(|(name, _, _)| name.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        pkg.push_str("  function automatic string get_pst_state(string pst);\n    case (pst)\n");
        for (name, states, _) in &pst_qualified {
            pkg.push_str(&format!("      \"{}\": begin\n", sv_str(name)));
            for (state, cond) in states {
                pkg.push_str(&format!(
                    "        if ({cond}) return \"{}\";\n",
                    sv_str(state)
                ));
            }
            pkg.push_str("        return \"UNDETERMINED\";\n      end\n");
        }
        pkg.push_str(&format!(
            "      default: begin $error(\"[UPF] get_pst_state: unknown PST '%s' (known PSTs: {})\", pst); return \"UNDETERMINED\"; end\n    endcase\n  endfunction\n",
            sv_str(&known_psts)
        ));
    }
    let known_domains = emitted.clone();
    // IEEE 1801 §9.3.1: the API also accepts supply-set handles of the form
    // `<domain>.<slot>` and `<domain>.primary`; resolve them to the state
    // object of the associated supply set.
    let mut ps_objects: Vec<(String, usize)> = known_domains
        .iter()
        .enumerate()
        .map(|(index, name)| (name.clone(), index))
        .collect();
    let mut add_alias = |alias: String, target: &str| {
        if ps_objects.iter().any(|(name, _)| *name == alias) {
            return;
        }
        if let Some(index) = known_domains.iter().position(|name| name == target) {
            ps_objects.push((alias, index));
        }
    };
    for association in &model.associations {
        let alias = format!("{}.{}", association.object, association.slot);
        let target = model
            .resolve_supply_set_in(&alias, None)
            .unwrap_or_else(|| association.supply_set.clone());
        add_alias(alias, &target);
    }
    for domain in &model.domains {
        let alias = format!("{}.primary", domain.name);
        if let Some(target) = model.resolve_supply_set_in(&alias, None) {
            add_alias(alias, &target);
        }
    }
    pkg.push_str("  function automatic bit upf_refines(string state, string abstract_state);\n    if (state.len() <= abstract_state.len()) return 1'b0;\n    if (state.substr(0, abstract_state.len()-1) != abstract_state) return 1'b0;\n    return state.getc(abstract_state.len()) == \".\";\n  endfunction\n");
    if !known_domains.is_empty() {
        pkg.push_str(
            "  function automatic string get_power_state(string object);\n    case (object)\n",
        );
        for (name, index) in &ps_objects {
            pkg.push_str(&format!(
                "      \"{}\": return {top_name}.upf_ps__{index};\n",
                sv_str(name)
            ));
        }
        let known_object_names = ps_objects
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        pkg.push_str(&format!(
            "      default: begin $error(\"[UPF] get_power_state: unknown power state object '%s' (known objects: {})\", object); return \"UNDETERMINED\"; end\n    endcase\n  endfunction\n",
            sv_str(&known_object_names)
        ));
        // IEEE 1801 §9.3.1 / §11.2.3.3.9: set_power_state() activates a named
        // power state of a supply set (or supply-set handle), domain, group or
        // module. For a supply set, the rail states follow the state's
        // -supply_expr terms or, failing that, its simstate (§9.3.1 a/b).
        let supply_state_rails = |object: &str, state: &str| -> Vec<(String, &'static str)> {
            let power = model.supply_set_rail(object, true);
            let ground = model.supply_set_rail(object, false);
            let mut out = Vec::new();
            let decl = model
                .state_objects
                .iter()
                .find(|o| o.object == object)
                .and_then(|o| o.states.iter().find(|(s, _)| s == state))
                .map(|(_, d)| d);
            if let Some(decl) = decl {
                if let Some(expr) = &decl.supply_expr {
                    for term in expr.split("&&") {
                        let term = term.trim();
                        // IEEE 1801 §9.3.1 a) 2): `<function>!=<value>` sets
                        // the function's supply state to UNDETERMINED.
                        let (func, enum_name) = if let Some((func, _)) = term.split_once("!=") {
                            (func, "UNDETERMINED")
                        } else if let Some((func, value)) = term.split_once("==") {
                            let value = value
                                .trim()
                                .trim_end_matches(')')
                                .trim()
                                .trim_start_matches('`')
                                .trim_start_matches('{')
                                .trim_end_matches('}');
                            let value = value
                                .split(|c: char| c == ',' || c.is_whitespace() || c == '@')
                                .next()
                                .unwrap_or("");
                            let enum_name = match value.to_ascii_uppercase().as_str() {
                                "OFF" => "OFF",
                                "FULL_ON" => "FULL_ON",
                                "PARTIAL_ON" => "PARTIAL_ON",
                                "UNDETERMINED" => "UNDETERMINED",
                                _ => continue,
                            };
                            (func, enum_name)
                        } else {
                            continue;
                        };
                        let func = func.trim().trim_start_matches('(').trim();
                        let rail = if func == "power" || func.ends_with(".power") {
                            power.clone()
                        } else if func == "ground" || func.ends_with(".ground") {
                            ground.clone()
                        } else {
                            model.supply_set_function(object, func).or_else(|| {
                                model.supply_set_function(&model.scoped(object), func)
                            })
                        };
                        if let Some(rail) = rail {
                            out.push((rail, enum_name));
                        }
                    }
                    if !out.is_empty() {
                        return out;
                    }
                }
                if let Some(simstate) = &decl.simstate {
                    let enum_name = if simstate.eq_ignore_ascii_case("CORRUPT") {
                        "OFF"
                    } else {
                        "FULL_ON"
                    };
                    for rail in [power, ground].into_iter().flatten() {
                        out.push((rail, enum_name));
                    }
                    return out;
                }
            }
            let enum_name = if state == "OFF" || state == "ERROR" {
                "OFF"
            } else {
                "FULL_ON"
            };
            for rail in [power, ground].into_iter().flatten() {
                out.push((rail, enum_name));
            }
            out
        };
        // IEEE 1801 §9.3.1: for a domain, group or module, set_power_state
        // recursively calls itself for every `<object>==<state>` term in the
        // defining expression of the activated state, stopping at supply sets
        // or deferred states.
        let state_dependencies = |object: &str, state: &str| -> Vec<(String, String)> {
            let Some(expr) = model
                .state_objects
                .iter()
                .find(|o| o.object == object)
                .and_then(|o| o.states.iter().find(|(s, _)| s == state))
                .and_then(|(_, d)| d.logic_expr.as_deref())
            else {
                return Vec::new();
            };
            let mut out = Vec::new();
            for term in expr.split("&&") {
                let Some((left, right)) = term.trim().split_once("==") else {
                    continue;
                };
                let left = left.trim().trim_start_matches('(').trim();
                let right = right.trim().trim_end_matches(')').trim().trim_matches('"');
                if left.is_empty()
                    || right.is_empty()
                    || !right
                        .chars()
                        .all(|c| c.is_alphanumeric() || c == '_' || c == '.')
                {
                    continue;
                }
                let resolved = model
                    .resolve_supply_set(&model.scoped(left))
                    .or_else(|| model.resolve_supply_set(left))
                    .unwrap_or_else(|| model.scoped(left));
                let target = [resolved, model.scoped(left), left.to_string()]
                    .into_iter()
                    .find(|candidate| {
                        candidate != object
                            && ps_objects.iter().any(|(name, _)| name == candidate)
                    });
                if let Some(target) = target
                    && !out.contains(&(target.clone(), right.to_string()))
                {
                    out.push((target, right.to_string()));
                }
            }
            out
        };
        pkg.push_str(
            "  function automatic int set_power_state(string object, string power_state);\n    case (object)\n",
        );
        for (display, index) in &ps_objects {
            let name = &known_domains[*index];
            let entry = compiled.iter().find(|o| o.object == *name);
            let is_supply_set = entry.is_some_and(|o| o.kind == StateKind::SupplySet);
            let mut states: Vec<String> = entry
                .map(|o| o.states.iter().map(|(s, _, _)| s.clone()).collect())
                .unwrap_or_default();
            if is_supply_set {
                states.push("ON".to_owned());
                states.push("OFF".to_owned());
            }
            states.push("ERROR".to_owned());
            states.sort();
            states.dedup();
            let mut body = String::new();
            if is_supply_set {
                body.push_str("        case (power_state)\n");
                for state in &states {
                    body.push_str(&format!("          \"{}\": begin\n", sv_str(state)));
                    for (rail, enum_name) in supply_state_rails(name, state) {
                        let rail_path = slash_path(&rail);
                        if supply_paths.iter().any(|(p, _)| *p == rail) {
                            body.push_str(&format!(
                                "            void'(upf_set_supply_state(\"set_power_state\", \"{}\", {}));\n",
                                sv_str(&rail_path),
                                enum_name
                            ));
                        }
                    }
                    body.push_str("          end\n");
                }
                body.push_str(&format!(
                    "          default: begin $error(\"[UPF] set_power_state: unknown power state '%s' on '%s'\", power_state, object); return 0; end\n        endcase\n"
                ));
            } else {
                body.push_str("        case (power_state)\n");
                for state in &states {
                    body.push_str(&format!("          \"{}\": begin\n", sv_str(state)));
                    for (dep_object, dep_state) in state_dependencies(name, state) {
                        body.push_str(&format!(
                            "            if (!set_power_state(\"{}\", \"{}\")) return 0;\n",
                            sv_str(&dep_object),
                            sv_str(&dep_state)
                        ));
                    }
                    body.push_str("          end\n");
                }
                body.push_str(&format!(
                    "          default: begin $error(\"[UPF] set_power_state: unknown power state '%s' on '%s'\", power_state, object); return 0; end\n        endcase\n"
                ));
            }
            pkg.push_str(&format!(
                "      \"{}\": begin\n{body}          {top_name}.upf_ps__{index} = power_state;\n          $display(\"[UPF] Time: %0t, Power state '%s' set on '%s'\", $time, power_state, object);\n          return 1;\n      end\n",
                sv_str(display)
            ));
        }
        pkg.push_str(&format!(
            "      default: begin $error(\"[UPF] set_power_state: unknown power state object '%s' (known objects: {})\", object); return 0; end\n    endcase\n  endfunction\n",
            sv_str(&known_object_names)
        ));
    }
    pkg.push_str(&information_model_package(
        model, top_name, &emitted, &slash_path(""),
        |name| pst_qualified.iter().any(|(pst, _, _)| pst == name),
    ));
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
    model.validate();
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

    #[test]
    fn option_diagnostics_have_stable_order() {
        let words: Vec<String> = "-bogus6 w -bogus3 x -bogus5 z -bogus4 y"
            .split_whitespace().map(String::from).collect();
        let args = parse_args(&words);
        let warnings = option_warnings("create_power_domain", "PD", &args, &words, None);
        assert_eq!(warnings.len(), 4);
        for (i, warning) in warnings.iter().enumerate() {
            assert!(warning.contains(&format!("-bogus{}", i + 3)), "{warnings:?}");
        }
    }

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
        model.validate();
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

    /// IEEE 1801 §6.45 / §6.46: PST supplies and their state entries must
    /// reference declared supplies and port states; referenced supply sets must
    /// exist. The subset reports these as elaboration warnings.
    #[test]
    fn pst_and_supply_set_references_are_validated() {
        let valid = "
set_design_top top
create_power_domain PD_OK -elements {.}
create_supply_net VDD
create_supply_net VSS
add_port_state VDD -state {MainVolt 1.0}
add_port_state VSS -state {ZeroVolt 0.0}
create_supply_set SS_OK -function {power VDD}
associate_supply_set SS_OK -handle {PD_OK.primary}
create_pst ok_pst -supplies {VDD VSS}
add_pst_state ON -pst ok_pst -state {MainVolt ZeroVolt}
";
        let glue = glue_for(DESIGN, "top", valid, None);
        assert!(
            !glue.report.iter().any(|r| r.contains("PST 'ok_pst'")),
            "valid PST should not warn: {:?}",
            glue.report
        );

        let invalid = format!(
            "{valid}
create_power_domain PD_MISSING -elements {{.}} -supply {{primary SS_MISSING}}
associate_supply_set SS_MISSING -handle {{PD_MISSING.primary}}
associate_supply_set SS_OK -handle {{PD_UNKNOWN.primary}}
create_pst bad_pst -supplies {{NO_SUPPLY VSS}}
add_pst_state BAD -pst bad_pst -state {{MainVolt}}
"
        );
        let glue = glue_for(DESIGN, "top", &invalid, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("PST 'bad_pst': undeclared supply 'NO_SUPPLY'"),
            "missing supply warning:\n{report}"
        );
        assert!(
            report.contains("state 'BAD' has 1 supply entry for 2 supplies"),
            "state count warning:\n{report}"
        );
        assert!(
            report.contains(
                "PST 'bad_pst': state 'BAD' on supply 'NO_SUPPLY' has undeclared port state 'MainVolt'"
            ),
            "missing port-state warning:\n{report}"
        );
        assert!(
            report.contains(
                "supply set 'SS_MISSING' referenced by domain 'PD_MISSING' is not created"
            ),
            "missing supply-set warning:\n{report}"
        );
        assert!(
            report.contains(
                "supply set 'SS_MISSING' referenced by associate_supply_set is not created"
            ),
            "associate missing supply-set warning:\n{report}"
        );
        assert!(
            report.contains(
                "associate_supply_set: unknown supply-intent object 'PD_UNKNOWN' in handle 'PD_UNKNOWN.primary'"
            ),
            "associate unknown-domain warning:\n{report}"
        );
    }

    /// IEEE 1801 §6.6: a PST state names one port state per PST supply and a port
    /// state is either "off" or a voltage, so the state follows the supply nets.
    /// The glue re-evaluates the states on every supply change and the UPF package
    /// exposes the same evaluation to testbenches.
    #[test]
    fn pst_states_advance_with_the_supply_nets() {
        let upf = "
set_design_top top
create_power_domain PD_TOP -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD_TOP -primary_power_net VDD -primary_ground_net VSS
add_port_state VDD -state {MainVolt 1.0}
add_port_state VSS -state {ZeroVolt 0.0}
create_pst ok_pst -supplies {VDD VSS}
add_pst_state ON -pst ok_pst -state {MainVolt ZeroVolt}
add_pst_state OFF -pst ok_pst -state {off ZeroVolt}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.items.contains("int upf_pst__0 = -1;"),
            "state cache:\n{}",
            glue.items
        );
        assert!(
            glue.items
                .contains("always @(upf__VDD or upf__VDD_partial or upf__VDD_v or upf__VSS or upf__VSS_partial or upf__VSS_v) begin"),
            "sensitivity must follow the PST supplies:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains(
                "if ((upf__VDD === 1'b1 && !upf__VDD_partial && upf__VDD_v == 1.0) && (upf__VSS === 1'b1 && !upf__VSS_partial && upf__VSS_v == 0.0)) begin"
            ),
            "ON state predicate:\n{}",
            glue.items
        );
        assert!(
            glue.items
                .contains("if ((upf__VDD === 1'b0) && (upf__VSS === 1'b1 && !upf__VSS_partial && upf__VSS_v == 0.0)) begin"),
            "OFF state predicate:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("state UNDETERMINED"),
            "unmatched supplies must report UNDETERMINED:\n{}",
            glue.items
        );
        assert!(
            glue.package
                .contains("function automatic string get_pst_state(string pst);"),
            "package query:\n{}",
            glue.package
        );
        assert!(
            glue.package.contains(
                "if ((top.upf__VDD === 1'b1 && !top.upf__VDD_partial && top.upf__VDD_v == 1.0) && (top.upf__VSS === 1'b1 && !top.upf__VSS_partial && top.upf__VSS_v == 0.0)) return \"ON\";"
            ),
            "package predicate must use the top-scoped nets:\n{}",
            glue.package
        );
        assert!(
            glue.report
                .iter()
                .any(|r| r.contains("PST ok_pst: states advance with the supply nets")),
            "report:\n{:?}",
            glue.report
        );
    }

    #[test]
    fn repeater_and_power_management_cells_form_a_runtime_mapping_closure() {
        let design = "
module top(input logic a, output logic y);
  logic en, save, restore;
  assign y = a;
endmodule";
        let upf = "
upf_version 3.1
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD -domain PD
create_supply_net VSS -domain PD
create_supply_net VDD_SW -domain PD
set_domain_supply_net PD -primary_power_net VDD_SW -primary_ground_net VSS
create_power_switch SW -domain PD -input_supply_port {in VDD} -output_supply_port {out VDD_SW} -control_port {ctrl en} -on_state {on in {en}}
set_isolation ISO -domain PD -elements {y} -isolation_signal en -isolation_sense high -clamp_value 0
set_level_shifter LS -domain PD -rule both
set_retention RET -domain PD -retention_supply PD.primary -save_signal {save posedge} -restore_signal {restore negedge}
set_repeater REP -domain PD -elements {y} -repeater_supply PD.primary
create_supply_set REP_SS -function {power VDD} -function {ground VSS}
set_repeater REP -domain PD -elements {y} -repeater_supply REP_SS -update
define_always_on_cell -cells {AO1} -power VDD -ground VSS -power_switchable VDD_SW -ground_switchable VSS
define_diode_clamp -cells {DIO1} -data_pins {Y} -type power -power VDD -ground VSS
define_isolation_cell -cells {ISO1} -power VDD -ground VSS -enable EN
define_level_shifter_cell -cells {LS1} -input_power_pin A -output_power_pin Y -input_ground_pin A -output_ground_pin Y
define_power_switch_cell -cells {SW1} -type header -stage_1_enable {EN} -stage_1_output {OUT} -power_switchable VDD_SW -power VDD
define_retention_cell -cells {RET1} -power VDD -ground VSS -cell_type {flop} -save_function {SAVE} -restore_function {RESTORE}
map_power_switch SW -lib_cells {SW1} -port_map {{ctrl ctrl} {in in} {out out}}
map_repeater_cell REP -domain PD -lib_cells {AO1}
map_retention_cell RET -domain PD -lib_cells {RET1} -lib_cell_type flop -port_map {{save save} {restore restore}}
map_isolation_cell ISO -domain PD -lib_cells {ISO1}
map_level_shifter_cell LS -domain PD -lib_cells {LS1}
use_interface_cell -strategy ISO -domain PD -lib_cells {ISO1}
";
        let glue = glue_for(design, "top", upf, None);
        assert!(!glue.report.iter().any(|r| r.contains("not created") || r.contains("does not exist") || r.contains("must")), "unexpected PMU validation error: {:?}", glue.report);
        assert!(glue.items.contains("upf_repeater__REP_y"), "{}", glue.items);
        assert!(glue.items.contains("force y = 'x"), "{}", glue.items);
        assert!(glue.items.contains("(upf__VDD === 1'b1 && !upf__VDD_partial) && (upf__VSS === 1'b1 && !upf__VSS_partial)"), "{}", glue.items);
        assert_eq!(glue.report.iter().filter(|r| r.starts_with("define_")).count(), 6);
        assert_eq!(glue.report.iter().filter(|r| r.starts_with("map_") || r.starts_with("use_interface_cell")).count(), 6);
    }

    #[test]
    fn power_management_cell_definitions_reject_inconsistent_constraints() {
        let upf = "
upf_version 3.0
define_power_switch_cell -cells {BAD_SW} -type header -power_switchable VDD_SW -power VDD -ground_switchable VSS -ground VSS
define_isolation_cell -cells {BAD_ISO} -power VDD -ground VSS
define_retention_cell -cells {BAD_RET} -save_function {CLK} -restore_function {CLK}
map_power_switch UNKNOWN -lib_cells {NOT_DEFINED}
";
        let report = glue_for("module top; endmodule", "top", upf, None).report;
        assert!(report.iter().any(|w| w.contains("supply pins do not match")));
        assert!(report.iter().any(|w| w.contains("exactly one of -enable")));
        assert!(report.iter().any(|w| w.contains("must not be identical")));
        assert!(report.iter().any(|w| w.contains("UNKNOWN' does not exist")));
        assert!(report.iter().any(|w| w.contains("no compatible UPF power-management definition")));
    }

    #[test]
    fn repeater_and_cell_definitions_are_rejected_for_upf_2009() {
        let upf = "
upf_version 2.0
set_repeater REP -domain PD -repeater_supply_set SS
define_always_on_cell -cells {AO1} -power VDD -ground VSS
";
        let report = glue_for("module top; endmodule", "top", upf, None).report;
        assert!(report.iter().any(|w| w.contains("not part of IEEE 1801-2009")));
        assert!(report.iter().any(|w| w.contains("definitions were added in IEEE 1801-2013")));
    }

    /// A PST whose supplies cannot be resolved reports the states instead of
    /// generating a predicate that reads a net that does not exist.
    #[test]
    fn pst_with_unresolvable_supply_stays_report_only() {
        let upf = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_pst odd_pst -supplies {VDD NO_SUCH_NET}
add_pst_state ON -pst odd_pst -state {MainVolt ZeroVolt}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(!glue.items.contains("upf_pst__0"), "{}", glue.items);
        assert!(
            !glue.package.contains("get_pst_state"),
            "{}",
            glue.package
        );
        assert!(
            glue.report
                .iter()
                .any(|r| r.contains("PST odd_pst: parsed and reported only")),
            "report:\n{:?}",
            glue.report
        );
    }

    /// IEEE 1801 §6.5: `add_power_state <domain> -state {<name> -supply_expr
    /// {<expr>}}` declares the domain's abstract power states. Before this
    /// change the command was only recognised and reported as "parsed but not
    /// simulated"; the declarations are now modelled and surfaced in the report
    /// (evaluation and the `get_power_state` query follow in the next step).
    #[test]
    fn add_power_state_declarations_are_modelled() {
        let upf = "
set_design_top top
create_power_domain PD_TOP -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD_TOP -primary_power_net VDD -primary_ground_net VSS
add_power_state PD_TOP -state {ON -supply_expr {power == FULL_ON}} -state {STANDBY -supply_expr {power == ON && ground == ON}} -state {OFF -supply_expr {power == OFF}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("power state PD_TOP (domain): ON, STANDBY, OFF declared"),
            "power state declarations missing:\n{report}"
        );
        assert!(
            report.contains("  ON <- power == FULL_ON")
                && report.contains("  STANDBY <- power == ON && ground == ON")
                && report.contains("  OFF <- power == OFF"),
            "state expressions not captured in declaration order:\n{report}"
        );
        assert!(
            !report.contains("'add_power_state' parsed but not simulated"),
            "add_power_state still reported as unmodelled:\n{report}"
        );
    }

    /// A state without `-supply_expr` cannot be evaluated, and a state declared
    /// twice keeps its first declaration: both are reported instead of being
    /// silently dropped.
    #[test]
    fn add_power_state_reports_unevaluable_and_duplicate_states() {
        let upf = "
set_design_top top
create_power_domain PD_TOP -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD_TOP -primary_power_net VDD -primary_ground_net VSS
add_power_state PD_TOP -state {ON -supply_expr {power == FULL_ON}} -state {ON -supply_expr {power == OFF}} -state {NOEXPR}
add_power_state PD_NOPE -state {ON -supply_expr {power == FULL_ON}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("power state PD_TOP (domain): ON, NOEXPR declared"),
            "duplicate state should not be reported twice:\n{report}"
        );
        assert!(
            report.contains("  ON <- power == FULL_ON") && !report.contains("  ON <- power == OFF"),
            "first declaration should win:\n{report}"
        );
        assert!(
            report.contains(
                "add_power_state 'PD_TOP': state 'ON' is already declared; a redefinition needs -update (IEEE 1801 §6.5.1)"
            ),
            "duplicate state warning missing:\n{report}"
        );
        assert!(
            report.contains("add_power_state 'PD_TOP': state 'NOEXPR' has neither -supply_expr nor -logic_expr; declared only and never active"),
            "unevaluable state warning missing:\n{report}"
        );
        assert!(
            report.contains("add_power_state: 'PD_NOPE' is neither a power domain nor a supply set"),
            "unknown domain warning missing:\n{report}"
        );
    }

    /// IEEE 1801 §6.5 with the §6.10 supply-set handle functions: a declared
    /// power state is evaluated against the domain's supplies. `power` and
    /// `ground` resolve through the primary supply set, `PD.primary.power`
    /// through the domain handle, and `UPF::get_power_state` exposes the result.
    /// Before this change the states were reported and never evaluated.
    #[test]
    fn power_states_evaluate_supply_set_handles() {
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
associate_supply_set SS -handle {PD.primary}
add_power_state PD -state {ON -supply_expr {power == FULL_ON && ground == ON}} -state {STANDBY -supply_expr {PD.primary.power == ON}} -state {OFF -supply_expr {power == OFF}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.package
                .contains("function automatic string get_power_state(string object);"),
            "package query missing:\n{}",
            glue.package
        );
        assert!(
            glue.package.contains("\"PD\": return top.upf_ps__0;"),
            "the query should read the evaluated state:\n{}",
            glue.package
        );
        assert!(
            glue.items.contains(
                "upf_ps_act__0_0 = (((upf__VDD === 1'b1 && !upf__VDD_partial) && (upf__VSS === 1'b1)));"
            ),
            "supply handle predicate wrong:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("upf_ps_act__0_1 = ((upf__VDD === 1'b1));"),
            "domain handle predicate wrong:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("upf_ps_act__0_2 = ((upf__VDD === 1'b0));"),
            "off predicate wrong:\n{}",
            glue.items
        );
        assert!(
            glue.items
                .contains("string upf_ps__0 = \"UNDETERMINED\";")
                && glue.items.contains("Power state 'PD' is"),
            "power-state machine missing:\n{}",
            glue.items
        );
        assert!(
            glue.report.iter().any(|r| {
                r.contains("power state PD (domain): 3 state(s) evaluated")
            }),
            "report:\n{:?}",
            glue.report
        );
    }

    /// A power-state expression that names a supply the model cannot resolve
    /// stays report-only instead of reading a net that does not exist.
    #[test]
    fn power_state_expression_with_an_unresolved_handle_is_reported_only() {
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
add_power_state PD -state {ON -supply_expr {PD.secondary.power == ON}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains(
                "power state PD: state ON (cannot resolve supply reference 'PD.secondary.power') reported only"
            ),
            "report:\n{report}"
        );
        assert!(
            !glue.package.contains("get_power_state"),
            "no state can be evaluated:\n{}",
            glue.package
        );
    }

    /// IEEE 1801 §9.7 (UPF 3.1): `-save_condition` / `-restore_condition` gate
    /// one event and `-retention_condition` gates both. An event outside the
    /// powered window is reported instead of silently dropped.
    #[test]
    fn retention_conditions_gate_save_and_restore() {
        let design = "
module top;
  logic clk = 0; logic mode = 1; logic save_sig = 0; logic restore_sig = 0;
  logic [3:0] q;
  always @(posedge clk) q <= q + 4'd1;
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention ret -domain PD -elements {.} -save_signal {save_sig posedge} -restore_signal {restore_sig negedge} -save_condition {!clk} -retention_condition {mode}
";
        let glue = glue_for(design, "top", upf, None);
        let items = &glue.items;
        assert!(
            items.contains(
                "if (upf_pd__PD && (1'b1) && ((mode) && (!clk))) begin"
            ),
            "save gate missing:\n{items}"
        );
        assert!(
            items.contains("retention 'ret': save event with the domain powered"),
            "save edge-case warning missing:\n{items}"
        );
        assert!(
            items.contains("retention 'ret': restore event with the domain powered"),
            "restore edge-case warning missing:\n{items}"
        );
    }

    /// IEEE 1801 §9.7 (core#26): a save event that arrives while the domain is
    /// powered off captures the corrupted state, so the saved copy is destroyed
    /// and a later restore gives X. It used to be ignored (with a warning),
    /// which left the earlier copy to be restored. A save that a condition
    /// gates off while the domain is powered does not touch the copy.
    #[test]
    fn a_save_while_the_domain_is_off_destroys_the_saved_copy() {
        let design = "
module top;
  logic clk = 0; logic save_sig = 0; logic restore_sig = 0;
  logic [3:0] q;
  always @(posedge clk) q <= q + 4'd1;
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention ret -domain PD -elements {q} -save_signal {save_sig posedge} -restore_signal {restore_sig posedge}
";
        let items = glue_for(design, "top", upf, None).items;
        assert!(
            items.contains("if (!(upf_pd__PD)) upf_ret__0_valid = 0;"),
            "a save while off must destroy the saved copy:\n{items}"
        );
    }

    /// IEEE 1801-2024 §9.7.4, 2018/2015 §9.7.2, 2013 §9.6.1 (core#746): the
    /// retained value is corrupted when the domain is off and the save signal
    /// is active AND the save condition is true. A save event whose condition is
    /// false while the domain is off leaves the earlier copy intact, and prints
    /// no warning either.
    #[test]
    fn a_save_while_off_with_a_false_condition_keeps_the_saved_copy() {
        let design = "
module top;
  logic clk = 0; logic save_sig = 0; logic restore_sig = 0; logic en = 1;
  logic [3:0] q;
  always @(posedge clk) q <= q + 4'd1;
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention ret -domain PD -elements {q} -save_signal {save_sig posedge} -restore_signal {restore_sig posedge} -save_condition {en}
";
        let items = glue_for(design, "top", upf, None).items;
        assert!(
            items.contains("if (!(upf_pd__PD) && (en)) upf_ret__0_valid = 0;"),
            "the invalidation must wait for the save condition:\n{items}"
        );
        assert!(
            !items.contains("if (!(upf_pd__PD)) upf_ret__0_valid = 0;"),
            "an ungated invalidation destroys the copy on a false condition:\n{items}"
        );
        assert!(
            items.contains("if ($time != 0 && (en)) $display"),
            "the warning follows the same condition:\n{items}"
        );
    }

    /// IEEE 1801-2009 §6.47 (UPF 2.0): the save/restore sensitivity defaults to
    /// `high` when omitted; a level-sensitive event fires at its trailing edge.
    #[test]
    fn retention_upf2_sensitivity_defaults_to_high() {
        let design = "
module top;
  logic retn = 0;
  logic q;
  always @(posedge retn) q <= 1'b1;
endmodule
";
        let upf = "
set_design_top top
upf_version 2.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention ret -domain PD -elements {q} -save_signal {retn} -restore_signal {retn}
";
        let glue = glue_for(design, "top", upf, None);
        assert_eq!(
            glue.items.matches("always @(negedge retn)").count(),
            2,
            "both save and restore must default to high (trailing edge negedge):\n{}",
            glue.items
        );
        assert!(
            !glue.items.contains("always @*"),
            "UPF 2.0 has no continuous restore period:\n{}",
            glue.items
        );
    }

    /// IEEE 1801-2024 §6.53 (UPF 4.0): a level-sensitive restore has leading
    /// and trailing events and restores continuously throughout the restore
    /// period, unlike UPF 2.0/2.1/3.0/3.1 where only the trailing edge applies.
    #[test]
    fn retention_upf4_level_restore_is_continuous() {
        let design = "
module top;
  logic retn = 0;
  logic q;
  always @(posedge retn) q <= 1'b1;
endmodule
";
        let head = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention ret -domain PD -elements {q} -save_signal {retn high} -restore_signal {retn low}
";
        let upf4 = format!("upf_version 4.0\n{head}");
        let glue4 = glue_for(design, "top", &upf4, None);
        assert!(
            glue4.items.contains("always @(negedge retn)"),
            "level-sensitive save uses the trailing edge:\n{}",
            glue4.items
        );
        assert!(
            glue4.items.contains("always @*") &&
                glue4.items.contains("(upf_ret__0_valid)") &&
                glue4.items.contains("(retn === 1'b0)") &&
                glue4.items.contains("force q = upf_ret__0;") &&
                glue4.items.contains("release q;"),
            "UPF 4.0 level-sensitive restore must force the retained value continuously:\n{}",
            glue4.items
        );
        let upf3 = format!("upf_version 3.0\n{head}");
        let glue3 = glue_for(design, "top", &upf3, None);
        assert!(
            glue3.items.contains("always @(posedge retn)") &&
                !glue3.items.contains("always @*"),
            "UPF 3.0 level-sensitive restore uses only the trailing edge:\n{}",
            glue3.items
        );
    }

    /// IEEE 1801 §9.7: a retention strategy retains the selected storage, so a
    /// queue or array selected by it is exempt from the power-down emptying
    /// instead of being cleared.
    #[test]
    fn retained_collections_are_exempt_from_the_power_down_emptying() {
        let design = "
module top;
  logic clk = 0;
  int q[$];
  always @(posedge clk) q.push_back(1);
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention ret -domain PD -elements {.}
";
        let glue = glue_for(design, "top", upf, None);
        assert!(
            !glue.items.contains("q.delete()"),
            "a selected collection must not be emptied:\n{}",
            glue.items
        );
        assert!(
            glue.report
                .iter()
                .any(|r| r.contains("retention exempt:") && r.contains("q")),
            "report:\n{:?}",
            glue.report
        );
    }

    /// IEEE 1801 §6.49 (core#11): a retention strategy with no save, restore or
    /// condition control still keeps the power-down value. The register reads
    /// X while its domain is off, as it does under a controlled strategy, and
    /// takes the value it had at power-down back at power-up. It used to be
    /// exempt from the corruption, so it showed the retained value while off.
    #[test]
    fn uncontrolled_retention_reads_x_while_off_and_returns_at_power_up() {
        let design = "
module top;
  logic clk = 0;
  logic [3:0] q;
  always @(posedge clk) q <= q + 4'd1;
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention ret -domain PD -elements {q}
";
        let glue = glue_for(design, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("unknown save_signal edge")
                && !report.contains("unknown restore_signal edge"),
            "a strategy with no controls has no event to check:\n{report}"
        );
        let items = glue.items;
        assert!(
            items.contains("upf_kept__0 = q;") && items.contains("upf_kept__0_valid = 1;"),
            "the power-down value must be kept:\n{items}"
        );
        assert!(
            items.contains("force q = "),
            "the register must be corrupted while the domain is off:\n{items}"
        );
        assert!(
            !items.contains("force q = q"),
            "the register must not be held while the domain is off:\n{items}"
        );
        assert!(
            items.contains("if (upf_kept__0_valid)") && items.contains("q = upf_kept__0;"),
            "the kept value must be loaded at power-up:\n{items}"
        );
        let release = items.find("release q;").expect("release at power-up");
        let load = items.find("q = upf_kept__0;").expect("load at power-up");
        assert!(release < load, "the load must follow the release:\n{items}");
    }

    const UNCONTROLLED_DESIGN: &str = "
module top;
  logic clk = 0;
  logic mode = 1;
  logic [3:0] q;
  always @(posedge clk) q <= q + 4'd1;
endmodule
";

    /// IEEE 1801-2009 §6.47 allows a retention strategy with no save or restore
    /// signal; 2013 §6.49, 2015 §6.49 and 2018 §6.50 make it an error unless
    /// -retention_condition is given, and 2024 §6.53 requires the signals
    /// (core#745). It is modelled in every revision and reported by revision.
    #[test]
    fn uncontrolled_retention_is_reported_by_revision() {
        let body = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention ret -domain PD -elements {q}
";
        for version in ["", "upf_version 2.1\n", "upf_version 3.0\n", "upf_version 3.1\n", "upf_version 4.0\n"] {
            let glue = glue_for(UNCONTROLLED_DESIGN, "top", &format!("{version}{body}"), None);
            let report = glue.report.join("\n");
            assert!(
                report.contains("set_retention 'ret': no -save_signal/-restore_signal and no -retention_condition is an error in IEEE 1801-2013"),
                "{version:?}: report:\n{report}"
            );
            assert!(glue.items.contains("upf_kept__0 = q;"), "{version:?}:\n{}", glue.items);
        }
        let glue = glue_for(UNCONTROLLED_DESIGN, "top", &format!("upf_version 2.0\n{body}"), None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("set_retention 'ret': no -save_signal/-restore_signal; IEEE 1801-2009 §6.47 allows it"),
            "report:\n{report}"
        );
        assert!(!report.contains("is an error in IEEE 1801-2013"), "report:\n{report}");
        assert!(glue.items.contains("upf_kept__0 = q;"), "{}", glue.items);
    }

    /// IEEE 1801-2013 §9.6.1 a), 2015/2018 §9.7.2 a), 2024 §9.7.4 a) (core#745):
    /// the kept value is corrupted when the retention supply is off. A copy
    /// taken while that supply is off is not valid, a copy loses validity when
    /// the supply falls, and a domain that starts off has no copy to load.
    #[test]
    fn uncontrolled_retention_follows_the_retention_supply() {
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_net VDD_R
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention ret -domain PD -elements {q} -retention_power_net VDD_R -retention_ground_net VSS
";
        let items = glue_for(UNCONTROLLED_DESIGN, "top", upf, None).items;
        assert!(
            items.contains("bit upf_kept__0_valid = 0;"),
            "a copy that was never taken must not be loaded:\n{items}"
        );
        assert!(
            items.contains("always @(") && items.contains(") if (!(") && items.contains("upf_kept__0_valid = 0;\n"),
            "the copy must lose validity when the retention supply falls:\n{items}"
        );
        assert!(
            !items.contains("upf_kept__0_valid = 1;"),
            "the copy is valid only while the retention supply is on:\n{items}"
        );
        assert!(
            items.contains("upf_kept__0_valid = (") && items.contains("VDD_R"),
            "the capture must test the retention supply:\n{items}"
        );
    }

    /// A retention strategy with a condition or one of the 2024 period options
    /// has a control, so it is not the no-controls form and keeps the earlier
    /// behaviour (core#745).
    #[test]
    fn retention_with_a_condition_or_period_is_not_uncontrolled() {
        for option in [
            "-retention_condition {mode}",
            "-save_condition {mode}",
            "-powerdown_period_condition {mode}",
            "-restore_period_condition {mode}",
            "-async_set_reset_effect ignored",
        ] {
            let upf = format!(
                "
set_design_top top
create_power_domain PD -elements {{.}}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention ret -domain PD -elements {{q}} {option}
"
            );
            let glue = glue_for(UNCONTROLLED_DESIGN, "top", &upf, None);
            assert!(
                !glue.items.contains("upf_kept__"),
                "`{option}` is a control:\n{}",
                glue.items
            );
            assert!(
                !glue.report.join("\n").contains("is an error in IEEE 1801-2013"),
                "`{option}`: {:?}",
                glue.report
            );
        }
    }

    /// IEEE 1801 §6.18: `create_logic_net` and `create_logic_port` are modelled
    /// so `connect_logic_net` can be validated; before this change both were
    /// reported as unmodelled and every connection was accepted unreported.
    #[test]
    fn logic_nets_and_ports_are_modelled_and_validated() {
        let valid = "
set_design_top top
create_logic_net LN
create_logic_port LP -direction inout
connect_logic_net LN -ports {LP}
";
        let glue = glue_for(DESIGN, "top", valid, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("logic nets [LN], logic ports [LP]: connection metadata"),
            "logic metadata missing:\n{report}"
        );
        assert!(
            !report.contains("connect_logic_net:"),
            "valid connection must not warn:\n{report}"
        );

        let invalid = "
set_design_top top
connect_logic_net MISSING -ports {NOPE}
";
        let glue = glue_for(DESIGN, "top", invalid, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("connect_logic_net: logic net 'MISSING' is not created"),
            "missing logic net warning:\n{report}"
        );
        assert!(
            report.contains("connect_logic_net: port 'NOPE' is not created"),
            "missing logic port warning:\n{report}"
        );
    }

    /// IEEE 1801 §6.45: level shifters stay transparent, but the recorded
    /// supplies let the run flag an input rail above its output rail.
    #[test]
    fn level_shifter_compares_its_rails() {
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VDD2
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_level_shifter ls -domain PD -elements {.} -input_supply VDD -output_supply VDD2 -applies_to both
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.items.contains(
                "level shifter 'ls': input 'VDD' (%0.2f V) is above output 'VDD2'"
            ),
            "voltage comparison missing:\n{}",
            glue.items
        );
        assert!(
            glue.report.iter().any(|r| r.contains(
                "level shifter ls on PD (applies_to both): transparent, input VDD / output VDD2 compared"
            )),
            "report:\n{:?}",
            glue.report
        );
    }

    /// IEEE 1801 §9.9: a level shifter is transparent while every shifter
    /// supply set is NORMAL and corrupts its shifted ports otherwise.
    #[test]
    fn level_shifter_corrupts_when_any_supply_is_off() {
        let design = "
module core(input logic a, output logic y);
  assign y = a;
endmodule
module top;
  logic a = 1'b1, y;
  core dut(.a(a), .y(y));
endmodule
";
        let upf = "
set_design_top top
create_power_domain PD -elements {dut}
create_supply_net VDD1
create_supply_net VDD2
create_supply_net VSS
create_supply_set SS_IN -function {power VDD1} -function {ground VSS}
create_supply_set SS_OUT -function {power VDD2} -function {ground VSS}
set_level_shifter LS -domain PD -elements {dut/y} -input_supply SS_IN -output_supply SS_OUT
";
        let glue = glue_for(design, "top", upf, None);
        let block = glue
            .items
            .find("upf_shifter__LS_dut_y")
            .expect("the level shifter must emit a corruption process");
        let tail = &glue.items[block..];
        assert!(
            tail.contains("force dut.y = 'x; else release dut.y;"),
            "a non-NORMAL shifter supply must corrupt the shifted port:\n{}",
            glue.items
        );
        let line_start = glue.items[..block].rfind('\n').map_or(0, |p| p + 1);
        let line_end = glue.items[block..]
            .find('\n')
            .map_or(glue.items.len(), |p| block + p);
        let sensitivity = &glue.items[line_start..line_end];
        assert!(
            sensitivity.contains("upf__VDD1") && sensitivity.contains("upf__VDD2"),
            "all shifter supply rails must be sensitive:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.54/§6.56/§6.4: version, simstate behavior and port states
    /// are validated and the behavior is applied to the selected HDL model.
    #[test]
    fn version_simstate_and_port_state_are_validated() {
        let valid = "
set_design_top top
upf_version 3.1
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
add_port_state VDD -state {HV 1.0}
set_simstate_behavior ENABLE -models {top}
";
        let glue = glue_for(DESIGN, "top", valid, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("upf_version 3.1 (IEEE 1801-2018 (UPF 3.1)): the options of the parsed commands are checked against it"),
            "version metadata missing:\n{report}"
        );
        assert!(
            report.contains("simstate behavior ENABLE on models [top]: applied to internal corruption"),
            "simstate runtime behavior missing:\n{report}"
        );

        let invalid = "
set_design_top top
upf_version 3.x
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
add_port_state VDD -state {HV 1.0} -state {HV 0.8} -state {BAD x}
set_simstate_behavior CORRUPT -domain PD_UNKNOWN
";
        let glue = glue_for(DESIGN, "top", invalid, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("upf_version: '3.x' is not a <major>.<minor> version"),
            "version warning missing:\n{report}"
        );
        assert!(
            report.contains("add_port_state 'VDD': duplicate state 'HV'"),
            "duplicate state warning missing:\n{report}"
        );
        assert!(
            report.contains("add_port_state 'VDD': state 'BAD' has non-numeric voltage 'x'"),
            "voltage warning missing:\n{report}"
        );
        assert!(
            report.contains("set_simstate_behavior 'CORRUPT': unknown power domain 'PD_UNKNOWN'"),
            "simstate domain warning missing:\n{report}"
        );
    }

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
            glue.items.contains("((clk) === 1'b1)") && glue.items.contains("((d) === 1'b1)"),
            "both ON conditions must contribute to the switch result:\n{}",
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
            glue.items
                .contains("upf__VDD_SW = invalid ? 1'bx : conducting;"),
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

    /// IEEE 1801 §6.20: `-elements {.}` names the scope instance. When the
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

    /// IEEE 1801 §9.5 / §9.5.3: storage inside an instance array must be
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

    /// IEEE 1801 §9.5 / §9.5.3: generate-for and generate-if scopes are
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
            glue.package
                .contains("if (!upf_apply(\"supply_off\", path, 1'b0, 1'b0, 0.0)) return 0;"),
            "{}",
            glue.package
        );
        assert!(
            glue.package
                .contains("if (!upf_apply(\"supply_on\", path, 1'b1, 1'b0, value)) return 0;"),
            "{}",
            glue.package
        );
        assert!(
            glue.package
                .contains("if (!upf_apply(\"supply_partial_on\", path, 1'b1, 1'b1, value)) return 0;"),
            "{}",
            glue.package
        );
    }

    /// IEEE 1801 §6.26, §6.20 (core#327): `create_supply_set` + `create_power_domain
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
            glue.items
                .contains("wire upf_pd__PD_SW = (upf__VDD_SW === 1'b1 && !upf__VDD_SW_partial) && (upf__VSS === 1'b1 && !upf__VSS_partial);"),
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

    /// IEEE 1801 §6.41: `-clamp_value latch` is a keeper cell, so the glue
    /// samples the port into a register and forces the port to that register.
    /// A constant clamp here would replace the pre-isolation value instead of
    /// holding it.
    #[test]
    fn isolation_latch_clamp_holds_the_sampled_value() {
        let design = "
module core(input logic iso, output logic q);
  assign q = 1'b1;
endmodule
module tb;
  logic iso = 1'b0;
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
set_isolation iso0 -domain PD -applies_to outputs -clamp_value latch -isolation_signal iso -isolation_sense high
";
        let glue = glue_for(design, "tb", upf, Some("/tb/dut"));
        let decl = glue
            .items
            .find("logic [0:0] upf_iso__0;")
            .expect("latch clamp must declare a keeper register");
        let capture = glue
            .items
            .find("upf_iso__0 = q;")
            .expect("the glue must sample the isolated port");
        let hold = glue
            .items
            .find("force q = upf_iso__0;")
            .expect("the glue must force the sampled value");
        assert!(
            decl < capture && capture < hold,
            "declare before sampling, and sample before forcing:\n{}",
            glue.items
        );
        assert!(
            !glue.items.contains("force q = '0;"),
            "a latch clamp must not force a constant:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("clamp latch"),
            "the isolation message must name the latch clamp:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.49 (core#329): a leaf variable named by `set_retention
    /// -elements {u_ret/r}` keeps its power-down value (core#11) while siblings
    /// are corrupted for good.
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
            glue.items.contains("force u.u_ret.w = 'x;"),
            "sibling w must still be corrupted:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("force u.u_ret.r = 'x;"),
            "retained leaf r reads X while off, as a controlled strategy does:\n{}",
            glue.items
        );
        assert!(
            !glue.items.contains("force u.u_ret.r = u.u_ret.r;"),
            "retained leaf r must not be held while off:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("upf_kept__0 = u.u_ret.r;")
                && glue.items.contains("u.u_ret.r = upf_kept__0;"),
            "retained leaf r must keep its power-down value (core#11):\n{}",
            glue.items
        );
        assert!(
            !glue.items.contains("upf_kept__0 = u.u_ret.w;"),
            "sibling w must not be kept:\n{}",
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
            glue.items.contains("upf_kept__0 = u.r;") || glue.items.contains("upf_kept__1 = u.r;"),
            "all domain storage must be retained by default (core#11):\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("upf_kept__0 = u.n;") || glue.items.contains("upf_kept__1 = u.n;"),
            "all domain storage must be retained by default (core#11):\n{}",
            glue.items
        );
        assert!(glue.items.contains("release u.r;"), "{}", glue.items);
        assert!(glue.items.contains("release u.n;"), "{}", glue.items);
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

    /// IEEE 1801 §6.49 (core#337, core#11): a retained module instance keeps
    /// its registers' power-down values and gives them back on power-up. The
    /// registers read X while the domain is off.
    #[test]
    fn retention_keeps_retained_instance_values_across_power_down() {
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
        assert!(!glue.items.contains("force u.u_ret.q ="), "{}", glue.items);
        assert!(
            glue.items.contains("upf_kept__0 = u.u_ret.r;")
                && glue.items.contains("u.u_ret.r = upf_kept__0;"),
            "retained r must keep its power-down value:\n{}",
            glue.items
        );
        assert!(
            !glue.items.contains("force u.u_ret.r = u.u_ret.r;"),
            "retained r must not be frozen while off:\n{}",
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
            glue.items.contains("&& ((clk) === 1'b1)) begin\n      invalid = 1;"),
            "conflict guard must AND the on/off conditions:\n{}",
            glue.items
        );
    }
    /// IEEE 1801-2024 §6.23: "All states not covered by the on, on_partial, off
    /// and error states are anonymous error states." An error state makes the
    /// switch output undetermined; before this change an uncovered control
    /// combination silently powered the domain down.
    #[test]
    fn uncovered_control_state_is_an_anonymous_error_state() {
        let design = "
module top;
  logic clk = 0;
  logic en = 0;
  logic [3:0] q = 4'h5;
endmodule
";
        let upf = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_supply_net VDD_SW
create_power_switch SW1 -input_supply_port {vin VDD} -output_supply_port {vout VDD_SW} -control_port {a clk} -control_port {b en} -on_state {ON vin {a & b}} -off_state {OFF {!a & !b}}
";
        let glue = glue_for(design, "top", upf, None);
        assert!(
            glue.items.contains("anonymous error state"),
            "an uncovered control combination must be an error state:\n{}",
            glue.items
        );
        // The guard is the complement of the union of on, off and error
        // states, which is what makes the output undetermined.
        assert!(
            glue.items.contains("if (!(((clk & en) === 1'b1)"),
            "the guard must OR every declared state expression:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("((!clk & !en) === 1'b1)"),
            "the declared off_state must take part in the coverage guard:\n{}",
            glue.items
        );
    }

    /// IEEE 1801-2024 §6.23: `-switch_type` selects the switch model and
    /// constrains the other options; it is no longer parsed-and-ignored.
    #[test]
    fn switch_type_rules_are_checked() {
        let upf = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_supply_net VDD_SW
create_power_switch FG -switch_type fine_grain -input_supply_port {vin VDD} -control_port {a clk} -on_state {ON vin {a}}
create_power_switch CG -input_supply_port {vin VDD} -control_port {a clk} -on_state {ON vin {a}}
create_power_switch BO -switch_type both -output_supply_port {vout VDD_SW} -input_supply_port {vin VDD} -control_port {a clk} -on_state {ON vin {a}}
create_power_switch FI -switch_type fine_grain -instances {u_sw0 u_sw1} -output_supply_port {vout VDD_SW} -input_supply_port {vin VDD} -control_port {a clk} -on_state {ON vin {a}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("fine_grain requires -instances"),
            "a fine-grain switch without -instances must be reported:\n{report}"
        );
        assert!(
            report.contains("-output_supply_port is ignored for -switch_type fine_grain"),
            "a fine-grain switch must ignore its output supply port:\n{report}"
        );
        assert!(
            report.contains("coarse_grain requires -output_supply_port"),
            "a coarse-grain switch without an output supply port must be reported:\n{report}"
        );
        // The fine-grain switch is implemented in the HDL: no glue drives it.
        assert!(
            report.contains("fine grain, implemented by 0 instance(s)"),
            "a fine-grain switch must be described by its instances:\n{report}"
        );
        assert!(
            report.contains("fine grain, implemented by 2 instance(s): u_sw0,u_sw1"),
            "the instance list must be kept for the switch description:\n{report}"
        );
        // `both` is a legal coarse-grain model when the output port exists.
        assert!(
            !report.contains("switch_type both requires"),
            "a coarse-grain switch with an output port is legal:\n{report}"
        );
    }

    /// IEEE 1801-2015 (UPF 3.0) introduced `-switch_type` and `-instances`.
    /// A file that declares an earlier revision must keep the coarse-grain
    /// model — the switch still drives its output — and the options it may not
    /// use are reported against its own revision.
    #[test]
    fn switch_type_does_not_change_an_earlier_revision() {
        let upf = "
set_design_top top
upf_version 2.1
create_supply_net VDD
create_supply_net VSS
create_supply_net VDD_SW
create_power_switch FG -switch_type fine_grain -output_supply_port {vout VDD_SW} -input_supply_port {vin VDD} -control_port {a clk} -on_state {ON vin {a}} -instance {u_sw0}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("option -switch_type is not part of IEEE 1801-2013 (UPF 2.1)"),
            "a 2.1 file may not use -switch_type:\n{report}"
        );
        // IEEE 1801-2013 spells the option -instance, so it is legal here and
        // must not be reported as unknown.
        assert!(
            !report.contains("option -instance is not part of"),
            "-instance belongs to IEEE 1801-2013:\n{report}"
        );
        // The fine-grain rules do not exist in 2.1, and the switch is modelled
        // as the coarse-grain switch the revision describes.
        assert!(
            !report.contains("fine_grain requires -instances")
                && !report.contains("-output_supply_port is ignored"),
            "fine-grain rules must not apply to a 2.1 file:\n{report}"
        );
        assert!(
            report.contains("power switch FG: VDD -> VDD_SW"),
            "the 2.1 switch must still drive its output:\n{report}"
        );
    }

    /// IEEE 1801-2013 lists `-output_supply_port` as required and IEEE
    /// 1801-2015 made it optional for fine-grain switches, so the message a
    /// 2.1 file gets must name the syntax rule, not `-switch_type`.
    #[test]
    fn missing_output_port_message_follows_the_revision() {
        let upf = "
set_design_top top
upf_version 2.1
create_supply_net VDD
create_supply_net VSS
create_power_switch CG -input_supply_port {vin VDD} -control_port {a clk} -on_state {ON vin {a}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("'create_power_switch' CG: -output_supply_port is required (IEEE 1801 §6.18)"),
            "a 2.1 file is told the port is required:\n{report}"
        );
    }

    /// IEEE 1801-2018 renamed `-instance` to `-instances`; the old spelling is
    /// reported and does not satisfy the fine-grain instance requirement.
    #[test]
    fn earlier_instance_spelling_is_reported_from_upf_3_0_on() {
        let upf = "
set_design_top top
upf_version 3.0
create_supply_net VDD
create_supply_net VSS
create_power_switch FG -switch_type fine_grain -input_supply_port {vin VDD} -control_port {a clk} -on_state {ON vin {a}} -instance {u_sw0}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("option -instance is not part of IEEE 1801-2015 (UPF 3.0)"),
            "-instance is not the 3.0 spelling:\n{report}"
        );
        assert!(
            report.contains("fine_grain requires -instances"),
            "the reported spelling must not satisfy -instances:\n{report}"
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

    /// IEEE 1801-2024 §9.6.7 (core#760): on the transition to NORMAL the
    /// level-sensitive logic is re-evaluated. A released variable keeps its
    /// value (IEEE 1800-2023 §10.6.2), so every release in the power-up branch
    /// is followed by a request to re-run the blocks that write it, after all
    /// the releases and before the power-up message.
    #[test]
    fn power_up_asks_for_the_level_sensitive_blocks_to_rerun() {
        let design = "
module dut(input logic clk);
  logic [3:0] a, b;
  always_comb a = 4'h5;
  always_latch if (clk) b = 4'h6;
endmodule
module top;
  logic clk = 1;
  dut u_dut(.clk(clk));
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
        let items = &glue.items;
        let up = items.find("is powered up").expect("power-up message");
        let last_release = items.rfind("release u_dut.").expect("a release");
        for var in ["u_dut.a", "u_dut.b"] {
            let want = format!("$__xz_upf_reeval({var});");
            let at = items
                .find(&want)
                .unwrap_or_else(|| panic!("missing `{want}`:\n{items}"));
            assert!(at > last_release, "re-run before the last release:\n{items}");
            assert!(at < up, "re-run after the power-up message:\n{items}");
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
            glue.items
                .contains("upf_pd__u1_PD = (upf__u1_VDD === 1'b1 && !upf__u1_VDD_partial) && (upf__u1_VSS === 1'b1 && !upf__u1_VSS_partial)")
                && glue
                    .items
                    .contains("upf_pd__u2_PD = (upf__u2_VDD === 1'b1 && !upf__u2_VDD_partial) && (upf__u2_VSS === 1'b1 && !upf__u2_VSS_partial)"),
            "domain supplies mixed across scopes:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("always @(u1.iso_n)") && glue.items.contains("always @(u2.iso_n)"),
            "isolation controls mixed across scopes:\n{}",
            glue.items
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

    /// IEEE 1801 §6.32: while a `load_upf -scope <inst>` file is parsed the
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
    /// IEEE 1801 §6.41: `-no_isolation` suppresses isolation on the selected
    /// elements, overriding a domain-wide clamp strategy.
    #[test]
    fn no_isolation_overrides_a_domain_wide_strategy() {
        let design = "
module core(input logic iso, output logic q);
  assign q = 1'b1;
endmodule
module tb;
  logic iso = 0, q;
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
        for selector in ["q", "dut/q"] {
            let with_veto = format!(
                "{upf}\nset_isolation iso_off -domain PD -elements {{{selector}}} -no_isolation\n"
            );
            let glue = glue_for(design, "tb", &with_veto, Some("/tb/dut"));
            assert!(
                !glue.items.contains("force q = '0;"),
                "no_isolation on `{selector}` must veto the clamp:\n{}",
                glue.items
            );
        }
        let glue = glue_for(design, "tb", upf, Some("/tb/dut"));
        assert!(
            glue.items.contains("force q = '0;"),
            "the positive strategy must clamp without a veto:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.47: PARTIAL_ON is translated to FULL_ON for the purpose
    /// of evaluating a power domain's supply state. The domain must therefore
    /// stay up while its primary power is PARTIAL_ON.
    #[test]
    fn partial_on_translation_full_on_keeps_domain_up() {
        let with_translation = format!("{ROOT_UPF}\nset_partial_on_translation FULL_ON\n");
        let glue = glue_for(DESIGN, "top", &with_translation, None);
        let domain = glue
            .items
            .lines()
            .find(|line| line.contains("wire upf_pd__PD_TOP"))
            .expect("missing domain power wire");
        assert!(
            !domain.contains("_partial"),
            "FULL_ON translation must ignore the partial flag: {domain}"
        );

        let glue = glue_for(DESIGN, "top", ROOT_UPF, None);
        let domain = glue
            .items
            .lines()
            .find(|line| line.contains("wire upf_pd__PD_TOP"))
            .expect("missing domain power wire");
        assert!(
            domain.contains("!upf__VDD_partial"),
            "without translation PARTIAL_ON must not be FULL_ON: {domain}"
        );
    }

    /// IEEE 1801 §6.47: the translation value is an enum, and conflicting
    /// values in one description are an error rather than a silent last-win.
    #[test]
    fn partial_on_translation_rejects_invalid_and_conflicting_values() {
        let parse = |upf: &str| -> Result<Model, String> {
            let path = std::env::temp_dir().join(format!(
                "xezim_core_upf_partial_translation_{}_{}.upf",
                std::process::id(),
                upf.len()
            ));
            std::fs::write(&path, upf).unwrap();
            let mut model = Model::default();
            let result = parse_upf_file(path.to_str().unwrap(), &mut model, &mut HashMap::new(), 0)
                .map(|_| model);
            std::fs::remove_file(&path).ok();
            result
        };
        assert!(parse("set_partial_on_translation PARTIAL_ON\n").is_err());
        assert!(parse("set_partial_on_translation FULL_ON\nset_partial_on_translation OFF\n").is_err());
        assert!(parse("set_partial_on_translation OFF\nset_partial_on_translation OFF\n").is_ok());
    }

    // -----------------------------------------------------------------------
    // IEEE 1801 revision-dependent options and semantics
    // -----------------------------------------------------------------------

    /// Two power domains with a supply set associated to each `primary` handle.
    const TWO_DOMAINS: &str = "
create_power_domain PD1 -elements {.}
create_power_domain PD2 -elements {u_b}
create_supply_net VDD
create_supply_net VDD2
create_supply_net VSS
set_domain_supply_net PD1 -primary_power_net VDD -primary_ground_net VSS
set_domain_supply_net PD2 -primary_power_net VDD2 -primary_ground_net VSS
create_supply_set SS1 -function {power VDD} -function {ground VSS}
associate_supply_set SS1 -handle PD1.primary
create_supply_set SS2 -function {power VDD2} -function {ground VSS}
associate_supply_set SS2 -handle PD2.primary
";

    #[test]
    fn level_shifter_options_are_checked_against_the_declared_revision() {
        // UPF 3.0 added -applies_to_boundary and renamed the rail options
        // from -input_supply_set to -input_supply.
        let older = format!(
            "set_design_top top
upf_version 2.1
{TWO_DOMAINS}
set_level_shifter ls_ok -domain PD2 -applies_to inputs -input_supply_set PD1.primary -output_supply_set PD2.primary
set_level_shifter ls_new -domain PD2 -applies_to_boundary lower -input_supply PD1.primary -output_supply PD2.primary
"
        );
        let glue = glue_for(DESIGN, "top", &older, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains(
                "'set_level_shifter' ls_new: option -applies_to_boundary is not part of IEEE 1801-2013 (UPF 2.1)"
            ),
            "3.0-only option accepted in 2.1:\n{report}"
        );
        assert!(
            report.contains(
                "'set_level_shifter' ls_new: option -input_supply is not part of IEEE 1801-2013 (UPF 2.1)"
            ),
            "3.1-only spelling accepted in 2.1:\n{report}"
        );
        assert!(
            !report.contains("ls_ok: option -input_supply_set"),
            "-input_supply_set is the 2.1 spelling:\n{report}"
        );

        let newer = format!(
            "set_design_top top
upf_version 3.1
{TWO_DOMAINS}
set_level_shifter ls_ok -domain PD2 -applies_to_boundary lower -input_supply PD1.primary -output_supply PD2.primary
set_level_shifter ls_old -domain PD2 -input_supply_set PD1.primary -output_supply_set PD2.primary -location sibling
"
        );
        let glue = glue_for(DESIGN, "top", &newer, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains(
                "'set_level_shifter' ls_old: option -input_supply_set is not part of IEEE 1801-2018 (UPF 3.1)"
            ),
            "3.0 spelling accepted in 3.1:\n{report}"
        );
        assert!(
            !report.contains("ls_ok: option -applies_to_boundary"),
            "-applies_to_boundary is 3.0+ syntax:\n{report}"
        );
        assert!(
            report.contains(
                "'set_level_shifter' ls_old: -location sibling is not part of IEEE 1801-2018 (UPF 3.1); allowed: self|other|parent|fanout"
            ),
            "2.1-only -location value accepted in 3.1:\n{report}"
        );
    }

    #[test]
    fn level_shifter_rails_resolve_through_supply_set_references() {
        // The rail options take a supply set reference, so `PD1.primary` must
        // resolve to the set's power net before the rails are compared.
        let upf = format!(
            "set_design_top top
upf_version 3.1
{TWO_DOMAINS}
set_level_shifter ls -domain PD2 -applies_to inputs -input_supply PD1.primary -output_supply PD2.primary
"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("level shifter ls on PD2 (applies_to inputs): transparent, input VDD / output VDD2 compared"),
            "rails should resolve through the supply sets:\n{report}"
        );
        assert!(
            glue.items
                .contains("level shifter 'ls': input 'VDD' (%0.2f V) is above output 'VDD2'"),
            "the rail comparison should name the supply nets:\n{}",
            glue.items
        );
        assert!(
            !report.contains("is neither a supply set nor a supply net"),
            "a `<domain>.primary` handle is a supply set:\n{report}"
        );
    }

    #[test]
    fn supply_set_states_feed_domain_logic_expr_states() {
        // IEEE 1801 §6.5: `-supply_expr` declares the state of a supply set,
        // a domain state uses `-logic_expr` over those states.
        let upf = format!(
            "set_design_top top
upf_version 3.1
{TWO_DOMAINS}
add_power_state PD1.primary -state {{ON {{-supply_expr {{power == `{{FULL_ON, 1.8}}}} -simstate NORMAL}}}}
add_power_state PD2.primary -state {{OFF {{-supply_expr {{power == `{{OFF, 0.0}}}} -simstate CORRUPT}}}}
add_power_state PD1 -state {{PM1 {{-logic_expr {{PD1.primary == ON && PD2.primary == OFF}}}}}}
"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("supply state SS1 (supply set): ON declared"),
            "supply set states should be modelled:\n{report}"
        );
        assert!(
            report.contains("power state PD1 (domain): PM1 declared"),
            "the system-level state should be reported:\n{report}"
        );
        assert!(
            !report.contains("reported only"),
            "both states should resolve:\n{report}"
        );
        // PM1 must be selected by a predicate over both domains' power nets.
        let pm1 = glue
            .items
            .lines()
            .find(|l| {
                l.contains("upf_ps_act__")
                    && l.contains(" = (")
                    && l.contains("upf__VDD ")
                    && l.contains("upf__VDD2 ")
            })
            .unwrap_or_default();
        assert!(
            pm1.contains("VDD ") && pm1.contains("VDD2 "),
            "PM1 should be a predicate over both domains: {pm1}"
        );
        assert!(
            glue.package
                .lines()
                .any(|l| l.contains("\"PD1\": return top.upf_ps__")),
            "get_power_state should expose the system-level state:\n{}",
            glue.package
        );
    }

    /// IEEE 1801 §6.5.6 e)/f): a supply expression and a simstate describe a
    /// supply set state, never a domain state; `-complete` is a real option
    /// (§6.5.6 n) and an `-illegal` state is still evaluated so the run can
    /// report it once it becomes active (§6.5.6 m).
    #[test]
    fn power_state_options_are_checked_against_the_object_kind() {
        let upf = format!(
            "set_design_top top
upf_version 3.1
{TWO_DOMAINS}
add_power_state PD1 -state {{ON -supply_expr {{power == FULL_ON}} -simstate NORMAL}}
add_power_state PD1 -state {{BAD -supply_expr {{power == FULL_ON}} -illegal}} -complete
"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains(
                "add_power_state 'PD1': -simstate NORMAL on the domain state 'ON' is not allowed by IEEE 1801 §6.5.6 f)"
            ),
            "simstate must not qualify a domain state:\n{report}"
        );
        assert!(
            report.contains(
                "-supply_expr {power == FULL_ON} on the domain state 'ON' is not allowed by IEEE 1801 §6.5.6 e)"
            ),
            "a supply expression must not define a domain state:\n{report}"
        );
        assert!(
            report.contains("power state PD1 (domain): ON, BAD with -complete declared"),
            "the states and -complete should be reported:\n{report}"
        );
        assert!(
            report.contains(
                "power state PD1: state(s) BAD declared -illegal and reported when they become active"
            ),
            "an illegal state must be reported when it matches:\n{report}"
        );
        assert!(
            glue.items.contains(
                "$error(\"[UPF] Time: %0t, power state '%s' of 'PD1' is active but declared -illegal\""
            ),
            "the illegal state needs a runtime check:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("matches none of the declared states, and the command is -complete"),
            "-complete must turn an unmatched combination into an error:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.45/§6.46/§6.51: an option the syntax does not list is
    /// reported, and an option that is listed but not modelled says so instead
    /// of disappearing. Before this change both were dropped silently.
    #[test]
    fn options_are_checked_against_the_published_syntax() {
        let upf = "
set_design_top top
create_power_domain PD -elements {.} -element {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_level_shifter ls -domain PD -elements {.} -rule low_to_high -threshold 0.2 -applies_to inputs
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains(
                "'create_power_domain' PD: -element is not an option of the command in IEEE 1801-2015 (§6.20)"
            ),
            "a misspelled option must be reported:\n{report}"
        );
        assert!(
            report.contains(
                "'set_level_shifter' ls: -rule is parsed but has no effect in this subset"
            ) && report.contains("'set_level_shifter' ls: -threshold is parsed but has no effect"),
            "a listed but unmodelled option must be reported:\n{report}"
        );
        assert!(
            !report.contains("-applies_to is not an option"),
            "a listed option must not be reported:\n{report}"
        );
    }

    /// IEEE 1801 §6.22, §6.44, §6.49: option checking must cover the power
    /// switch and the legacy *control commands as well. Before this change
    /// a misspelled option on any of them was silently swallowed, and the
    /// switch options the subset does not act on were accepted without the
    /// "parsed but has no effect" report promised by the guide.
    #[test]
    fn options_are_checked_on_switch_and_control_commands() {
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
create_power_switch SW -domain PD -input_supply_port {vin VDD} -output_supply_port {vout VDD} -control_port {en en} -on_state {on vin {en}} -element typoBAD -switch_type coarse_grain -ack_port {vack ack {en}}
set_isolation iso0 -domain PD -applies_to outputs -clamp_value 0 -isolation_signal en
set_isolation_control iso0 -domain PD -isolation_signal en -element typoBAD2
set_retention ret0 -domain PD -elements {.} -save_signal {en high}
set_retention_control ret0 -domain PD -save_signal {en high} -element typoBAD3
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains(
                "'create_power_switch' SW: -element is not an option of the command in IEEE 1801-2015 (§6.22)"
            ),
            "a misspelled switch option must be reported:\n{report}"
        );
        assert!(
            report.contains(
                "'set_isolation_control' iso0: -element is not an option of the command in IEEE 1801-2015 (§6.44)"
            ),
            "a misspelled isolation-control option must be reported:\n{report}"
        );
        assert!(
            report.contains(
                "'set_retention_control' ret0: -element is not an option of the command in IEEE 1801-2015 (§6.49)"
            ),
            "a misspelled retention-control option must be reported:\n{report}"
        );
        assert!(
            !report.contains("-ack_port is parsed but has no effect")
                && glue.items.contains("assign ack ="),
            "IEEE 1801 §9.2.2: -ack_port must drive the acknowledge net:\n{report}"
        );
        // IEEE 1801-2024 §6.23: -switch_type is now acted on, so it must not be
        // reported as having no effect.
        assert!(
            !report.contains("-switch_type is parsed but has no effect"),
            "-switch_type is modelled and must not be reported as unmodelled:\n{report}"
        );
        assert!(
            !report.contains("-on_state is not an option")
                && !report.contains("-control_port is not an option"),
            "listed switch options must not be reported as unknown:\n{report}"
        );
    }

    /// IEEE 1801 §9.3: when several unrelated power states are active at the
    /// same time the current state is the predefined ERROR state. Before this
    /// change the first declaration silently won.
    #[test]
    fn parallel_unrelated_power_states_select_the_error_state() {
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
associate_supply_set SS -handle {PD.primary}
add_power_state PD -state {A -supply_expr {power == ON}} -state {B -supply_expr {power == ON}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.items.contains("upf_ps_next__0 = \"ERROR\";"),
            "parallel unrelated states must be an error:\n{}",
            glue.items
        );
        assert!(
            glue.items
                .contains("several unrelated states are active at once"),
            "the ambiguity must be reported:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("!UPF::upf_refines(upf_ps_deep__0, \"A\")"),
            "the chain check must run per active state:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.5.1: a hierarchical state name refines another state, so
    /// `ON` and `ON.TURBO` may be active together and the most refined state is
    /// the current one instead of an ambiguity error.
    #[test]
    fn the_most_refined_power_state_is_the_current_state() {
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
associate_supply_set SS -handle {PD.primary}
add_power_state PD -state {ON -supply_expr {power == ON}} -state {ON.TURBO -supply_expr {power == ON}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.items
                .contains("if (upf_ps_act__0_1 && 1 > upf_ps_best__0) begin upf_ps_best__0 = 1; upf_ps_deep__0 = \"ON.TURBO\"; end"),
            "a refined state must be deeper than its abstract state:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("!UPF::upf_refines(upf_ps_deep__0, \"ON\")"),
            "the abstract state must be recognised as a refinement:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("upf_ps_next__0 = upf_ps_deep__0;"),
            "the most refined state must become current:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.5.6 g)/o): `-update` may not change a simstate that was
    /// already given, and `-complete` forbids a later fundamental state.
    #[test]
    fn update_and_complete_follow_the_power_state_restrictions() {
        let upf = format!(
            "set_design_top top
upf_version 3.1
{TWO_DOMAINS}
add_power_state PD1.primary -state {{ON {{-supply_expr {{power == `{{FULL_ON, 1.8}}}} -simstate NORMAL}}}}
add_power_state PD1.primary -update -state {{ON {{-supply_expr {{power == `{{FULL_ON, 1.8}}}} -simstate CORRUPT}}}}
add_power_state PD2 -state {{ON.TURBO -supply_expr {{power == FULL_ON}}}}
add_power_state PD2 -state {{ON -supply_expr {{power == FULL_ON}}}} -complete
add_power_state PD2 -update -state {{SLEEP -supply_expr {{power == OFF}}}}
"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains(
                "-update for state 'ON' changes its simstate from NORMAL to CORRUPT, which IEEE 1801 §6.5.6 g) forbids"
            ),
            "a simstate may not change after it is given:\n{report}"
        );
        assert!(
            report.contains(
                "state 'SLEEP' is a new fundamental state after -complete, which IEEE 1801 §6.5.6 o) forbids"
            ),
            "a fundamental state after -complete must be reported:\n{report}"
        );
        assert!(
            report.contains(
                "power state PD2: state ON.TURBO (refines 'ON', which is not an earlier state of the same object) reported only"
            ),
            "a refinement needs its abstract state first:\n{report}"
        );
    }

    // ---- 10-gap batch: IEEE 1801 diagnostics/semantics regressions ----

    /// IEEE 1801 §6.5.1: `-power_expr` is a legal state option (it takes an
    /// expression over a power model). Its tokens must be consumed as one value
    /// rather than re-parsed as separate unknown options.
    #[test]
    fn power_expr_is_consumed_as_one_state_option() {
        let upf = format!(
            "set_design_top top\n{TWO_DOMAINS}\nadd_power_state PD1 -state {{OFF -power_expr {{VDD == 0}}}}\n"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("unknown option -power_expr"),
            "-power_expr is a published option:\n{report}"
        );
        assert!(
            !report.contains("unknown option -VDD")
                && !report.contains("unknown option -==")
                && !report.contains("unknown option -0"),
            "the expression must not be split into options:\n{report}"
        );
        assert!(
            report.contains("needs a power model") || report.contains("-power_expr only"),
            "the state should be reported as power-model-only:\n{report}"
        );
    }

    /// IEEE 1801 §9.3: the current power state is defined at time 0, before
    /// any supply transition. A bare `always @(sensitivity)` does not fire for
    /// initial variable values, so the state must also be computed at #0.
    #[test]
    fn power_state_is_computed_at_time_zero() {
        let upf = format!(
            "set_design_top top\n{TWO_DOMAINS}\nadd_power_state PD1 -state {{OFF -supply_expr {{power == 0}}}}\nadd_power_state PD1 -state {{ON -supply_expr {{power == FULL_ON}}}}\n"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        let items = &glue.items;
        assert!(
            items.contains("initial begin\n    #0;\n    upf_ps_act__0_0"),
            "the power state must be evaluated at #0:\n{items}"
        );
        assert!(
            items.contains("always @(") && items.contains("upf_ps_act__0_0 = ("),
            "and re-evaluated on supply changes:\n{items}"
        );
    }

    /// IEEE 1801 §4.3 / §6.4: `off` is a legal symbolic port-state voltage.
    #[test]
    fn add_port_state_accepts_off_voltage() {
        let upf = "set_design_top top\ncreate_supply_port VDD -direction in\nadd_port_state VDD -state {OFF off}\nadd_port_state VDD -state {ON 1.0}\n";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("non-numeric voltage 'off'"),
            "off is a legal port-state value:\n{report}"
        );
    }

    /// IEEE 1801 §6.44: `-isolation_sense` publishes only `high` and `low`.
    #[test]
    fn invalid_isolation_sense_is_reported() {
        let upf = format!(
            "{ROOT_UPF}\nset_isolation iso0 -domain PD_TOP -applies_to outputs -clamp_value 0 -isolation_signal clk -isolation_sense sideways\n"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("invalid -isolation_sense 'sideways'"),
            "an invalid sense must be reported:\n{report}"
        );
    }

    /// IEEE 1801 §6.26: `create_supply_set -function` publishes `power` and
    /// `ground` (and the other handle functions); an unknown role is reported.
    #[test]
    fn invalid_supply_set_function_role_is_reported() {
        let upf = "set_design_top top\ncreate_supply_net VDD\ncreate_supply_set SS -function {bogus VDD}\n";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("unknown -function role 'bogus'"),
            "an invalid function role must be reported:\n{report}"
        );
    }

    /// IEEE 1801 §6.10 a): user-defined supply-set handles such as
    /// `PD_TOP.backup` are legal `-handle` targets, not only `<domain>.primary`.
    #[test]
    fn user_defined_associate_supply_set_handle_is_modelled() {
        let upf = format!(
            "{ROOT_UPF}\ncreate_supply_set SS -function {{power VDD}}\nassociate_supply_set SS -handle {{PD_TOP.backup}}\n"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        assert!(
            !glue.report.join("\n").contains("is not modelled"),
            "a user-defined domain handle must be modelled (IEEE 1801 §6.10):\n{:?}",
            glue.report
        );
        assert!(
            glue.package.contains("\"PD_TOP.backup\""),
            "the handle must be visible in the UPF API:\n{}",
            glue.package
        );
    }

    /// IEEE 1801 §6.24: `-resolve` is a published `create_supply_net` option
    /// with no simulation effect in this subset; it must be reported as such.
    #[test]
    fn unmodelled_supply_net_options_are_reported() {
        let upf = "set_design_top top\ncreate_supply_net VDD -resolve bogus -reuse other\ncreate_supply_net VSS\n";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("-resolve is parsed but has no effect"),
            "-resolve must be reported as unmodelled:\n{report}"
        );
        assert!(
            report.contains("-reuse is parsed but has no effect"),
            "-reuse must be reported as unmodelled:\n{report}"
        );
    }

    /// IEEE 1801 §6.20: `-atomic` is a published `create_power_domain` option
    /// with no simulation effect in this subset.
    #[test]
    fn unmodelled_domain_atomic_option_is_reported() {
        let upf = "set_design_top top\ncreate_supply_net VDD\ncreate_supply_net VSS\ncreate_power_domain PD -elements {.} -atomic\nset_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS\n";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("-atomic is parsed but has no effect"),
            "-atomic must be reported as unmodelled:\n{report}"
        );
    }

    /// IEEE 1801 §6.25: `-direction` publishes only in/out/inout.
    #[test]
    fn invalid_supply_port_direction_is_reported() {
        let upf = "set_design_top top\ncreate_supply_port P -direction sideways\n";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("invalid -direction 'sideways'"),
            "an invalid direction must be reported:\n{report}"
        );
    }

    /// IEEE 1801 §6.26: re-referencing a created supply set without -update,
    /// and -update on a set never created, are both errors (reported here).
    #[test]
    fn supply_set_redeclaration_and_undefined_update_are_reported() {
        let dup = "set_design_top top\ncreate_supply_net VDD\ncreate_supply_set SS -function {power VDD}\ncreate_supply_set SS -function {ground VDD}\n";
        let glue = glue_for(DESIGN, "top", dup, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("'SS': already created; -update is required"),
            "a duplicate supply set must be reported:\n{report}"
        );

        let upd = "set_design_top top\ncreate_supply_net VDD\ncreate_supply_set SS -update -function {power VDD}\n";
        let glue = glue_for(DESIGN, "top", upd, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("'SS': -update names a supply set that was not previously created"),
            "an update of an undefined supply set must be reported:\n{report}"
        );

        // -update of an existing set is accepted without a diagnostic.
        let ok = "set_design_top top\ncreate_supply_net VDD\ncreate_supply_set SS -function {power VDD}\ncreate_supply_set SS -update -function {ground VDD}\n";
        let glue = glue_for(DESIGN, "top", ok, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("already created") && !report.contains("was not previously created"),
            "a valid -update must not be reported:\n{report}"
        );
    }

    /// IEEE 1801 §6.45: `-applies_to_boundary` publishes only lower/upper/both.
    #[test]
    fn invalid_level_shifter_boundary_is_reported() {
        let upf = format!(
            "{ROOT_UPF}\nset_level_shifter LS -domain PD_TOP -applies_to_boundary sideways\n"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("invalid -applies_to_boundary 'sideways'"),
            "an invalid boundary must be reported:\n{report}"
        );
    }

    /// IEEE 1801 §6.49/§6.50: `-domain` on a retention strategy names an
    /// existing power domain (isolation and level shifter already check this).
    #[test]
    fn retention_with_unknown_domain_is_reported() {
        let upf = format!("{ROOT_UPF}\nset_retention RET -domain PD_MISSING -elements {{u_b}}\n");
        let glue = glue_for(DESIGN, "top", &upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("set_retention 'RET': unknown power domain 'PD_MISSING'"),
            "an unknown retention domain must be reported:\n{report}"
        );
    }

    /// IEEE 1801 §6.14: `connect_supply_net` names a net that must exist.
    #[test]
    fn connect_supply_net_with_undeclared_net_is_reported() {
        let upf = "set_design_top top\ncreate_supply_port VDD -direction in\nconnect_supply_net NO_NET -ports {VDD}\n";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("connect_supply_net: supply net 'NO_NET' has not been created"),
            "an undeclared connected net must be reported:\n{report}"
        );
    }

    /// IEEE 1801 §6.46: `set_partial_on_translation` translates PARTIAL_ON only
    /// for power-state evaluation. A PST's port-state predicates must still
    /// match the declared FULL_ON/OFF states: a PARTIAL_ON rail matches neither
    /// the OFF port state nor a FULL_ON voltage state.
    #[test]
    fn pst_port_states_ignore_partial_on_translation() {
        let mk = |translation: &str| {
            format!(
                "set_design_top top\ncreate_supply_port VDD -direction in\nadd_port_state VDD -state {{ON 1.0}}\nadd_port_state VDD -state {{OFF off}}\ncreate_pst PST -supplies {{VDD}}\nadd_pst_state OFFLINE -pst PST -state {{OFF}}\nadd_pst_state ACTIVE -pst PST -state {{ON}}\nset_partial_on_translation {translation}\n"
            )
        };
        for translation in ["OFF", "FULL_ON"] {
            let glue = glue_for(DESIGN, "top", &mk(translation), None);
            // OFF is strictly rail === 0; a nonzero-voltage state requires FULL_ON.
            assert!(
                glue.items.contains("(upf__VDD === 1'b0)"),
                "PST OFF must be a strict OFF for {translation}:\n{}",
                glue.items
            );
            assert!(
                glue.items.contains("(upf__VDD === 1'b1 && !upf__VDD_partial && upf__VDD_v == 1.0)"),
                "PST FULL_ON state must exclude PARTIAL_ON for {translation}:\n{}",
                glue.items
            );
        }
    }

    /// IEEE 1801 §6.5: a specified voltage is part of a supply expression,
    /// and §9.3.2 requires both the defining expression and the supply
    /// expression to evaluate to True for the power state to be active.
    #[test]
    fn power_state_voltage_and_expression_priority_are_modelled() {
        let upf = "set_design_top top
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
add_power_state SS -state {LOW -supply_expr {power == `{FULL_ON, 0.8}}} -state {HIGH -supply_expr {power == `{FULL_ON, 1.0}}}
add_power_state SS -state {BOTH -supply_expr {power == OFF} -logic_expr {SS == HIGH}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.items
                .contains("upf_ps_act__0_0 = ((upf__VDD === 1'b1 && !upf__VDD_partial && upf__VDD_v == 0.8));"),
            "0.8 V state must check the voltage:\n{}",
            glue.items
        );
        assert!(
            glue.items
                .contains("upf_ps_act__0_1 = ((upf__VDD === 1'b1 && !upf__VDD_partial && upf__VDD_v == 1.0));"),
            "1.0 V state must check the voltage:\n{}",
            glue.items
        );
        // §9.3.2: the third state conjoins its logic expression (-supply_expr
        // evaluates to False here) rather than raising a runtime error.
        assert!(
            glue.items.contains(
                "upf_ps_act__0_2 = (((upf__VDD === 1'b1 && !upf__VDD_partial && upf__VDD_v == 1.0)) && ((upf__VDD === 1'b0)));"
            ),
            "both expression forms must be conjoined:\n{}",
            glue.items
        );
        assert!(
            !glue.items.contains("supply expression is false while its logic expression is true"),
            "a false supply expression must not raise a runtime $error:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.4: `off` and a declared 0.0 V state are distinct. A ground
    /// rail at FULL_ON is on at 0.0 V, so a PST state naming it must not match
    /// a powered-down rail.
    #[test]
    fn zero_volt_port_state_is_not_off() {
        let upf = "set_design_top top
create_supply_net VDD
create_supply_net VSS
add_port_state VSS -state {ZERO 0.0}
add_port_state VSS -state {OFF off}
create_pst PST -supplies {VSS}
add_pst_state GROUND_ON -pst PST -state {ZERO}
add_pst_state GROUND_OFF -pst PST -state {OFF}
create_supply_set SS -function {ground VSS}
add_power_state SS -state {GND -supply_expr {ground == ZERO}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.items.contains(
                "if ((upf__VSS === 1'b1 && !upf__VSS_partial && upf__VSS_v == 0.0))"
            ),
            "0.0 V state must match an on rail at 0.0 V:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("upf__VSS === 1'b0"),
            "the off state must still match a powered-down rail:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains(
                "upf_ps_act__0_0 = ((upf__VSS === 1'b1 && !upf__VSS_partial && upf__VSS_v == 0.0));"
            ),
            "supply expression must use a declared 0.0 V port state:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.23: re-creating a PST with the same name should be flagged
    /// (other declared objects such as logic nets already check duplicates).
    #[test]
    fn duplicate_pst_is_reported() {
        let upf = "set_design_top top\ncreate_supply_net VDD\ncreate_pst PST1 -supplies {VDD}\ncreate_pst PST1 -supplies {VDD}\n";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("create_pst: 'PST1' declared twice"),
            "a duplicate PST must be reported:\n{report}"
        );
    }

    /// IEEE 1801 mandatory rules that were silently accepted (batch 608b):
    /// mutual-exclusion of veto/control options, connect_supply_net forms,
    /// domain supply association, function re-assignment, published value
    /// sets, and the defined upf_version values.
    #[test]
    fn published_1801_rules_are_reported() {
        let report_for = |upf: &str| glue_for(DESIGN, "top", upf, None).report.join("\n");

        // §6.41/§6.44: -no_isolation is exclusive with the control options.
        let r = report_for("set_design_top top\ncreate_power_domain PD -elements {.}\nset_isolation iso -domain PD -no_isolation -isolation_signal s -clamp_value 0\n");
        assert!(r.contains("-no_isolation is mutually exclusive with -isolation_signal"), "{r}");

        // §6.14: connect_supply_net needs one of -ports/-pg_type.
        let r = report_for("set_design_top top\ncreate_supply_net VDD\nconnect_supply_net VDD\n");
        assert!(r.contains("neither -ports nor -pg_type is specified"), "{r}");
        // §6.14: -ports is exclusive with -domain.
        let r = report_for("set_design_top top\ncreate_supply_net VDD\ncreate_power_domain PD -elements {.}\nconnect_supply_net VDD -ports {P} -domain PD\n");
        assert!(r.contains("-ports is mutually exclusive with -domain"), "{r}");

        // §6.45: -no_shift is exclusive with the supply options.
        let r = report_for("set_design_top top\ncreate_power_domain PD -elements {.}\nset_level_shifter ls -domain PD -no_shift -input_supply_set VDD\n");
        assert!(r.contains("-no_shift is mutually exclusive with -input_supply_set"), "{r}");

        // §6.39/§6.42: a domain's primary association may be set only once,
        // and the net must exist.
        let r = report_for("set_design_top top\ncreate_supply_net VDD\ncreate_supply_net VSS\ncreate_power_domain PD -elements {.}\nset_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS\nset_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS\n");
        assert!(r.contains("primary power/ground association is already set"), "{r}");
        let r = report_for("set_design_top top\ncreate_power_domain PD -elements {.}\nset_domain_supply_net PD -primary_power_net NO_NET -primary_ground_net NO_GND\n");
        assert!(r.contains("primary power net 'NO_NET' has not been created"), "{r}");
        assert!(r.contains("primary ground net 'NO_GND' has not been created"), "{r}");

        // §6.26: one function may not map to two different nets.
        let r = report_for("set_design_top top\ncreate_supply_net VDD\ncreate_supply_net VDD2\ncreate_supply_set SS -function {power VDD} -function {power VDD2}\n");
        assert!(r.contains("-function power associates two different nets"), "{r}");

        // §6.45/§6.44: published value sets for -applies_to variants.
        let r = report_for("set_design_top top\ncreate_power_domain PD -elements {.}\nset_level_shifter ls -domain PD -applies_to sideways\n");
        assert!(r.contains("invalid -applies_to 'sideways'"), "{r}");
        let r = report_for("set_design_top top\ncreate_power_domain PD -elements {.}\nset_isolation iso -domain PD -applies_to_boundary sideways -clamp_value 0 -isolation_signal s\n");
        assert!(r.contains("invalid -applies_to_boundary 'sideways'"), "{r}");

        // §6.54: only the revisions defined by IEEE 1801 are legal.
        let r = report_for("set_design_top top\nupf_version 9.9\n");
        assert!(r.contains("'9.9' is not a defined IEEE 1801 revision"), "{r}");
        let r = report_for("set_design_top top\nupf_version 4.0\n");
        assert!(
            !r.contains("is not a defined IEEE 1801 revision"),
            "IEEE 1801-2024 (UPF 4.0) must be accepted:\n{r}"
        );
        assert!(
            r.contains("upf_version 4.0 (IEEE 1801-2024 (UPF 4.0))"),
            "4.0 must map to the 1801-2024 revision:\n{r}"
        );
    }

    /// IEEE 1801 §6.4/§6.6: `add_port_state` may be repeated for the same
    /// supply port, and `*` in `add_pst_state` is a don't-care entry.
    #[test]
    fn pst_dont_care_and_incremental_port_states_are_modelled() {
        let upf = "set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
add_port_state VDD -state {HI 1.0}
add_port_state VDD -state {LO off}
add_port_state VSS -state {ZERO 0.0}
create_pst PST -supplies {VDD VSS}
add_pst_state OFFLINE -pst PST -state {LO ZERO}
add_pst_state ON -pst PST -state {HI ZERO}
add_pst_state ANY_VDD -pst PST -state {* ZERO}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("undeclared port state"),
            "all port states and * must be accepted:\n{report}"
        );
        assert!(
            glue.items.contains(
                "if ((upf__VDD === 1'b0) && (upf__VSS === 1'b1 && !upf__VSS_partial && upf__VSS_v == 0.0)) begin"
            ),
            "the second add_port_state command must contribute LO:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains(
                "end else if ((upf__VSS === 1'b1 && !upf__VSS_partial && upf__VSS_v == 0.0)) begin"
            ),
            "* must contribute no predicate term:\n{}",
            glue.items
        );
        assert!(
            glue.package.contains("return \"ANY_VDD\";"),
            "the don't-care state must be queryable:\n{}",
            glue.package
        );
    }

    /// IEEE 1801 §9.3: the current PST state is defined at time 0, before any
    /// supply transition.
    #[test]
    fn pst_state_is_initialized_at_time_zero() {
        let upf = "set_design_top top
create_supply_net VDD
add_port_state VDD -state {HI 1.0}
add_port_state VDD -state {LO off}
create_pst PST -supplies {VDD}
add_pst_state OFFLINE -pst PST -state {LO}
add_pst_state ON -pst PST -state {HI}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.items.contains("int upf_pst__0 = -1;\n  initial begin\n    #0;\n"),
            "PST state must be evaluated at #0:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("PST 'PST' state 'OFFLINE'"),
            "the initial OFFLINE state must be reported:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.5.2: a -logic_expr may test a control signal against a
    /// literal (`enable == 1'b1`), not only object == power_state.
    #[test]
    fn logic_expr_control_signal_comparison_is_evaluated() {
        let upf = "set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_set SS -function {power VDD}
add_power_state SS -state {ON -supply_expr {power == FULL_ON}}
add_power_state PD -domain -state {ACTIVE -logic_expr {clk == 1'b1}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("no power state '1'b1'"),
            "a control literal must not be treated as a power state:\n{report}"
        );
        assert!(
            glue.items.contains("upf_ps_act__1_0 = ((clk == 1'b1));"),
            "the control comparison must activate the state:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("always @(") && glue.items.contains(" or clk) begin"),
            "the power-state process must be sensitive to clk:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.49/§6.50: `-retention_supply_set` is the UPF 2.1 spelling
    /// and `-retention_supply` is the UPF 3.0+ spelling; both accept a
    /// supply-set handle such as `PD.primary`. A declared revision selects
    /// only the spelling defined by that revision.
    #[test]
    fn retention_supply_is_checked_and_resolved_by_revision() {
        let run = |version: &str, option: &str| {
            let upf = format!(
                "set_design_top top
upf_version {version}
create_power_domain PD -elements {{.}}
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {{power VDD}} -function {{ground VSS}}
associate_supply_set SS -handle {{PD.primary}}
set_retention RET -domain PD -{option} PD.primary -save_signal {{clk posedge}} -restore_signal {{clk negedge}}
"
            );
            glue_for(DESIGN, "top", &upf, None)
        };

        let old = run("2.1", "retention_supply_set");
        let report = old.report.join("\n");
        assert!(
            !report.contains("option -retention_supply_set is not part of"),
            "UPF 2.1 must accept -retention_supply_set:\n{report}"
        );
        assert!(
            !report.contains("supply set 'SS' referenced by retention"),
            "a supply-set handle must resolve:\n{report}"
        );
        assert!(
            !old.items.contains("always @(1'b0)"),
            "the retention backup supply must resolve to a real rail:\n{}",
            old.items
        );

        let old_wrong = run("2.1", "retention_supply");
        let report = old_wrong.report.join("\n");
        assert!(
            report.contains(
                "'set_retention' RET: option -retention_supply is not part of IEEE 1801-2013 (UPF 2.1)"
            ),
            "the 3.0 spelling must be rejected for 2.1:\n{report}"
        );
        assert!(
            !old_wrong.items.contains("always @(1'b0)"),
            "an out-of-revision option must not be applied:\n{}",
            old_wrong.items
        );

        let new = run("3.1", "retention_supply");
        let report = new.report.join("\n");
        assert!(
            !report.contains("option -retention_supply is not part of"),
            "UPF 3.1 must accept -retention_supply:\n{report}"
        );
        assert!(
            !report.contains("supply set 'SS' referenced by retention"),
            "a supply-set handle must resolve:\n{report}"
        );
        assert!(
            !new.items.contains("always @(1'b0)"),
            "the retention backup supply must resolve to a real rail:\n{}",
            new.items
        );

        let new_wrong = run("3.1", "retention_supply_set");
        let report = new_wrong.report.join("\n");
        assert!(
            report.contains(
                "'set_retention' RET: option -retention_supply_set is not part of IEEE 1801-2018 (UPF 3.1)"
            ),
            "the 2.1 spelling must be rejected for 3.1:\n{report}"
        );
        assert!(
            !new_wrong.items.contains("always @(1'b0)"),
            "an out-of-revision option must not be applied:\n{}",
            new_wrong.items
        );
    }

    /// IEEE 1801 §6.22: an -on_state Boolean expression is an HDL expression,
    /// so sized literals such as `1'b1` are constants, not control ports.
    #[test]
    fn power_switch_boolean_literal_is_not_a_control_port() {
        let upf = "set_design_top top
create_supply_net VDD
create_supply_net VDD_SW
create_power_switch SW -input_supply_port {vin VDD} -output_supply_port {vout VDD_SW} -control_port {en clk} -on_state {on vin {1'b1}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            !glue.report.iter().any(|r| r.contains("unknown control port")),
            "a numeric literal must not be reported as a control port:\n{:?}",
            glue.report
        );
        assert!(
            glue.items.contains("else if ((1'b1) === 1'b1) begin"),
            "the literal must appear intact in the generated switch:\n{}",
            glue.items
        );
    }

    /// IEEE 1801-2024 (UPF 4.0) §6.48/§6.53 renamed the retention condition
    /// options and deprecated/legacy-ized several strategy options (Annex D).
    #[test]
    fn upf_4_0_option_renames_and_deprecations_are_reported_and_applied() {
        let base = "set_design_top top
upf_version 4.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
associate_supply_set SS -handle {PD.primary}
";
        let loaded = std::env::temp_dir().join("xezim_core_upf_4_0_impl.upf");
        std::fs::write(&loaded, "").unwrap();
        let new = format!(
            "{base}set_retention RET -domain PD -retention_supply PD.primary -save_signal {{clk posedge}} -restore_signal {{clk negedge}} -save_event_condition {{!clk}} -restore_event_condition {{!clk}} -powerdown_period_condition {{!clk}}
set_isolation ISO -domain PD -use_functional_equivalence -isolation_supply PD.primary -isolation_signal clk -clamp_value 0
load_upf {} -implementation
connect_supply_net VDD -ports {{u_b/VDD}} -vcm my_vcm
create_power_domain PD2 -elements {{u_b}} -boundary_supplies {{}}
",
            loaded.display()
        );
        let glue = glue_for(DESIGN, "top", &new, None);
        let report = glue.report.join("\n");
        assert!(!report.contains("is not an option") && !report.contains("is not part of"),
            "UPF 4.0 syntax must be accepted:\n{report}");
        assert!(report.contains("-implementation is parsed but has no effect"),
            "4.0-only option must be reported as unmodelled:\n{report}");
        assert!(report.contains("'connect_supply_net' VDD: -vcm is parsed but has no effect"),
            "4.0-only option must be reported as unmodelled:\n{report}");
        assert!(report.contains("'create_power_domain' PD2: -boundary_supplies is parsed but has no effect"),
            "3.1+ option must be reported as unmodelled:\n{report}");
        assert!(glue.items.contains("&& (!clk)"),
            "renamed retention conditions must still gate the glue:\n{}", glue.items);

        let old = format!(
            "{base}set_retention OLD -domain PD -save_signal {{clk posedge}} -restore_signal {{clk negedge}} -save_condition {{!clk}} -restore_condition {{!clk}} -retention_condition {{!clk}}
set_isolation ISO -domain PD -applies_to_sink_off_clamp 0 -isolation_power_net VDD -isolation_signal clk -clamp_value 0
add_port_state VDD -state {{ON 1.0}}
create_pst PST -supplies {{VDD}}
add_pst_state ON -pst PST -state {{ON}}
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation_control ISO -domain PD -isolation_signal clk -isolation_sense high
"
        );
        let glue = glue_for(DESIGN, "top", &old, None);
        let report = glue.report.join("\n");
        for expected in [
            "'set_retention' OLD: option -save_condition is legacy in IEEE 1801-2024 (UPF 4.0)",
            "'set_retention' OLD: option -restore_condition is legacy in IEEE 1801-2024 (UPF 4.0)",
            "'set_retention' OLD: option -retention_condition is legacy in IEEE 1801-2024 (UPF 4.0)",
            "'set_isolation' ISO: option -applies_to_sink_off_clamp is deprecated in IEEE 1801-2024 (UPF 4.0)",
            "'set_isolation' ISO: option -isolation_power_net is legacy in IEEE 1801-2024 (UPF 4.0)",
            "'add_port_state' VDD: legacy in IEEE 1801-2024 (UPF 4.0), Annex D.2.3.2",
            "'create_pst' PST: legacy in IEEE 1801-2024 (UPF 4.0), Annex D.2.3.7",
            "'add_pst_state' ON: legacy in IEEE 1801-2024 (UPF 4.0), Annex D.2.3.3",
            "'set_domain_supply_net' PD: legacy in IEEE 1801-2024 (UPF 4.0), Annex D.2.3.12",
            "'set_isolation_control' ISO: merged into set_isolation in IEEE 1801-2013 (UPF 2.1)",
        ] {
            assert!(report.contains(expected), "missing diagnostic:\n{report}");
        }
        assert!(!report.contains("is not an option"), "legacy constructs must still load:\n{report}");
    }

    /// The rename boundary for supply, equivalence and power-state options is
    /// UPF 3.0 (1801-2015) or UPF 3.1 (1801-2018) as published, not a single
    /// catch-all version.
    #[test]
    fn option_spellings_follow_declared_revision() {
        let base = "create_power_domain PD1 -elements {u_b}
create_power_domain PD2 -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
";
        let run = |version: &str, extra: &str| {
            let upf = format!("set_design_top top\nupf_version {version}\n{base}{extra}");
            glue_for(DESIGN, "top", &upf, None)
        };

        let v21 = run("2.1", "set_level_shifter ls -domain PD2 -input_supply_set PD1.primary -output_supply_set PD2.primary
set_isolation iso -domain PD2 -isolation_supply_set PD1.primary -use_equivalence
set_retention ret -domain PD2 -retention_supply_set PD1.primary
set_level_shifter bad -domain PD2 -input_supply PD1.primary
set_isolation bad_iso -domain PD2 -isolation_supply PD1.primary -use_functional_equivalence
add_power_state PD1.primary -supply -state {ON {-power_expr {power == FULL_ON}}}
");
        let report = v21.report.join("\n");
        assert!(
            !report.contains("'set_level_shifter' ls: option")
                && !report.contains("'set_isolation' iso: option")
                && !report.contains("'set_retention' ret: option"),
            "2.1 spellings must be accepted:\n{report}"
        );
        for expected in [
            "'set_level_shifter' bad: option -input_supply is not part of IEEE 1801-2013 (UPF 2.1)",
            "'set_isolation' bad_iso: option -isolation_supply is not part of IEEE 1801-2013 (UPF 2.1)",
            "'set_isolation' bad_iso: option -use_functional_equivalence is not part of IEEE 1801-2013 (UPF 2.1)",
            "'add_power_state' PD1.primary: option -power_expr is not part of IEEE 1801-2013 (UPF 2.1)",
        ] {
            assert!(report.contains(expected), "missing 2.1 diagnostic:\n{report}");
        }

        let v30 = run("3.0", "set_level_shifter ls -domain PD2 -input_supply PD1.primary -output_supply PD2.primary -internal_supply PD1.primary
set_isolation iso -domain PD2 -isolation_supply PD1.primary -use_equivalence
set_retention ret -domain PD2 -retention_supply PD1.primary
set_level_shifter bad -domain PD2 -input_supply_set PD1.primary
set_retention bad_ret -domain PD2 -retention_supply_set PD1.primary
");
        let report = v30.report.join("\n");
        assert!(
            !report.contains("'set_level_shifter' ls: option")
                && !report.contains("'set_isolation' iso: option")
                && !report.contains("'set_retention' ret: option"),
            "3.0 spellings must be accepted:\n{report}"
        );
        assert!(report.contains("'set_level_shifter' bad: option -input_supply_set is not part of IEEE 1801-2015 (UPF 3.0)"),
            "3.0 must reject the 2.1 level-shifter spelling:\n{report}");
        assert!(report.contains("'set_retention' bad_ret: option -retention_supply_set is not part of IEEE 1801-2015 (UPF 3.0)"),
            "3.0 must reject the 2.1 retention spelling:\n{report}");

        let v31 = run("3.1", "set_isolation iso -domain PD2 -use_functional_equivalence
create_power_domain PD3 -elements {u_b} -boundary_supplies {}
set_isolation bad -domain PD2 -use_equivalence
set_retention old_ret -domain PD2 -retention_power_net VDD -retention_ground_net VSS
");
        let report = v31.report.join("\n");
        assert!(!report.contains("iso: option") && !report.contains("PD3: -boundary_supplies is not part of"),
            "3.1 spellings must be accepted:\n{report}");
        assert!(report.contains("'set_isolation' bad: option -use_equivalence is not part of IEEE 1801-2018 (UPF 3.1)"),
            "3.1 must reject the old equivalence spelling:\n{report}");
        assert!(report.contains("'set_retention' old_ret: option -retention_power_net is legacy in IEEE 1801-2018 (UPF 3.1)"),
            "3.1 Annex D marks the power-net options legacy:\n{report}");
    }

    /// IEEE 1801 §6.5.6: `-update` only changes the fields it states; a state
    /// declared `-illegal` stays illegal unless `-legal` is written explicitly.
    #[test]
    fn power_state_update_preserves_unspecified_legality() {
        let upf = r#"
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
add_power_state SS -state {ON -logic_expr {clk == 1'b1} -illegal}
add_power_state SS -update -state {ON -logic_expr {!clk}}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("ON <- -logic_expr !clk [illegal]"),
            "the update must keep the existing -illegal flag:\n{report}"
        );
        assert!(
            glue.items.contains("is active but declared -illegal"),
            "the runtime illegal check must remain:\n{}",
            glue.items
        );

        let legal = upf.replace("-logic_expr {!clk}}", "-logic_expr {!clk} -legal}");
        let glue = glue_for(DESIGN, "top", &legal, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("ON <- -logic_expr !clk") && !report.contains("[illegal]"),
            "an explicit -legal must clear the flag:\n{report}"
        );
        assert!(
            !glue.items.contains("is active but declared -illegal"),
            "cleared illegal state must not keep its runtime check:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.5.6 o): after `-complete`, only refinements may be added;
    /// a rejected fundamental state must not be installed in the model either.
    #[test]
    fn power_state_complete_rejects_new_fundamental_state() {
        let upf = r#"
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
add_power_state SS -state {ON -logic_expr {clk == 1'b1}} -complete
add_power_state SS -state {OTHER -logic_expr {!clk}}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("state 'OTHER' is a new fundamental state after -complete"),
            "the forbidden state must be reported:\n{report}"
        );
        assert!(
            !report.contains("OTHER <-"),
            "the forbidden state must not be added to the object:\n{report}"
        );
        assert!(
            !glue.items.contains("\"OTHER\""),
            "the forbidden state must not reach the generated state machine:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.44: a single value in one option is broadcast across the
    /// other positional lists (`-isolation_signal clk` with two senses/clamps
    /// yields two ordered requirements).
    #[test]
    fn isolation_single_value_broadcasts_across_positional_lists() {
        let upf = r#"
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO -domain PD -isolation_signal clk -isolation_sense {high low} -clamp_value {0 1}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("isolation ISO on PD: clamp 0 control clk sense high")
                && report.contains("isolation ISO on PD: clamp 1 control clk sense low"),
            "both positional tuples must be materialised:\n{report}"
        );
        assert!(
            !report.contains("has no -isolation_signal")
                && !report.contains("positional lists"),
            "broadcasting must not warn:\n{report}"
        );
    }

    /// IEEE 1801 §6.44: multiple positional tuples use the right-most active
    /// control and its clamp value; the port releases only when every control
    /// is known inactive, and corrupts on an unknown control.
    #[test]
    fn isolation_positional_tuple_rightmost_active_wins() {
        let design = r#"
module leaf(input logic s1, input logic s2, output logic q);
  assign q = 1'b0;
endmodule
module top;
  logic s1 = 1'b0, s2 = 1'b0;
  logic q;
  leaf u(.s1(s1), .s2(s2), .q(q));
endmodule
"#;
        let upf = r#"
set_design_top top
create_power_domain PD -elements {u}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO -domain PD -elements {u} -applies_to outputs -isolation_signal {s1 s2} -isolation_sense {high low} -clamp_value {0 1}
"#;
        let glue = glue_for(design, "top", upf, None);
        let items = &glue.items;
        let r2 = items
            .find("if ((1'b1) && (s2 === 1'b0)) begin")
            .expect("right-most tuple must be tested first");
        let r1 = items
            .find("else if ((1'b1) && (s1 === 1'b1)) begin")
            .expect("left tuple must follow");
        assert!(r2 < r1, "right-most active tuple must take priority:\n{items}");
        assert!(
            items.contains("else if ((1'b1) && (s1 === 1'b0) && (1'b1) && (s2 === 1'b1)) begin"),
            "release needs every control known inactive:\n{items}"
        );
        let clamp1 = items.find("force q = '1;").expect("s2 active clamps to 1");
        let clamp0 = items.find("force q = '0;").expect("s1 active clamps to 0");
        assert!(clamp1 < clamp0, "clamp values must follow tuple order:\n{items}");
    }

    /// IEEE 1801 §6.41: `-update` modifies an existing isolation strategy; it
    /// must not silently create one when the name was never declared.
    #[test]
    fn isolation_update_requires_existing_strategy() {
        let missing = r#"
set_design_top top
upf_version 3.1
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO -domain PD -update -isolation_signal clk -clamp_value 0
"#;
        let glue = glue_for(DESIGN, "top", missing, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("set_isolation 'ISO': -update names an isolation strategy that was not previously created"),
            "updating an undefined strategy must be reported:\n{report}"
        );
        assert!(
            !report.contains("isolation ISO on PD:"),
            "an undefined strategy must not be created:\n{report}"
        );

        let update = r#"
set_design_top top
upf_version 3.1
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO -domain PD -isolation_signal clk -isolation_sense high -clamp_value 0
set_isolation ISO -domain PD -update -clamp_value 1
"#;
        let glue = glue_for(DESIGN, "top", update, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("-update names an isolation strategy"),
            "updating an existing strategy must succeed:\n{report}"
        );
        assert!(
            report.contains("isolation ISO on PD: clamp 1 control clk sense high"),
            "clamp-only update must change the existing tuple in place:\n{report}"
        );
    }

    /// IEEE 1801 §6.49: `-update` modifies an existing retention strategy and
    /// must not create one implicitly.
    #[test]
    fn retention_update_requires_existing_strategy() {
        let upf = r#"
set_design_top top
upf_version 3.1
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention RET -domain PD -update -save_signal {clk posedge} -restore_signal {clk negedge}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("set_retention 'RET': -update names a retention strategy that was not previously created"),
            "updating an undefined retention must be reported:\n{report}"
        );
        assert!(
            !glue.items.contains("retention 'RET'"),
            "an undefined retention must not be created:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.20: a power domain name is defined once per scope; a
    /// second `create_power_domain` without `-update` is an error.
    #[test]
    fn duplicate_power_domain_is_reported() {
        let upf = r#"
set_design_top top
create_power_domain PD -elements {.}
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("create_power_domain 'PD': already created; -update is required to modify it"),
            "duplicate domain declaration must be reported:\n{report}"
        );
        assert_eq!(
            glue.report
                .iter()
                .filter(|line| line.starts_with("power domain PD:"))
                .count(),
            1,
            "the duplicate must not add a second domain:\n{report}"
        );
    }

    /// IEEE 1801 §6.10: a supply-set handle such as `PD.primary` is a valid
    /// supply-set reference during validation, not an undeclared set.
    #[test]
    fn supply_set_handles_are_known_to_validation() {
        let upf = r#"
set_design_top top
upf_version 3.1
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO -domain PD -isolation_signal clk -isolation_sense high -clamp_value 0 -isolation_supply PD.primary
set_retention RET -domain PD -retention_supply PD.primary -save_signal {clk posedge} -restore_signal {clk negedge}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("is not created"),
            "a domain handle must resolve during validation:\n{report}"
        );
        assert!(
            !report.contains("always @(1'b0)"),
            "the resolved rails must produce a real retention supply check:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.5.1: options written inside an `add_power_state -state`
    /// block are state options, not command options.
    #[test]
    fn nested_state_options_are_not_command_options() {
        let upf = r#"
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
add_power_state SS -state {
  ON
  -supply_expr {power == `{FULL_ON, 1.0}}
  -simstate NORMAL
}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("is not an option"),
            "nested -state options must be checked as state options:\n{report}"
        );
        assert!(
            report.contains("ON <- power == `{FULL_ON, 1.0} (simstate NORMAL)"),
            "the multi-line state declaration must be parsed:\n{report}"
        );
    }

    /// IEEE 1801 §5.4: `~` is accepted as the negation operator in power-state
    /// expressions, like `!`.
    #[test]
    fn tilde_negation_in_power_state_expression() {
        let upf = r#"
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
add_power_state SS -state {ON -logic_expr {~clk}}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("unsupported operator") && !report.contains("unresolved"),
            "`~` must tokenize as negation:\n{report}"
        );
        assert!(
            glue.items.contains("(!((clk == 1'b1)))"),
            "`~clk` must negate the control signal:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §5.4: a simple expression names a logic net directly
    /// (`-logic_expr {clk}` or `{!clk}`) without a `==` comparison, and the
    /// signal must join the power-state sensitivity list.
    #[test]
    fn simple_logic_expression_uses_control_signal() {
        let upf = r#"
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
add_power_state SS -state {ON -logic_expr {clk}}
add_power_state SS -state {ALT -logic_expr {!clk}}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("missing operator") && !report.contains("unresolved"),
            "a bare signal is a valid simple expression:\n{report}"
        );
        assert!(
            glue.items.contains("((clk == 1'b1))")
                && glue.items.contains("(!((clk == 1'b1)))"),
            "the simple expressions must test the control signal:\n{}",
            glue.items
        );
        assert!(
            glue.items
                .lines()
                .any(|line| line.contains("always @(") && line.contains("or clk)")),
            "the control signal must be on the sensitivity list:\n{}",
            glue.items
        );
    }

    /// IEEE 1801-2024 §6.48/§6.53: only listed options may refine an existing
    /// strategy with `-update`; other options such as -clamp_value or
    /// -save_signal are rejected for UPF 4.0.
    #[test]
    fn upf_4_0_restricts_options_combined_with_update() {
        let upf = r#"
set_design_top top
upf_version 4.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO -domain PD -isolation_signal clk -isolation_sense high -clamp_value 0
set_isolation ISO -domain PD -update -elements {.} -isolation_supply PD.primary -clamp_value 1
set_retention RET -domain PD -retention_supply PD.primary -save_signal {clk posedge} -restore_signal {clk negedge}
set_retention RET -domain PD -update -save_signal {clk posedge}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("'set_isolation' ISO: option -clamp_value cannot be combined with -update in IEEE 1801-2024 (UPF 4.0)"),
            "4.0 must reject -clamp_value with set_isolation -update:\n{report}"
        );
        assert!(
            report.contains("'set_retention' RET: option -save_signal cannot be combined with -update in IEEE 1801-2024 (UPF 4.0)"),
            "4.0 must reject -save_signal with set_retention -update:\n{report}"
        );
        assert!(
            !report.contains("-domain cannot be combined")
                && !report.contains("-elements cannot be combined")
                && !report.contains("-isolation_supply cannot be combined"),
            "required and allowed -update options must not be rejected:\n{report}"
        );
    }

    /// IEEE 1801-2013 §6.44: positional-list diagnostics use the UPF 2.1
    /// spelling `-isolation_supply_set`, not the UPF 3.0 `-isolation_supply`.
    #[test]
    fn isolation_list_diagnostic_uses_revision_spelling() {
        let upf = r#"
set_design_top top
upf_version 2.1
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO -domain PD -isolation_signal {clk clk clk} -isolation_supply_set {PD.primary PD.primary} -clamp_value 0
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("-isolation_supply_set has 2 entries but the positional lists have 3"),
            "2.1 diagnostics must use -isolation_supply_set:\n{report}"
        );
        assert!(
            !report.contains("-isolation_supply has 2 entries"),
            "2.1 must not name the 3.0 spelling:\n{report}"
        );
    }


    /// IEEE 1801-2009 §6.8 writes `-state state_name {...}`; the state name is
    /// outside the braces, unlike IEEE 1801-2013 §6.4 `-state {state_name ...}`.
    /// Both forms must yield the same declared states and no bogus option
    /// diagnostic for the option block.
    #[test]
    fn upf_2_0_state_options_follow_state_name() {
        let upf = r#"
set_design_top top
upf_version 2.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
add_power_state SS -state ON {-logic_expr {clk == 1'b1} -simstate NORMAL}
add_power_state SS -state OFF {-logic_expr {clk == 1'b0} -simstate CORRUPT}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("ON <- -logic_expr clk == 1'b1 (simstate NORMAL)"),
            "the 2.0 state block must be parsed:\n{report}"
        );
        assert!(
            report.contains("OFF <- -logic_expr clk == 1'b0 (simstate CORRUPT)"),
            "every 2.0 state block must be parsed:\n{report}"
        );
        assert!(
            !report.contains("is not an option")
                && !report.contains("has neither -supply_expr nor -logic_expr"),
            "the state option block must not be mistaken for a command option:\n{report}"
        );
    }

    /// IEEE 1801-2009 §6.8 has no `-supply`/`-domain` selectors and no
    /// `-complete`: they arrived with IEEE 1801-2013 (UPF 2.1). Under a declared
    /// 2.0 revision they are reported and not applied, while `-update` is part
    /// of the 2009 syntax and stays accepted.
    #[test]
    fn upf_2_0_rejects_later_add_power_state_options() {
        let upf = r#"
set_design_top top
upf_version 2.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_set SS -function {power VDD}
add_power_state SS -supply -state ON {-logic_expr {clk == 1'b1}} -complete
add_power_state SS -state OTHER {-logic_expr {!clk}}
add_power_state PD -supply -state ACTIVE {-logic_expr {clk == 1'b1}}
add_power_state SS -update -state ON {-logic_expr {clk == 1'b0}}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains(
                "'add_power_state' SS: option -complete is not part of IEEE 1801-2009 (UPF 2.0); it is added in IEEE 1801-2013 (UPF 2.1)"
            ),
            "2.0 must report -complete:\n{report}"
        );
        assert!(
            report.contains(
                "'add_power_state' SS: option -supply is not part of IEEE 1801-2009 (UPF 2.0); it is added in IEEE 1801-2013 (UPF 2.1)"
            ) && report.contains(
                "'add_power_state' PD: option -supply is not part of IEEE 1801-2009 (UPF 2.0); it is added in IEEE 1801-2013 (UPF 2.1)"
            ),
            "2.0 must report both -supply selectors:\n{report}"
        );
        assert!(
            report.contains("OTHER <- -logic_expr !clk"),
            "a rejected -complete must not close the state list:\n{report}"
        );
        assert!(
            !report.contains("after -complete"),
            "-complete is not part of 2.0 and must not be applied:\n{report}"
        );
        assert!(
            !report.contains("the object is a power domain, not a supply set"),
            "a rejected -supply selector must not be applied:\n{report}"
        );
        assert!(
            report.contains("ACTIVE <- -logic_expr clk == 1'b1"),
            "the 2.0 state must still be installed on the named object:\n{report}"
        );
        assert!(
            !report.contains("option -update is not part of")
                && !report.contains("option -update is legacy"),
            "-update is in the 2009 syntax:\n{report}"
        );
    }

    /// IEEE 1801-2009 §6.40: a single-element isolation supply, sense or clamp
    /// list applies to every tuple, but the isolation signal list must match
    /// every multi-value list. IEEE 1801-2013 §6.44 relaxed this to any list.
    #[test]
    fn isolation_signal_list_must_match_in_upf_2_0() {
        let upf = r#"
set_design_top top
upf_version 2.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO -domain PD -isolation_signal clk -clamp_value {0 1}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains(
                "set_isolation 'ISO': -isolation_signal has 1 entry but the other positional lists have 2; IEEE 1801-2009 (UPF 2.0) requires the isolation signal list to match every multi-value list"
            ),
            "2.0 must reject a single signal against two clamp values:\n{report}"
        );
        assert!(
            !report.contains("has no -isolation_signal"),
            "the strategy still has a signal to simulate:\n{report}"
        );

        let modern = upf.replace("upf_version 2.0", "upf_version 2.1");
        let modern = glue_for(DESIGN, "top", &modern, None);
        let modern_report = modern.report.join("\n");
        assert!(
            !modern_report.contains("-isolation_signal has 1 entry"),
            "2.1 broadcasts a single signal across tuples:\n{modern_report}"
        );

        let allowed = r#"
set_design_top top
upf_version 2.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO -domain PD -isolation_signal {clk clk} -clamp_value 0
"#;
        let allowed = glue_for(DESIGN, "top", allowed, None);
        let allowed_report = allowed.report.join("\n");
        assert!(
            !allowed_report.contains("-isolation_signal has")
                && !allowed_report.contains("positional lists"),
            "2.0 still broadcasts a single clamp across several signals:\n{allowed_report}"
        );
    }

    /// `-update` is applied by `set_isolation` and `set_retention`; it must not
    /// be listed as an unmodelled option (a stale UNMODELLED_OPTIONS entry
    /// reported "parsed but has no effect" right after applying the refinement).
    #[test]
    fn isolation_and_retention_update_are_not_reported_unmodelled() {
        let upf = r#"
set_design_top top
upf_version 3.1
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO -domain PD -isolation_signal clk -clamp_value 0
set_isolation ISO -domain PD -update -clamp_value 1
set_retention RET -domain PD -save_signal {clk posedge} -restore_signal {clk negedge}
set_retention RET -domain PD -update -restore_signal {clk posedge}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("'set_isolation' ISO: -update is parsed but has no effect")
                && !report.contains("'set_retention' RET: -update is parsed but has no effect"),
            "an applied -update must not be reported as having no effect:\n{report}"
        );
        assert!(
            report.contains("isolation ISO on PD: clamp 1 control clk sense high"),
            "the isolation -update must still be applied:\n{report}"
        );
        assert!(
            glue.items.contains("upf_ret__"),
            "the retention strategy must still be generated:\n{}",
            glue.items
        );
    }

    /// IEEE 1801-2015 §6.8: supply states may be declared on a supply-set
    /// function and PARTIAL_ON carries both a net state and a nominal voltage.
    #[test]
    fn supply_states_drive_pst_and_power_state_predicates() {
        let upf = r#"
set_design_top top
upf_version 3.1
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
add_supply_state PD.primary.power -state {RUN 1.0} -state {BROWN {PARTIAL_ON 0.8}} -state {DOWN off}
add_supply_state VSS -state {ZERO 0.0}
create_pst PST -supplies {VDD VSS}
add_pst_state ACTIVE -pst PST -state {RUN ZERO}
add_pst_state BROWNOUT -pst PST -state {BROWN ZERO}
add_pst_state OFFLINE -pst PST -state {DOWN ZERO}
add_power_state PD.primary -supply -state {FULL -supply_expr {power == RUN && ground == ZERO}}
add_power_state PD.primary -supply -update -state {PARTIAL -supply_expr {power == BROWN && ground == ZERO}}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("has invalid net state")
                && !report.contains("object is not an existing supply port"),
            "valid supply states must not be rejected:\n{report}"
        );
        assert!(
            glue.items
                .contains("upf__VDD === 1'b1 && upf__VDD_partial && upf__VDD_v == 0.8"),
            "PARTIAL_ON must match both the partial flag and voltage:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("upf__VDD === 1'b0"),
            "OFF must remain distinct from FULL_ON at 0 V:\n{}",
            glue.items
        );
        assert!(
            report.contains("PST PST: states advance with the supply nets")
                && report.contains("power state PD.primary (supply set): 2 state(s) evaluated"),
            "both consumers must use the same supply-state declarations:\n{report}"
        );
    }

    /// IEEE 1801-2015 §6.22: a group is a real power-state object whose legal
    /// combinations are evaluated from other objects' current states.
    #[test]
    fn power_state_groups_evaluate_and_are_queryable() {
        let upf = r#"
set_design_top top
upf_version 3.1
create_supply_net VDD
create_supply_net VSS
create_supply_set SS1 -function {power VDD} -function {ground VSS}
create_supply_set SS2 -function {power VDD} -function {ground VSS}
add_power_state SS1 -supply -state {ON -logic_expr {clk == 1'b1}} -state {OFF -logic_expr {!clk}}
add_power_state SS2 -supply -state {ON -logic_expr {clk == 1'b1}} -state {OFF -logic_expr {!clk}}
create_power_state_group CLUSTER
add_power_state CLUSTER -group -state {BOTH_ON -logic_expr {SS1 == ON && SS2 == ON}} -state {BOTH_OFF -logic_expr {SS1 == OFF && SS2 == OFF}} -complete
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("power state CLUSTER (power state group): 2 state(s) evaluated"),
            "the group must have a generated runtime state:\n{report}"
        );
        assert!(
            !report.contains("-group/-model/-instance targets are not modelled"),
            "groups are no longer report-only:\n{report}"
        );
        assert!(
            glue.package.contains("\"CLUSTER\": return top.upf_ps__"),
            "UPF::get_power_state must expose groups:\n{}",
            glue.package
        );
        assert!(
            glue.items.contains("Power state 'CLUSTER'"),
            "group changes must be visible at runtime:\n{}",
            glue.items
        );
    }

    /// IEEE 1801-2015 §6.7: explicit illegal pairs and transitions omitted
    /// from a -complete legal set are checked when the current state changes.
    #[test]
    fn modern_state_transitions_emit_runtime_legality_checks() {
        let upf = r#"
set_design_top top
upf_version 3.1
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
add_power_state SS -supply -state {ON -logic_expr {clk == 1'b1}} -state {OFF -logic_expr {!clk}}
add_state_transition SS -supply -transition {shutdown -from {ON} -to {OFF}} -transition {bad_boot -from {OFF} -to {ON} -illegal} -complete
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.items
                .contains("illegal power state transition 'bad_boot' on 'SS'"),
            "the named illegal transition must be checked:\n{}",
            glue.items
        );
        assert!(
            glue.items
                .contains("has no declared legal transition and the command is -complete"),
            "-complete must reject every undeclared transition:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("string upf_ps_prev__0 = \"\";")
                && glue.items.contains("upf_ps_prev__0 != \"\""),
            "initialization must not be treated as a transition:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("upf_ps__0 != \"UNDEFINED\""),
            "an UNDEFINED refinement step must not erase the previous state:\n{}",
            glue.items
        );
    }

    /// IEEE 1801-2009/2013 §6.24 remains the spelling for old files. Empty
    /// modern from/to lists expand to legal named states; self-transitions and
    /// unknown state names are diagnosed instead of generating dead rules.
    #[test]
    fn legacy_transitions_and_wildcard_validation_are_modelled() {
        let legacy = r#"
set_design_top top
upf_version 2.1
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
add_power_state SS -supply -state {ON -logic_expr {clk == 1'b1}} -state {OFF -logic_expr {!clk}}
describe_state_transition boot -object SS -from {OFF} -to {ON} -legal
describe_state_transition bad_shutdown -object SS -paired {{ON OFF}} -illegal
"#;
        let glue = glue_for(DESIGN, "top", legacy, None);
        let report = glue.report.join("\n");
        assert!(
            glue.items
                .contains("illegal power state transition 'bad_shutdown' on 'SS'"),
            "legacy -paired must reach the runtime checker:\n{}",
            glue.items
        );
        assert!(
            !report.contains("unsupported UPF command 'describe_state_transition'"),
            "the legacy command must not be dropped:\n{report}"
        );

        let modern = legacy.replace("upf_version 2.1", "upf_version 3.1");
        let modern = modern.replace(
            "describe_state_transition boot -object SS -from {OFF} -to {ON} -legal\ndescribe_state_transition bad_shutdown -object SS -paired {{ON OFF}} -illegal",
            "add_state_transition SS -supply -transition {any_off -from {} -to {OFF}} -transition {bad -paired {{ON ON} {ON MISSING}}}",
        );
        let glue = glue_for(DESIGN, "top", &modern, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("self-transition '{ON ON}' cannot be detected")
                && report.contains("unknown state in pair {ON MISSING}"),
            "invalid pairs must be diagnosed:\n{report}"
        );
        assert!(
            glue.items
                .contains("upf_ps_prev__0 == \"ON\" && upf_ps__0 == \"OFF\""),
            "the empty from-list must expand to the legal ON state:\n{}",
            glue.items
        );
    }

    /// The 2015 commands are not retroactively applied to 2009/2013 files;
    /// the legacy transition command remains accepted with revision notices.
    #[test]
    fn power_state_commands_follow_the_declared_revision() {
        let old = r#"
set_design_top top
upf_version 2.1
create_supply_net VDD
add_supply_state VDD -state {ON 1.0}
create_power_state_group G
add_state_transition VDD -supply -transition {x -from {A} -to {B}}
"#;
        let glue = glue_for(DESIGN, "top", old, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("add_supply_state 'VDD': requires IEEE 1801-2015")
                && report.contains("create_power_state_group 'G': requires IEEE 1801-2015")
                && report.contains("add_state_transition 'VDD': requires IEEE 1801-2015"),
            "2015-only commands must be diagnosed for UPF 2.1:\n{report}"
        );

        let current = r#"
set_design_top top
upf_version 4.0
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
add_power_state SS -supply -state {ON -logic_expr {clk == 1'b1}} -state {OFF -logic_expr {!clk}}
describe_state_transition legacy -object SS -from {OFF} -to {ON}
create_power_state_group G
describe_state_transition wrong_group -object G -from {A} -to {B}
create_power_domain DUAL -elements {.}
create_supply_set DUAL -function {power VDD} -function {ground VSS}
create_power_state_group DUAL
add_state_transition DUAL -transition {ambiguous -from {A} -to {B}}
"#;
        let glue = glue_for(DESIGN, "top", current, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("removed from IEEE 1801-2024") && glue.items.contains("upf_ps_prev__0"),
            "the old file must remain loadable while telling the user to migrate:\n{report}"
        );
        assert!(
            report.contains("describe_state_transition 'wrong_group': unknown or ambiguous power-state object 'G'"),
            "the legacy command accepts only a domain or supply set, not a group:\n{report}"
        );
        assert!(
            report.contains("add_state_transition 'DUAL': unknown or ambiguous power-state object 'DUAL'"),
            "an omitted selector must not choose arbitrarily between same-named objects:\n{report}"
        );
    }

    /// IEEE 1801 §5.9/§6.5: supply-set simstates drive immediate, change,
    /// activity and state-only corruption instead of remaining metadata.
    #[test]
    fn supply_set_simstates_emit_all_runtime_modes() {
        let upf = r#"
set_design_top top
upf_version 4.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
add_supply_state VDD -state {OFF off} -state {FULL 1.0} -state {LOW {FULL_ON 0.8}}
add_power_state PD.primary -supply -state {RUN -supply_expr {power == `{FULL_ON, 1.0}} -simstate NORMAL} -state {LOW -supply_expr {power == `{FULL_ON, 0.8}} -simstate CORRUPT_STATE_ON_CHANGE} -state {ACTIVE -supply_expr {power == `{PARTIAL_ON, 0.6}} -simstate CORRUPT_STATE_ON_ACTIVITY} -state {OFF -supply_expr {power == OFF} -simstate CORRUPT}
set_simstate_behavior ENABLE -models {top}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        for mode in [
            "CORRUPT",
            "CORRUPT_ON_CHANGE",
            "CORRUPT_ON_ACTIVITY",
            "CORRUPT_STATE_ON_CHANGE",
            "CORRUPT_STATE_ON_ACTIVITY",
            "NORMAL",
        ] {
            assert!(glue.items.contains(mode), "missing {mode}:\n{}", glue.items);
        }
        assert!(glue.items.contains("string upf_simstate__0"));
        assert!(glue.items.contains("release "));
        let report = glue.report.join("\n");
        assert!(report.contains("simstate PD.primary on PD: NORMAL/CORRUPT"));
        assert!(!report.contains("metadata (no runtime effect)"));
    }

    /// IEEE 1801 §4.8/§5.7.8/§9.5.8 NOTE 2: when multiple power states match
    /// the same supply nets, the most corrupting simstate wins regardless of
    /// declaration order.
    #[test]
    fn most_corrupting_simstate_wins_when_states_overlap() {
        let upf = r#"
set_design_top top
upf_version 4.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
add_power_state PD.primary -supply \
  -state {A -supply_expr {power == FULL_ON} -simstate CORRUPT_STATE_ON_CHANGE} \
  -state {B -supply_expr {power == FULL_ON} -simstate CORRUPT_STATE_ON_ACTIVITY}
set_simstate_behavior ENABLE -models {top}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let items = &glue.items;
        let act = items
            .find("if (upf_ps_act__0_1) upf_simstate__0 = \"CORRUPT_STATE_ON_ACTIVITY\";")
            .expect("the more corrupting simstate must be checked");
        let change = items
            .find("else if (upf_ps_act__0_0) upf_simstate__0 = \"CORRUPT_STATE_ON_CHANGE\";")
            .expect("the less corrupting simstate must follow");
        assert!(
            act < change,
            "the most corrupting applicable simstate must take precedence:\n{items}"
        );
    }

    /// §6.56 DISABLE selects HDL models, not power domains. A disabled model
    /// contributes no internal corruption targets; the old domain spelling is
    /// still diagnosed as a non-standard extension by revision checking.
    #[test]
    fn simstate_behavior_disable_selects_hdl_models() {
        let upf = r#"
set_design_top top
upf_version 3.1
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_simstate_behavior DISABLE -models {top}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(report.contains("power domain PD:") && report.contains("1 corruptible signals"), "{report}");
        assert!(report.contains("simstate behavior DISABLE on models [top]: disables simstate and internal corruption"));
        assert!(!glue.items.contains("force q") && !glue.items.contains("force clk"));
        assert!(glue.items.contains("force u_b.q"), "a child model needs its own DISABLE rule:\n{}", glue.items);
    }

    /// §6.54 named lists feed hierarchical retention selection. Only state
    /// storage is retained; 2024 power-down and restore-period conditions are
    /// separate gates rather than aliases for the legacy event condition.
    #[test]
    fn retention_named_lists_state_storage_and_period_conditions() {
        let upf = r#"
set_design_top top
upf_version 4.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
create_supply_set RET_SS -function {power VDD} -function {ground VSS}
set_retention_elements REG_LIST -elements {q out}
set_retention RET -domain PD -elements {REG_LIST} -retention_supply RET_SS -save_signal {save high} -restore_signal {restore low} -powerdown_period_condition {allow_ret} -restore_period_condition {allow_restore}
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(glue.items.contains("= q;"), "q must be snapshotted:\n{}", glue.items);
        assert!(!glue.items.contains("= out;"), "a net is not a retention element:\n{}", glue.items);
        assert!(glue.items.contains("allow_ret"), "power-down period gate missing:\n{}", glue.items);
        assert!(glue.items.contains("allow_restore"), "restore period gate missing:\n{}", glue.items);
        let report = glue.report.join("\n");
        assert!(!report.contains("restore_period_condition' is parsed but has no effect"));
        assert!(!report.contains("exclude_elements' is parsed but has no effect"));
    }

    /// Annex A.12/A.12.1 and the Tcl query interface expose the same object
    /// names, types and power-state lists as the native HDL information model.
    #[test]
    fn information_model_handles_properties_iterators_and_tcl_queries() {
        let upf = r#"
set_design_top top
upf_version 4.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
add_power_state PD -domain -state {ON -logic_expr {clk}} -state {OFF -logic_expr {!clk}}
query_upf PD -object_type upfPowerDomain
upf_query_object_type PD
upf_query_object_pathname PD
upf_query_object_properties PD UPF_POWER_STATES
"#;
        let glue = glue_for(DESIGN, "top", upf, None);
        for text in [
            "typedef longint upfHandleT",
            "function automatic upfClassIdE upf_query_object_type",
            "function automatic string upf_get_value_str",
            "function automatic upfHandleT upf_iter_get_next",
            "UPF_POWER_STATES",
            "upf_iter_cursor",
        ] {
            assert!(glue.package.contains(text), "missing {text}:\n{}", glue.package);
        }
        // Information-model functions must bind to the actual design root.
        let renamed = glue_for(
            &DESIGN.replace("module top;", "module bench;"),
            "bench",
            &upf.replace("set_design_top top", "set_design_top bench"),
            None,
        );
        assert!(renamed.package.contains("bench.upf__VDD_v"));
        assert!(renamed.package.contains("bench.upf_ps__0"));
        assert!(!renamed.package.contains("top.upf"));
        let report = glue.report.join("\n");
        assert!(report.contains("query_upf 'PD': result {PD}"));
        assert!(report.contains("upf_query_object_type 'PD': result upfPowerDomain"));
        assert!(report.contains("upf_query_object_pathname 'PD': result /top/PD"));
        assert!(report.contains("property is available through the HDL information model"));
    }

    const TWO_SETS: &str = "set_design_top top
create_supply_net VDD1
create_supply_net VDD2
create_supply_net VSS
create_supply_set A -function {power VDD1} -function {ground VSS}
create_supply_set B -function {power VDD2} -function {ground VSS}
create_supply_set C -function {ground VSS}
";

    /// IEEE 1801 §6.10: associated sets share a function that one of
    /// them lacks, whatever their order; sets on two nets keep them.
    #[test]
    fn associated_supply_sets_keep_their_own_nets() {
        for (group, c, clashes) in [("A C", "VDD1", 0), ("C B", "VDD2", 0), ("A B C", "VDD1", 1)] {
            let upf = format!(
                "{TWO_SETS}associate_supply_set {{{group}}}\n\
                 create_power_domain PB -elements {{.}} -exclude_elements {{u_b}} -supply {{primary B}}\n\
                 create_power_domain PC -elements {{u_b}} -supply {{primary C}}\n"
            );
            let report = glue_for(DESIGN, "top", &upf, None).report;
            let domain = |name: &str| report.iter().find(|r| r.starts_with(&format!("power domain {name}:"))).unwrap();
            assert!(domain("PB").contains("VDD2"), "{group}: {report:#?}");
            assert!(domain("PC").contains(c), "{group}: {report:#?}");
            assert_eq!(report.iter().filter(|r| r.contains("not joined")).count(), clashes, "{report:#?}");
        }
    }

    /// IEEE 1801 §6.10, §6.51: a `-handle` in a scope names a domain
    /// of that scope.
    #[test]
    fn a_scoped_supply_handle_names_the_domain_of_its_scope() {
        let upf = format!(
            "{TWO_SETS}set_scope u_b\ncreate_power_domain PD -elements {{.}}\n\
             associate_supply_set /A -handle PD.primary\n"
        );
        let report = glue_for(DESIGN, "top", &upf, None).report;
        assert!(report.iter().any(|r| r.starts_with("power domain u_b/PD:") && r.contains("VDD1")), "{report:#?}");
    }

    /// The messages about supply nets come in the order of the names in every
    /// run (IEEE 1801 §6.14, §9.1 b)).
    #[test]
    fn supply_net_messages_keep_their_order() {
        let mut upf = "set_design_top top\n".to_string();
        for i in [3, 1, 5, 2, 4] {
            upf += &format!(
                "create_supply_net N{i}\ncreate_supply_port A{i}\ncreate_supply_port B{i}\n\
                 connect_supply_net N{i} -ports {{A{i}}}\nconnect_supply_net N{i} -ports {{B{i}}}\n\
                 create_supply_port P{i}\nconnect_supply_net NONE{i} -ports {{P{i}}}\n"
            );
        }
        // Each `HashMap` hashes the names with new keys.
        for _ in 0..8 {
            let report = glue_for("module top; endmodule", "top", &upf, None).report;
            for message in ["has multiple sources", "has not been created"] {
                let found: Vec<_> = report.iter().filter(|r| r.contains(message)).collect();
                assert_eq!(found.len(), 5, "{report:#?}");
                assert!(found.is_sorted(), "{found:#?}");
            }
        }
    }

    /// IEEE 1801 §9.1 b): an unresolved supply subnet shall have exactly one
    /// source; previously the last `connect_supply_net` silently overwrote it.
    #[test]
    fn unresolved_supply_subnet_rejects_multiple_sources() {
        let design = "
module top;
  import UPF::*;
  initial begin
    supply_on(\"/top/A\", 1.0);
    supply_on(\"/top/B\", 1.8);
    #2 $finish;
  end
endmodule
";
        let upf = "
set_design_top top
create_supply_net N
create_supply_port A
create_supply_port B
connect_supply_net N -ports {A}
connect_supply_net N -ports {B}
";
        let glue = glue_for(design, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("multiple sources") && report.contains("9.1 b)"),
            "multiple sources on an unresolved subnet must be reported as an error:\n{report}"
        );
        let clean = glue_for(
            design,
            "top",
            &upf.replace("connect_supply_net N -ports {B}", "connect_supply_net N -ports {A}"),
            None,
        );
        assert!(
            !clean.report.iter().any(|r| r.contains("multiple sources")),
            "a single source is legal:\n{}",
            clean.report.join("\n")
        );
    }

    /// IEEE 1801-2024 §6.25/§6.26/§6.27/§6.48/§6.54/§6.62: options published
    /// by the 2024 standard must be recognized for UPF 4.0, reported as
    /// unmodelled rather than "not an option", and get a version diagnostic
    /// when used in an earlier revision.
    #[test]
    fn upf_4_0_published_options_are_recognized() {
        let upf = "set_design_top top
upf_version 4.0
create_power_domain PD -elements {.}
create_supply_net VDD -virtual -tunneling FORCE
create_supply_port VDD_PORT -virtual
create_supply_set SS -function {power VDD} -virtual
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation iso -domain PD -isolation_signal {en} -async_set_reset {rst high} -async_clamp_value 0
set_retention_elements RET_LIST -elements {q} -retention_purpose required
";
        let glue4 = glue_for(DESIGN, "top", upf, None);
        let report4 = glue4.report.join("\n");
        assert!(
            !report4.contains("is not an option"),
            "UPF 4.0 options must not be reported as unknown:\n{report4}"
        );
        assert!(
            !report4.contains("option -virtual is not part of"),
            "UPF 4.0 options must not be reported as out of range:\n{report4}"
        );
        assert!(
            report4.contains("-async_set_reset requires -clamp_value latch"),
            "IEEE 1801 §6.48: -async_set_reset without latch must be an error:\n{report4}"
        );
        let glue3 = glue_for(DESIGN, "top", &upf.replace("upf_version 4.0", "upf_version 3.0"), None);
        let report3 = glue3.report.join("\n");
        assert!(
            report3.contains("option -virtual is not part of IEEE 1801-2015 (UPF 3.0)") &&
                report3.contains("option -async_set_reset is not part of IEEE 1801-2015 (UPF 3.0)"),
            "earlier revisions must get a version diagnostic:\n{report3}"
        );
    }

    // ---- Regression tests for the isolation-precedence / simulation-API batch ----

    /// IEEE 1801 §5.7.4.2: granularity-based precedence resolves before
    /// option-based precedence. A `-no_isolation` veto on the instance `u`
    /// (level c) must not suppress a whole-port strategy on `u/y` (level b).
    #[test]
    fn port_level_isolation_beats_instance_level_no_isolation() {
        let design = "
module dut(input logic en, output logic y);
  assign y = en;
endmodule
module tb;
  logic en = 0, iso = 0, y;
  dut u(.en(en), .y(y));
endmodule
";
        let upf = "
set_design_top tb
upf_version 3.0
create_power_domain PD -elements {u}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO_VETO -domain PD -elements {u} -no_isolation
set_isolation ISO_PORT -domain PD -elements {u/y} -applies_to outputs -isolation_signal iso -clamp_value 1
";
        let glue = glue_for(design, "tb", upf, None);
        assert!(
            glue.items.contains("force y = '1;"),
            "port-level clamp must win over a coarser -no_isolation (IEEE 1801 §5.7.4.2):\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §5.7.4.3 / §6.48: at equal granularity, `-no_isolation`
    /// (option rank a) wins over a strategy with no -source/-sink (rank d).
    #[test]
    fn equal_granularity_no_isolation_vetoes_positive_strategy() {
        let design = "
module dut(input logic en, output logic y);
  assign y = en;
endmodule
module tb;
  logic en = 0, iso = 0, y;
  dut u(.en(en), .y(y));
endmodule
";
        let upf = "
set_design_top tb
upf_version 3.0
create_power_domain PD -elements {u}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO_POS -domain PD -elements {u} -applies_to outputs -isolation_signal iso -clamp_value 0
set_isolation ISO_VETO -domain PD -elements {u} -no_isolation
";
        let glue = glue_for(design, "tb", upf, None);
        assert!(
            !glue.items.contains("force y = '0;"),
            "equal-granularity -no_isolation must veto the clamp (IEEE 1801 §5.7.4.3):\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §9.3.1 / §11.2.3.3.7 / §11.2.3.3.9: package UPF must
    /// declare `set_supply_state()` and `set_power_state()`.
    #[test]
    fn package_upf_declares_simulation_state_setters() {
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
add_power_state PD -state {ON -logic_expr {VDD == 1'b1} -simstate NORMAL}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.package.contains("function automatic int set_supply_state("),
            "set_supply_state() must be declared in package UPF:\n{}",
            glue.package
        );
        assert!(
            glue.package.contains("function automatic int set_power_state(")
                && glue.package.contains("\"PD\":")
                && glue.package.contains("top.upf_ps__"),
            "set_power_state() must be declared and map declared state objects:\n{}",
            glue.package
        );
    }

    /// IEEE 1801 §6.46 (2024) / §6.39 (2018): the primary power/ground
    /// association of a domain may only be set once; a second
    /// `set_domain_supply_net` is an error and must not overwrite the first.
    #[test]
    fn repeated_set_domain_supply_net_is_error_and_keeps_first_net() {
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VDD2
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_domain_supply_net PD -primary_power_net VDD2 -primary_ground_net VSS
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.report.iter().any(|r| r.contains("error:") && r.contains("already set")),
            "repeated set_domain_supply_net must be reported as an error:\n{:?}",
            glue.report
        );
        let domain_net = glue
            .items
            .lines()
            .find(|l| l.contains("wire upf_pd__PD ="))
            .unwrap_or_default();
        assert!(
            domain_net.contains("upf__VDD") && !domain_net.contains("upf__VDD2"),
            "the first primary power net must be kept:\n{domain_net}"
        );
    }

    /// IEEE 1801 §6.5.4 + §5.4: `-supply_expr` is a Boolean expression that
    /// supports `{STATE min max}` voltage ranges (IEEE 1801-2013 examples),
    /// `.state`/`.voltage` field access and relational operators.
    #[test]
    fn supply_expr_supports_voltage_ranges_and_relational_operators() {
        let base = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_port VDD
create_supply_port VSS
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
";
        let range = format!(
            "{base}\nadd_power_state SS -state {{LOW -supply_expr {{power == {{FULL_ON 0.8 1.0}}}} -simstate CORRUPT_STATE_ON_CHANGE}}\n"
        );
        let glue = glue_for(DESIGN, "top", &range, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("state 'LOW' (") && !report.contains("has neither -supply_expr"),
            "voltage-range supply_expr must resolve:\n{report}"
        );
        assert!(
            glue.items.contains("_v >= 0.8") && glue.items.contains("_v <= 1.0"),
            "voltage range must become a bounded voltage predicate:\n{}",
            glue.items
        );
        let relational = format!(
            "{base}\nadd_power_state SS -state {{LOW -supply_expr {{power.state == FULL_ON && power.voltage >= 0.8 && power.voltage <= 1.0}} -simstate CORRUPT_STATE_ON_CHANGE}}\n"
        );
        let glue_rel = glue_for(DESIGN, "top", &relational, None);
        let report_rel = glue_rel.report.join("\n");
        assert!(
            !report_rel.contains("state 'LOW' ("),
            "relational supply_expr must resolve:\n{report_rel}"
        );
    }

    /// IEEE 1801 §6.14 / §6.29: connecting two different supply nets to the
    /// same supply port is an error, not a silent last-wins overwrite.
    #[test]
    fn conflicting_connect_supply_net_reports_error_and_keeps_first() {
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VDD2
create_supply_net VSS
create_supply_port P
connect_supply_net VDD -ports {P}
connect_supply_net VDD2 -ports {P}
set_domain_supply_net PD -primary_power_net P -primary_ground_net VSS
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.report.iter().any(|r| r.contains("error:") && r.contains("VDD") && r.contains("VDD2")),
            "conflicting supply connections must be reported as an error:\n{:?}",
            glue.report
        );
        let domain_net = glue
            .items
            .lines()
            .find(|l| l.contains("wire upf_pd__PD ="))
            .unwrap_or_default();
        assert!(
            domain_net.contains("upf__VDD") && !domain_net.contains("upf__VDD2"),
            "the first supply connection must be kept:\n{domain_net}"
        );
    }

    /// IEEE 1801-2015 §9.3.1 / 2024 §11.2.3.3.5: `supply_off()` changes the
    /// supply state to OFF and leaves the voltage unchanged; IEEE 1801-2018
    /// §11.2.3.3.5 (UPF 3.1) specifies that the voltage is set to 0.
    #[test]
    fn supply_off_voltage_follows_revision() {
        let base = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_port VDD
connect_supply_net VDD -ports {VDD}
";
        let upf4 = format!("{base}\nupf_version 4.0\n");
        let glue4 = glue_for(DESIGN, "top", &upf4, None);
        assert!(
            glue4.package.contains("(fn_name == \"supply_off\") ? top.upf__VDD_v : (on ? v : 0.0);"),
            "UPF 4.0 supply_off must leave the voltage unchanged:\n{}",
            glue4.package
        );
        let upf31 = format!("{base}\nupf_version 3.1\n");
        let glue31 = glue_for(DESIGN, "top", &upf31, None);
        assert!(
            glue31.package.contains("top.upf__VDD_v = on ? v : 0.0;")
                && !glue31.package.contains("(fn_name == \"supply_off\") ? top.upf__VDD_v"),
            "UPF 3.1 supply_off sets voltage to 0 per §11.2.3.3.5:\n{}",
            glue31.package
        );
    }

    fn temp_upf(tag: &str, text: &str) -> std::path::PathBuf {
        static SEQ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "xezim_core_upf_obj_{}_{}_{}.upf",
            std::process::id(),
            tag,
            seq
        ));
        std::fs::write(&path, text).unwrap();
        path
    }

    const ISO_DESIGN: &str = "
module dut(input logic a, output logic y);
  assign y = a;
endmodule
module top;
  logic a = 1, y, en = 1;
  dut u(.a(a), .y(y));
endmodule
";

    /// IEEE 1801-2024 §6.25/§6.26/§6.19/§6.20: `create_supply_net`,
    /// `create_supply_port`, `create_logic_net` and `create_logic_port` take
    /// identifier lists and create one object per name; an empty list is an
    /// error.
    #[test]
    fn upf_4_name_lists_create_every_named_object() {
        let upf = "
set_design_top top
upf_version 4.0
create_power_domain PD -elements {.}
create_supply_net {VDD VSS}
create_supply_port {VDD VSS}
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
create_logic_port {LP1 LP2} -direction out
create_logic_net {LN1 LN2}
connect_logic_net LN1 -ports {LP1}
connect_logic_net LN2 -ports {LP2}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(!report.contains("has not been created"), "{report}");
        assert!(!report.contains("is not created"), "{report}");
        assert!(!report.contains("LP1 LP2") && !report.contains("LN1 LN2"), "{report}");
        assert!(
            glue.items.contains("upf__VDD") && glue.items.contains("upf__VSS"),
            "both listed supply nets must be created:\n{}",
            glue.items
        );
        let empty = "set_design_top top\nupf_version 4.0\ncreate_supply_net {}\n";
        let empty_glue = glue_for(DESIGN, "top", empty, None);
        assert!(
            empty_glue.report.iter().any(|r| r.contains("empty")),
            "an empty name list must be reported:\n{:?}",
            empty_glue.report
        );
    }

    /// IEEE 1801 §6.4: `add_port_state` accepts a nominal voltage, `min max`
    /// and `min nom max`; voltage values must be ordered and the port must
    /// exist. PST matching uses the declared min..max range.
    #[test]
    fn port_state_ranges_are_parsed_validated_and_matched() {
        let upf = "
set_design_top top
upf_version 3.0
create_supply_port VDD
create_supply_net VDD
connect_supply_net VDD -ports {VDD}
add_port_state VDD -state {active 0.88 0.90 0.92} -state {low 0.50 0.60} -state {off_state off}
create_pst P -supplies {VDD}
add_pst_state ON -pst P -state {active}
add_pst_state LOW -pst P -state {low}
add_pst_state OFF -pst P -state {off_state}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(!report.contains("non-numeric"), "{report}");
        assert!(
            glue.package.contains(">= 0.88") && glue.package.contains("<= 0.92"),
            "a triplet must match its min..max range:\n{}",
            glue.package
        );
        assert!(
            glue.package.contains(">= 0.5") && glue.package.contains("<= 0.6"),
            "a pair must match its min..max range:\n{}",
            glue.package
        );

        let nested = "
set_design_top top
upf_version 2.0
create_supply_port VDD
create_supply_net VDD
connect_supply_net VDD -ports {VDD}
add_port_state VDD -state {active {0.88 0.90 0.92}}
create_pst P -supplies {VDD}
add_pst_state ON -pst P -state {active}
";
        let nested_glue = glue_for(DESIGN, "top", nested, None);
        let nested_report = nested_glue.report.join("\n");
        assert!(!nested_report.contains("non-numeric"), "{nested_report}");
        assert!(
            nested_glue.package.contains(">= 0.88") && nested_glue.package.contains("<= 0.92"),
            "the 2009 nested spelling must keep its range:\n{}",
            nested_glue.package
        );

        let invalid = "
set_design_top top
upf_version 3.0
create_supply_port VDD
create_supply_net VDD
add_port_state VDD -state {pair 1.2 1.0} -state {triplet_low 0.5 1.2 1.0} -state {triplet_high 1.2 1.0 1.3}
add_port_state NOPE -state {ON 1.0}
";
        let bad = glue_for(DESIGN, "top", invalid, None);
        let bad_report = bad.report.join("\n");
        assert_eq!(
            bad_report.matches("voltage range").count(),
            3,
            "three unordered voltage ranges must be reported:\n{bad_report}"
        );
        assert!(
            bad_report.contains("NOPE") && bad_report.contains("not declared"),
            "add_port_state on an unknown port must be reported:\n{bad_report}"
        );
    }

    /// IEEE 1801-2015/2018/2024 §6.48: `-isolation_supply {}` is distinct
    /// from omitting the option: the clamp needs the location domain's
    /// primary rail for the clamp value to be FULL_ON, otherwise the output
    /// is corrupted.
    #[test]
    fn empty_isolation_supply_requires_the_domain_primary_rail() {
        let base = "
set_design_top top
upf_version 3.0
create_power_domain PD -elements {u}
create_supply_net VDD
create_supply_net VSS
create_supply_port VDD
create_supply_port VSS
connect_supply_net VDD -ports {VDD}
connect_supply_net VSS -ports {VSS}
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
";
        let none = format!(
            "{base}set_isolation iso -domain PD -elements {{u}} -applies_to outputs -isolation_signal {{en}} -clamp_value 1\n"
        );
        let empty = format!("{none}").replace("-clamp_value 1", "-clamp_value 1 -isolation_supply {}");

        let g_none = glue_for(ISO_DESIGN, "top", &none, None);
        assert!(
            g_none.items.contains("if ((1'b1) && (en === 1'b1))"),
            "omitting -isolation_supply needs no supply rail gate:\n{}",
            g_none.items
        );
        let g_empty = glue_for(ISO_DESIGN, "top", &empty, None);
        assert!(
            !g_empty.items.contains("if ((1'b1) && (en === 1'b1))"),
            "an empty -isolation_supply must gate the clamp with the primary rail:\n{}",
            g_empty.items
        );
        assert!(
            g_empty.items.contains("upf__VDD === 1'b1") && g_empty.items.contains("force y = '1;"),
            "clamp 1 needs the primary power rail FULL_ON:\n{}",
            g_empty.items
        );
    }

    /// IEEE 1801-2018 §11.2.3.2.9 / 2024 §11.2.3.2.9: `get_supply_state()`
    /// returns the upfSupplyStateE state of a supply net (UPF 3.1/4.0).
    #[test]
    fn package_upf_declares_get_supply_state() {
        let upf31 = "
set_design_top top
upf_version 3.1
create_supply_net VDD
create_supply_port VDD
connect_supply_net VDD -ports {VDD}
";
        let glue = glue_for(DESIGN, "top", upf31, None);
        assert!(
            glue.package.contains("function automatic upfSupplyStateE get_supply_state(string path)"),
            "get_supply_state() must be declared in package UPF:\n{}",
            glue.package
        );
        assert!(
            glue.package.contains("PARTIAL_ON : FULL_ON")
                && glue.package.contains("return OFF;")
                && glue.package.contains("return UNDETERMINED;"),
            "get_supply_state() must classify all supply states:\n{}",
            glue.package
        );
        let upf30 = upf31.replace("upf_version 3.1", "upf_version 3.0");
        let glue30 = glue_for(DESIGN, "top", &upf30, None);
        assert!(
            !glue30.package.contains("get_supply_state("),
            "get_supply_state() is not part of UPF 3.0:\n{}",
            glue30.package
        );
    }

    /// IEEE 1801-2015/2018/2024 §6.35: `load_upf -parameters` passes formal
    /// arguments into the loaded file, `-hide_globals` keeps changes to
    /// non-parameter globals local, and `-scope` names an existing instance.
    #[test]
    fn load_upf_parameters_hide_globals_and_scope_are_enforced() {
        let param_file = temp_upf("params", "create_supply_net $PN\n");
        let param_main = format!(
            "set_design_top top\nupf_version 3.1\nload_upf {} -parameters {{{{PN PARAMNET}}}}\n",
            param_file.display()
        );
        let param_glue = glue_for(DESIGN, "top", &param_main, None);
        let param_report = param_glue.report.join("\n");
        assert!(
            param_report.contains("PARAMNET") && !param_report.contains("$PN"),
            "-parameters values must substitute in the loaded file:\n{param_report}"
        );
        std::fs::remove_file(&param_file).ok();

        let leak_file = temp_upf("leak", "set LEAK LEAKNET\ncreate_supply_net VDD\n");
        let leak_main = |hide: bool| {
            format!(
                "set_design_top top\nupf_version 3.1\nload_upf {} -scope {{u_b}}{}\ncreate_supply_net $LEAK\n",
                leak_file.display(),
                if hide { " -hide_globals" } else { "" }
            )
        };
        let visible = glue_for(DESIGN, "top", &leak_main(false), None);
        assert!(
            visible.report.join("\n").contains("LEAKNET"),
            "without -hide_globals a variable set by the loaded file stays visible:\n{:?}",
            visible.report
        );
        let hidden = glue_for(DESIGN, "top", &leak_main(true), None);
        let hidden_report = hidden.report.join("\n");
        assert!(
            !hidden_report.contains("LEAKNET") && hidden_report.contains("$LEAK"),
            "-hide_globals must restore variables not passed as parameters:\n{hidden_report}"
        );
        std::fs::remove_file(&leak_file).ok();

        let scope_file = temp_upf("scope", "create_supply_net VDD_S\n");
        let bad_scope = format!(
            "set_design_top top\nupf_version 3.1\nload_upf {} -scope {{missing_inst}}\n",
            scope_file.display()
        );
        let bad_glue = glue_for(DESIGN, "top", &bad_scope, None);
        assert!(
            bad_glue
                .report
                .iter()
                .any(|r| r.contains("missing_inst") && r.contains("not found")),
            "load_upf -scope must report an unknown instance:\n{:?}",
            bad_glue.report
        );
        std::fs::remove_file(&scope_file).ok();
    }

    /// IEEE 1801 §6.27: `-function` roles include power, ground, nwell,
    /// pwell, deepnwell and deeppwell; a referenced net must already exist.
    #[test]
    fn create_supply_set_accepts_all_roles_and_requires_declared_nets() {
        let valid = "
set_design_top top
upf_version 3.0
create_supply_net VDD
create_supply_net VNW
create_supply_set SS -function {power VDD} -function {nwell VNW}
";
        let glue = glue_for(DESIGN, "top", valid, None);
        assert!(
            !glue.report.join("\n").contains("unknown -function role"),
            "legal supply-set roles must not be reported as unknown:\n{:?}",
            glue.report
        );
        let bogus = "
set_design_top top
upf_version 3.0
create_supply_net VDD
create_supply_set SS -function {bogus VDD}
";
        let bogus_glue = glue_for(DESIGN, "top", bogus, None);
        assert!(
            bogus_glue
                .report
                .join("\n")
                .contains("unknown -function role 'bogus'"),
            "an unknown role must still be reported:\n{:?}",
            bogus_glue.report
        );
        let missing = "
set_design_top top
upf_version 3.0
create_supply_set SS -function {power MISSING}
";
        let missing_glue = glue_for(DESIGN, "top", missing, None);
        let missing_report = missing_glue.report.join("\n");
        assert!(
            missing_report.contains("MISSING") && missing_report.contains("has not been created"),
            "a missing supply net must be reported, not created:\n{missing_report}"
        );
        assert!(
            !missing_glue.report[0].contains("MISSING"),
            "a missing net must not become a supply net:\n{:?}",
            missing_glue.report
        );
    }

    /// IEEE 1801 §6.23: supply net names given in switch port descriptions
    /// must already exist in the current scope.
    #[test]
    fn power_switch_port_nets_must_be_declared() {
        let upf = "
set_design_top top
upf_version 3.0
create_supply_net VDD
create_power_switch SW -output_supply_port {OUT VDD_OUT} -input_supply_port {IN IN_MISSING} -control_port {ctrl en} -on_state {ON IN {ctrl}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("VDD_OUT") && report.contains("has not been created"),
            "an undeclared output net must be reported:\n{report}"
        );
        assert!(
            report.contains("IN_MISSING") && report.contains("has not been created"),
            "an undeclared input net must be reported:\n{report}"
        );
    }

    /// IEEE 1801 §6.8: `add_supply_state` `{net_state nom_voltage}` accepts
    /// every supply state, including OFF and UNDETERMINED.
    #[test]
    fn supply_state_accepts_off_and_undetermined_net_states() {
        let upf = "
set_design_top top
upf_version 3.0
create_supply_net VDD
create_supply_set SS -function {power VDD}
add_supply_state VDD -state {live {FULL_ON 1.0}} -state {half {PARTIAL_ON 0.9}} -state {dead {UNDETERMINED 0.0}} -state {down {OFF 0.0}} -state {gone off}
add_power_state SS -state {DEAD -supply_expr {power == dead}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("invalid net state or voltage"),
            "OFF and UNDETERMINED net states are legal:\n{report}"
        );
        assert!(
            glue.items.contains("upf__VDD !== 1'b0") && glue.items.contains("upf__VDD !== 1'b1"),
            "an UNDETERMINED supply state must test for an unknown net:\n{}",
            glue.items
        );
    }

    /// IEEE 1801-2009/2013 §6.20/§6.21: `-include_scope` belongs to UPF 2.x
    /// and is applied there; it was removed in UPF 3.0, where it is reported.
    #[test]
    fn include_scope_follows_the_declared_revision() {
        let base = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_power_domain PD -include_scope
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
";
        let body = base.trim_start();
        let upf21 = format!("upf_version 2.1\n{body}");
        let glue21 = glue_for(DESIGN, "top", &upf21, None);
        let report21 = glue21.report.join("\n");
        assert!(
            !report21.contains("-include_scope is not an option")
                && !report21.contains("-include_scope is not part of"),
            "-include_scope is legal in UPF 2.1:\n{report21}"
        );
        let domain21 = glue21
            .report
            .iter()
            .find(|r| r.contains("power domain PD:"))
            .cloned()
            .unwrap_or_default();
        assert!(
            !domain21.contains("0 corruptible signals"),
            "-include_scope must include the current scope:\n{domain21}"
        );

        let upf30 = format!("upf_version 3.0\n{body}");
        let glue30 = glue_for(DESIGN, "top", &upf30, None);
        let report30 = glue30.report.join("\n");
        assert!(
            report30.contains("-include_scope is not part of IEEE 1801-2015 (UPF 3.0)"),
            "-include_scope was removed in UPF 3.0:\n{report30}"
        );
        let domain30 = glue30
            .report
            .iter()
            .find(|r| r.contains("power domain PD:"))
            .cloned()
            .unwrap_or_default();
        assert!(
            domain30.contains("0 corruptible signals"),
            "an out-of-revision -include_scope must not extend the domain:\n{domain30}"
        );
    }

    /// IEEE 1801 §6.21: a domain may declare additional supply-set handles
    /// with `-supply {handle [set]}`; `PD.handle` resolves in expressions and
    /// in `add_power_state`.
    #[test]
    fn domain_supply_set_handles_are_modelled() {
        let upf = "
set_design_top top
upf_version 3.0
create_supply_net VDD
create_supply_net VSS
create_supply_net VRET
create_supply_set SS -function {power VDD} -function {ground VSS}
create_supply_set RET -function {power VRET} -function {ground VSS}
create_power_domain PD -elements {.} -supply {primary SS} -supply {ret RET}
add_power_state RET -supply -state {ON -supply_expr {power == `{FULL_ON, 1.0}}}
add_power_state PD -domain -state {ON -logic_expr {PD.ret == ON}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("reported only") && !report.contains("is neither a power domain"),
            "PD.ret must resolve to the declared supply set:\n{report}"
        );
        assert!(
            report.contains("power state PD (domain): ON declared")
                && report.contains("supply state RET (supply set): ON declared"),
            "both the handle state and the domain state must compile:\n{report}"
        );
        assert!(
            glue.items.contains("upf__VRET === 1'b1"),
            "the handle state predicate must read the handle's rail:\n{}",
            glue.items
        );

        let implicit = "
set_design_top top
upf_version 3.0
create_supply_net VRET
create_supply_net VSS
create_power_domain PD -elements {.} -supply {ret}
create_supply_set PD.ret -update -function {power VRET} -function {ground VSS}
add_power_state PD.ret -supply -state {ON -supply_expr {power == `{FULL_ON, 1.0}}}
";
        let implicit_glue = glue_for(DESIGN, "top", implicit, None);
        let implicit_report = implicit_glue.report.join("\n");
        assert!(
            !implicit_report.contains("was not previously created")
                && !implicit_report.contains("is neither a power domain"),
            "an implicit non-primary handle can be populated with -update:\n{implicit_report}"
        );
        assert!(
            implicit_report.contains("ON declared"),
            "the handle state must be declared:\n{implicit_report}"
        );
    }

    #[test]
    fn parent_isolation_uses_parent_rail_even_after_update() {
        let base = "
set_design_top top
upf_version 3.0
create_power_domain ROOT -elements {.}
create_power_domain PD -elements {u}
create_supply_net VTOP
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net ROOT -primary_power_net VTOP -primary_ground_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation iso -domain PD -elements {u} -applies_to outputs -isolation_signal {en} -clamp_value 1";
        for options in [
            " -location parent -isolation_supply {}",
            "\nset_isolation iso -domain PD -update -location parent -isolation_supply {}",
        ] {
            let glue = glue_for(ISO_DESIGN, "top", &format!("{base}{options}\n"), None);
            let gate = glue.items.lines().find(|l| l.contains("en === 1'b1")).unwrap();
            assert!(gate.contains("upf__VTOP === 1'b1"), "{gate}");
            assert!(!gate.contains("upf__VDD"), "{gate}");
        }
    }

    #[test]
    fn cyclic_domain_handles_are_diagnosed() {
        let path = temp_upf("cycle", "upf_version 3.0\ncreate_power_domain PD -elements {.} -supply {a PD.b} -supply {b PD.a}\n");
        let mut model = Model::default();
        parse_upf_file(path.to_str().unwrap(), &mut model, &mut HashMap::new(), 0).unwrap();
        std::fs::remove_file(path).unwrap();
        model.validate();
        assert!(model.warnings.iter().any(|w| w.contains("cyclic supply handle")));
        assert_eq!(model.supply_set_rail("PD.a", true), None);
        assert_eq!(model.supply_set_rail("PD.b", false), None);
    }

    /// IEEE 1801 §4.7.4: a supply set has predefined ON and OFF states. ON is
    /// active when all required supply functions are FULL_ON (unless updated
    /// with an explicit defining expression); OFF is the fallback when no
    /// other named state is active.
    #[test]
    fn supply_sets_have_predefined_on_and_off_states() {
        let upf = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
create_power_domain PD_TOP -elements {.} -supply {primary SS}
add_power_state SS -supply -state {SLEEP -supply_expr {power == {FULL_ON 0.5}}}
add_power_state PD_TOP -domain -state {ON -logic_expr {PD_TOP.primary == ON}} -state {OFF -logic_expr {PD_TOP.primary == OFF}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("reported only"),
            "predefined supply-set states must resolve:\n{report}"
        );
        let on_line = glue
            .items
            .lines()
            .find(|l| l.contains("upf_ps_act__0_1 = "))
            .unwrap_or("");
        assert!(
            on_line.contains("upf__VDD === 1'b1") && on_line.contains("upf__VSS === 1'b1"),
            "the implicit ON state must require all supply functions FULL_ON:\n{}",
            glue.items
        );

        // ON.TURBO refines the predefined ON state.
        let refine = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
create_power_domain PD_TOP -elements {.} -supply {primary SS}
add_power_state SS -supply -state {ON.TURBO -logic_expr {clk == 1'b1}}
";
        let glue = glue_for(DESIGN, "top", refine, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("reported only") && !report.contains("refines 'ON'"),
            "ON.TURBO must refine the predefined ON state:\n{report}"
        );
        let refine_line = glue
            .items
            .lines()
            .find(|l| l.contains("upf_ps_act__0_0 = "))
            .unwrap_or("");
        assert!(
            refine_line.contains("clk == 1'b1") && refine_line.contains("upf__VDD === 1'b1"),
            "the refinement must conjoin ON with its own expression:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.49 / §9.9: with no -elements, a level-shifter strategy
    /// covers every port on the interface of the domain (the boundary ports of
    /// the domain's elements), not the ports of the scope module.
    #[test]
    fn level_shifter_defaults_to_domain_interface_ports() {
        let design = "
module core(input logic a, output logic y);
  assign y = a;
endmodule
module top;
  logic a = 1'b1;
  logic y;
  core dut(.a(a), .y(y));
endmodule
";
        let upf = "
set_design_top top
create_supply_net VDD1
create_supply_net VDD2
create_supply_net VSS
create_supply_set SS_IN -function {power VDD1} -function {ground VSS}
create_supply_set SS_OUT -function {power VDD2} -function {ground VSS}
create_power_domain PD -elements {dut}
set_level_shifter LS -domain PD -input_supply SS_IN -output_supply SS_OUT
";
        let glue = glue_for(design, "top", upf, None);
        assert!(
            glue.items.contains("force dut.a = 'x; else release dut.a;"),
            "the domain input boundary port must be shifted:\n{}",
            glue.items
        );
        assert!(
            glue.items.contains("force dut.y = 'x; else release dut.y;"),
            "the domain output boundary port must be shifted:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §9.3.1: `get_power_state` / `set_power_state` accept a
    /// supply-set handle `<domain>.<slot>` established by
    /// `create_power_domain -supply {handle set}`.
    #[test]
    fn power_state_api_resolves_domain_supply_handles() {
        let upf = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_supply_net VRET
create_supply_set SS -function {power VDD} -function {ground VSS}
create_supply_set RET -function {power VRET} -function {ground VSS}
create_power_domain PD -elements {.} -supply {primary SS} -supply {ret RET}
add_power_state RET -supply -state {RUN -supply_expr {power == {FULL_ON 1.0}}}
add_power_state PD -domain -state {ON -logic_expr {PD.ret == RUN}} -state {OFF -logic_expr {PD.ret == OFF}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("reported only"),
            "the domain handle state expressions must resolve:\n{report}"
        );
        assert!(
            glue.package.contains("\"PD.ret\": return "),
            "get_power_state must accept the domain handle:\n{}",
            glue.package
        );
        assert!(
            glue.package.contains("\"PD.ret\": begin"),
            "set_power_state must accept the domain handle:\n{}",
            glue.package
        );
    }

    /// IEEE 1801 §4.5.4.7 / §4.7.4: required supply functions are those the
    /// supply set actually uses; a primary supply set with only a power
    /// function is not an always-on domain.
    #[test]
    fn power_only_primary_supply_is_not_always_on() {
        let upf = "
set_design_top top
create_supply_net VDD
create_supply_set SS -function {power VDD}
create_power_domain PD_TOP -elements {.} -supply {primary SS}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("no primary supplies (always on)"),
            "a power-only supply set has a required power function:\n{report}"
        );
        assert!(
            glue.items.contains("wire upf_pd__PD_TOP = (upf__VDD === 1'b1 && !upf__VDD_partial);"),
            "the domain state must follow its power rail:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.46: `set_domain_supply_net` requires both
    /// `-primary_power_net` and `-primary_ground_net`; omitting one is an error.
    #[test]
    fn set_domain_supply_net_requires_both_primary_nets() {
        let upf = "
set_design_top top
create_supply_net VDD
create_supply_net VSS
create_power_domain PD -elements {.}
set_domain_supply_net PD -primary_power_net VDD
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("error: set_domain_supply_net")
                && report.contains("requires both -primary_power_net and -primary_ground_net"),
            "a missing primary net must be an error:\n{report}"
        );
        assert!(
            report.contains("no primary supplies (always on)"),
            "an invalid set_domain_supply_net must not associate a partial supply:\n{report}"
        );
    }

    /// IEEE 1801 §6.53.1: when `-retention_condition` evaluates FALSE while
    /// the primary supply is not NORMAL, the retained value is corrupted.
    #[test]
    fn retention_condition_false_during_powerdown_corrupts_retained_value() {
        let upf = "
set_design_top top
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention RET -domain PD -save_signal {clk posedge} -restore_signal {clk negedge} -retention_condition {clk}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.items
                .contains("if (!(upf_pd__PD) && !(clk)) upf_ret__0_valid = 0;"),
            "a false retention condition while powered down must invalidate the retained value:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.13: connecting the same logic port to a second logic net
    /// is an error; the first connection is kept.
    #[test]
    fn connect_logic_net_rejects_conflicting_port_connection() {
        let upf = "
set_design_top top
create_logic_port {LP1} -direction out
create_logic_net {LN1 LN2}
connect_logic_net LN1 -ports {LP1}
connect_logic_net LN2 -ports {LP1}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("error: connect_logic_net") && report.contains("already connected"),
            "a conflicting logic-net connection must be an error:\n{report}"
        );
    }

    /// The guide promises that modelled-syntax options without a runtime
    /// effect are reported: `-pg_type` indirect supply connections and
    /// composite-domain `-subdomains` are not modelled by this subset.
    #[test]
    fn unmodelled_connection_and_subdomain_options_are_reported() {
        let upf = "
set_design_top top
create_supply_net VDD
connect_supply_net VDD -pg_type {power} -cells {u}
create_power_domain P1 -elements {.}
create_power_domain P2 -elements {.}
create_power_domain PCOMP -subdomains {P1 P2}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("'connect_supply_net' VDD: -pg_type is parsed but has no effect"),
            "-pg_type must be reported as unmodelled:\n{report}"
        );
        assert!(
            report.contains("'connect_supply_net' VDD: -cells is parsed but has no effect"),
            "-cells must be reported as unmodelled:\n{report}"
        );
        assert!(
            report.contains("'create_power_domain' PCOMP: -subdomains is parsed but has no effect"),
            "-subdomains must be reported as unmodelled:\n{report}"
        );
    }

    /// IEEE 1801 §6.44 / §6.40: the legacy `set_isolation_control` publishes
    /// only `high` and `low` as `-isolation_sense`.
    #[test]
    fn legacy_isolation_control_reports_invalid_sense() {
        let upf = "
set_design_top top
upf_version 2.1
create_supply_net VDD
create_supply_net VSS
create_power_domain PD -elements {.}
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation iso -domain PD -elements {.} -clamp_value 0
set_isolation_control iso -domain PD -isolation_signal clk -isolation_sense sideways
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            report.contains("invalid -isolation_sense 'sideways'"),
            "legacy set_isolation_control must validate the sense:\n{report}"
        );
    }

    /// IEEE 1801 §6.27 / §6.5.4: bias functions (nwell, pwell, deepnwell,
    /// deeppwell) of a supply set are retained and can be referenced in
    /// `-supply_expr`.
    #[test]
    fn bias_supply_functions_resolve_in_supply_expr() {
        let upf = "
set_design_top top
upf_version 4.0
create_supply_net VDD
create_supply_net VSS
create_supply_net VNW
create_supply_set SS -function {power VDD} -function {ground VSS} -function {nwell VNW}
add_power_state SS -supply -state {BIAS -supply_expr {(nwell == {FULL_ON 1.0}) && (SS.nwell == {FULL_ON 1.0})}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("cannot resolve supply reference 'nwell'")
                && !report.contains("reported only"),
            "bias functions must resolve in supply expressions:\n{report}"
        );
        assert!(
            glue.items.contains("upf__VNW === 1'b1 && !upf__VNW_partial && upf__VNW_v == 1.0"),
            "the nwell rail must be part of the state predicate:\n{}",
            glue.items
        );
    }

    // ---- Next-batch IEEE 1801 regression probes (documented mismatches) ----

    /// IEEE 1801-2024 §6.10: `associate_supply_set supply_set_name_list
    /// [-handle supply_set_handle]` associates two or more supply sets given
    /// positionally; the `-handle` option is optional. Association implicitly
    /// connects corresponding functions (§4.5.5.3). The current parser ignores
    /// the command completely when `-handle` is absent.
    #[test]
    fn associate_supply_set_positionally_associates_supply_set_lists() {
        let upf = "
set_design_top top
upf_version 4.0
create_supply_net VDD1
create_supply_net VDD2
create_supply_net VSS
create_supply_set SS1 -function {power VDD1} -function {ground VSS}
create_supply_set SS2 -function {power VDD2} -function {ground VSS}
associate_supply_set {SS1 SS2}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.report.iter().any(|r| {
                r.contains("associate_supply_set") && r.contains("SS1") && r.contains("SS2")
            }),
            "IEEE 1801 §6.10: positional supply-set association must be modelled:\n{:?}",
            glue.report
        );
    }

    /// IEEE 1801-2024 §6.10: user-defined supply-set handles such as
    /// `PD.backup` are legal `-handle` targets, not only `<domain>.primary`.
    #[test]
    fn associate_supply_set_accepts_user_defined_domain_handles() {
        let upf = "
set_design_top top
upf_version 4.0
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
create_power_domain PD -elements {.} -supply {backup SS}
associate_supply_set SS -handle PD.backup
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            !glue.report.join("\n").contains("is not modelled"),
            "IEEE 1801 §6.10: -handle PD.backup must be accepted:\n{:?}",
            glue.report
        );
        assert!(
            glue.package.contains("\"PD.backup\""),
            "IEEE 1801 §6.10: the handle must be visible in the UPF API:\n{}",
            glue.package
        );
    }

    /// IEEE 1801-2024 §9.3.1: `set_power_state()` on a domain/group traverses
    /// the `<object>==<state>` terms of the state's defining expression and
    /// recursively sets the dependent leaf supply states. The current
    /// implementation only assigns `upf_ps__N`.
    #[test]
    fn set_power_state_on_domain_traverses_supply_dependencies() {
        let upf = "
set_design_top top
upf_version 3.1
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
create_power_domain PD -elements {.} -supply {primary SS}
add_power_state SS -supply -state {OFF -supply_expr {power == OFF}}
add_power_state PD -domain -state {OFF -logic_expr {PD.primary == OFF}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let pkg = glue.package;
        let branch = pkg
            .split("\"PD\": begin")
            .nth(1)
            .unwrap_or("")
            .split("\"PD.primary\": begin")
            .next()
            .unwrap_or("");
        assert!(
            branch.contains("upf_set_supply_state") || branch.contains("set_power_state("),
            "IEEE 1801 §9.3.1: set_power_state('PD','OFF') must set dependent supply states:\n{branch}"
        );
    }

    /// IEEE 1801-2024 §9.3.1 a) 2): for a `<function>!=<value>` term in the
    /// supply expression of a supply-set power state, set_power_state() shall
    /// set that function's supply state to UNDETERMINED.
    #[test]
    fn set_power_state_not_equal_term_sets_undetermined() {
        let upf = "
set_design_top top
upf_version 4.0
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
add_power_state SS -supply -state {UNDEF -supply_expr {power != FULL_ON}}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let branch = glue
            .package
            .split("\"UNDEF\": begin")
            .nth(1)
            .unwrap_or("")
            .split("default:")
            .next()
            .unwrap_or("");
        assert!(
            branch.contains("UNDETERMINED"),
            "IEEE 1801 §9.3.1 a)2): '!=' terms must set UNDETERMINED:\n{branch}"
        );
    }

    /// IEEE 1801-2024 §6.23 / §9.2.2: `-ack_port` and `-ack_delay` define a
    /// delayed acknowledgement signal driven by the switch state (and x in an
    /// error state). They are currently reported as having no effect.
    #[test]
    fn power_switch_ack_port_and_ack_delay_drive_ack_net() {
        let upf = "
set_design_top top
upf_version 4.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_net VDD_SW
create_logic_net ack_net
set_domain_supply_net PD -primary_power_net VDD_SW -primary_ground_net VSS
create_power_switch SW -domain PD -input_supply_port {in VDD} -output_supply_port {out VDD_SW} -control_port {ctrl clk} -on_state {ON in {ctrl}} -ack_port {ack ack_net 1'b1} -ack_delay {ack 2}
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.items.contains("ack_net"),
            "IEEE 1801 §9.2.2: the switch must drive the acknowledge net:\n{}",
            glue.items
        );
    }

    /// IEEE 1801-2024 §6.48: `-async_set_reset` requires `-clamp_value latch`;
    /// with latch, `-async_clamp_value` selects the asynchronous set/reset value
    /// (§9.8). Neither the legality check nor the latch behaviour is modelled.
    #[test]
    fn isolation_async_set_reset_requires_latch_and_drives_clamp() {
        let bad = "
set_design_top top
upf_version 4.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO -domain PD -elements {u_b/q} -isolation_signal clk -clamp_value 0 -async_set_reset {clk high} -async_clamp_value 0
";
        let bad_glue = glue_for(DESIGN, "top", bad, None);
        assert!(
            bad_glue.report.join("\n").contains("latch"),
            "IEEE 1801 §6.48: -async_set_reset with a non-latch clamp is an error:\n{:?}",
            bad_glue.report
        );
        let good = bad.replace("-clamp_value 0", "-clamp_value latch");
        let good_glue = glue_for(DESIGN, "top", &good, None);
        assert!(
            !good_glue
                .report
                .join("\n")
                .contains("-async_set_reset is parsed but has no effect"),
            "IEEE 1801 §9.8: latch + async_set_reset must model the async clamp:\n{:?}",
            good_glue.report
        );
    }

    /// IEEE 1801 §6.48 / §6.51: the UPF_clamp_value attribute is attached to
    /// the isolated port itself (`u_b/q`), even when isolation is inserted on
    /// the parent net connected to that port. `-elements` and `-ports` both
    /// name the child port here.
    #[test]
    fn isolation_clamp_uses_child_port_attribute() {
        let design = "
module blk(output logic q);
  assign q = 1'b1;
endmodule
module top;
  logic out_sig;
  blk u_b(.q(out_sig));
endmodule
";
        for (option, selector) in [
            ("-elements", "u_b/q"),
            ("-ports", "u_b/q"),
            ("-elements", "u_b"),
        ] {
            let upf = format!("
set_design_top top
upf_version 4.0
create_power_domain PB -elements {{u_b}}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PB -primary_power_net VDD -primary_ground_net VSS
set_port_attributes {option} {{{selector}}} -clamp_value 1
set_isolation I -domain PB -applies_to outputs -isolation_power_net VDD -isolation_ground_net VSS -isolation_signal iso -isolation_sense high -location parent
");
            let glue = glue_for(design, "top", &upf, None);
            let relevant = glue
                .items
                .lines()
                .filter(|line| line.contains("Isolation") || line.contains("out_sig"))
                .collect::<Vec<_>>()
                .join("\n");
            assert!(
                glue.items.contains("force out_sig = '1"),
                "IEEE 1801 §6.48: the child port's UPF_clamp_value must clamp its parent net to 1 ({option} {{{selector}}}):\n{relevant}"
            );
            assert!(
                glue.items.contains("clamp 1"),
                "IEEE 1801 §6.48: the clamp display must report 1 ({option} {{{selector}}}):\n{relevant}"
            );
        }
    }

    /// IEEE 1801-2024 §6.48 / §6.51: when `set_isolation` omits `-clamp_value`,
    /// the UPF_clamp_value attribute from `set_port_attributes` shall be used,
    /// and it is an error if no attribute was defined or it is `any`.
    #[test]
    fn isolation_default_clamp_comes_from_port_attributes() {
        let upf = "
set_design_top top
upf_version 4.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_port_attributes -elements {q} -clamp_value 1
set_isolation ISO -domain PD -elements {u_b/q} -isolation_signal clk
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            glue.items.contains("clamp 1"),
            "IEEE 1801 §6.48: the UPF_clamp_value attribute must supply the clamp value:\n{}",
            glue.items
                .lines()
                .filter(|l| l.contains("Isolation") || l.contains("force"))
                .collect::<Vec<_>>()
                .join("\n")
        );
    }

    /// IEEE 1801-2024 §6.53 / §9.7: `-async_set_reset_effect` defines how
    /// asynchronous set/reset affects the retained value during the restore
    /// period (ignored | retained_value | output_value).
    #[test]
    fn retention_async_set_reset_effect_is_modelled() {
        let upf = "
set_design_top top
upf_version 4.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_retention RET -domain PD -save_signal {clk posedge} -restore_signal {clk negedge} -async_set_reset_effect ignored
";
        let glue = glue_for(DESIGN, "top", upf, None);
        assert!(
            !glue.report.join("\n").contains("-async_set_reset_effect is parsed but has no effect"),
            "IEEE 1801 §6.53: -async_set_reset_effect must affect restore semantics:\n{:?}",
            glue.report
        );
    }

    /// IEEE 1801 §6.53: an effect of an asynchronous reset is reported
    /// and not simulated; its glue read a signal that the design does not have.
    #[test]
    fn retention_reset_effects_are_reported() {
        for effect in ["retained_value", "output_value"] {
            let upf = format!(
                "{ROOT_UPF}set_retention RET -domain PD_TOP -save_signal {{clk posedge}} \
                 -restore_signal {{clk negedge}} -async_set_reset_effect {effect}\n"
            );
            let glue = glue_for(DESIGN, "top", &upf, None);
            assert!(!glue.items.contains("UPF_GENERIC_ASYNC_SET_RESET"), "{}", glue.items);
            assert!(glue.report.iter().any(|r| r.contains(effect) && r.contains("no effect")), "{:#?}", glue.report);
        }
    }

    /// IEEE 1801-2024 §6.48 / §6.49: `-exclude_elements` and `-location` are
    /// applied by the isolation and level-shifter generators, so they must not
    /// also be reported as parsed-but-having-no-effect. Instance-level
    /// `-exclude_elements` must remove all ports of that instance.
    #[test]
    fn applied_exclude_elements_and_location_are_not_reported_unmodelled() {
        let upf = "
set_design_top top
upf_version 3.1
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
create_supply_set SS -function {power VDD} -function {ground VSS}
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO -domain PD -elements {u_b} -exclude_elements {u_b/q} -isolation_signal clk -location self -clamp_value 0
set_level_shifter LS -domain PD -elements {u_b/q u_b/d} -exclude_elements {u_b} -input_supply SS -output_supply SS
";
        let glue = glue_for(DESIGN, "top", upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("-exclude_elements is parsed but has no effect")
                && !report.contains("-location is parsed but has no effect"),
            "IEEE 1801 §6.48/§6.49: applied options must not be reported unmodelled:\n{report}"
        );
        assert!(
            !glue.items.contains("upf_shifter__LS_u_b_q"),
            "IEEE 1801 §6.49: -exclude_elements u_b must exclude u_b/q:\n{}",
            glue.items
        );
    }

    /// IEEE 1801-2024 §6.48 / §9.8: `-clamp_value` accepts a user-defined
    /// value (e.g. an enum literal) for ports of a user-defined datatype.
    #[test]
    fn isolation_clamp_value_accepts_user_defined_enum_value() {
        let design = "
typedef enum logic [1:0] { IDLE = 2'b00, SAFE = 2'b10 } state_e;
module blk(input logic clk, input state_e d, output state_e q);
  always @(posedge clk) q <= d;
endmodule
module top;
  logic clk = 0; state_e d = SAFE; state_e q;
  blk u_b(.clk(clk), .d(d), .q(q));
endmodule
";
        let upf = "
set_design_top top
upf_version 4.0
create_power_domain PD -elements {.}
create_supply_net VDD
create_supply_net VSS
set_domain_supply_net PD -primary_power_net VDD -primary_ground_net VSS
set_isolation ISO -domain PD -elements {u_b/q} -isolation_signal clk -clamp_value SAFE
";
        let glue = glue_for(design, "top", upf, None);
        assert!(
            !glue.report.join("\n").contains("not simulated"),
            "IEEE 1801 §6.48: user-defined clamp values must be modelled:\n{:?}",
            glue.report
        );
        assert!(
            glue.items.contains("SAFE"),
            "IEEE 1801 §9.8: the isolated output must clamp to the user value:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.44/§6.48/§6.49: `-update` is a published option of
    /// `set_isolation` in every revision and of `set_repeater` since 2018.
    /// A legal refinement must not be diagnosed as an unknown option.
    #[test]
    fn refinement_update_options_are_accepted() {
        let iso = format!(
            "{ROOT_UPF}
upf_version 3.0
set_isolation ISO -domain PD_TOP -elements {{u_b/q}} -isolation_signal clk -clamp_value 0
set_isolation ISO -domain PD_TOP -update -elements {{u_b/d}}
"
        );
        let glue = glue_for(DESIGN, "top", &iso, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("-update is not an option")
                && !report.contains("-update is parsed but has no effect"),
            "IEEE 1801 §6.44: set_isolation -update must refine the strategy:\n{report}"
        );

        let rep = format!(
            "{ROOT_UPF}
upf_version 3.1
set_repeater REP -domain PD_TOP -repeater_supply PD_TOP.primary
set_repeater REP -domain PD_TOP -update -elements {{u_b/q}}
"
        );
        let glue = glue_for(DESIGN, "top", &rep, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("-update is not an option")
                && !report.contains("option -update is not part of"),
            "IEEE 1801-2018 §6.49: set_repeater -update must be accepted:\n{report}"
        );

        for version in ["2.1", "3.0"] {
            let rep_earlier = format!(
                "{ROOT_UPF}
upf_version {version}
set_repeater REP -domain PD_TOP -repeater_supply_set PD_TOP.primary
set_repeater REP -domain PD_TOP -update -elements {{u_b/q}}
"
            );
            let glue = glue_for(DESIGN, "top", &rep_earlier, None);
            assert!(
                !glue
                    .report
                    .join("\n")
                    .contains("-update is not an option"),
                "IEEE 1801 §6.48: set_repeater -update is published in UPF {version}:\n{:?}",
                glue.report
            );
        }
    }

    /// IEEE 1801 §6.51: `[-attribute {name value}]*` is repeatable; every
    /// `-attribute` option must be recorded, not only the last one.
    #[test]
    fn set_port_attributes_collects_repeated_attribute_options() {
        let upf = format!(
            "{ROOT_UPF}
upf_version 4.0
set_port_attributes -ports {{q}} -attribute {{UPF_clamp_value latch}} -attribute {{UPF_async_clamp_value 0}}
set_isolation ISO -domain PD_TOP -elements {{u_b/q}} -isolation_signal clk -clamp_value latch -async_set_reset {{rst high}}
"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        let report = glue.report.join("\n");
        assert!(
            !report.contains("-async_set_reset requires"),
            "IEEE 1801 §6.48: UPF_async_clamp_value from the second -attribute must be kept:\n{report}"
        );
        assert!(
            glue.items.contains("upf_iso__"),
            "IEEE 1801 §6.48: UPF_clamp_value latch from the first -attribute must be kept:\n{}",
            glue.items
        );
    }

    /// IEEE 1801 §6.41/§6.48: when `set_isolation_control` supplies the
    /// control signal for a strategy without `-clamp_value`, the port's
    /// UPF_clamp_value attribute still determines the clamp value.
    #[test]
    fn isolation_control_keeps_the_port_clamp_attribute() {
        let upf = format!(
            "{ROOT_UPF}
upf_version 4.0
set_port_attributes -ports {{q}} -clamp_value 1
set_isolation ISO -domain PD_TOP -elements {{u_b/q}}
set_isolation_control ISO -domain PD_TOP -isolation_signal clk -isolation_sense high
"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        assert!(
            glue.items.contains("clamp 1") && !glue.items.contains("clamp 0"),
            "IEEE 1801 §6.48: set_isolation_control must not override UPF_clamp_value:\n{}",
            glue.items
                .lines()
                .filter(|l| l.contains("clamp") || l.contains("force"))
                .collect::<Vec<_>>()
                .join("\n")
        );
    }

    /// IEEE 1801-2024 §4.9.1: in implementation UPF, `set_isolation -update`
    /// permits only -elements, -location, -isolation_supply, -instance and
    /// -force_isolation; -exclude_elements was allowed in earlier revisions.
    #[test]
    fn upf_4_isolation_update_rejects_exclude_elements() {
        let upf = format!(
            "{ROOT_UPF}
upf_version 4.0
set_isolation ISO -domain PD_TOP -elements {{u_b/q}} -isolation_signal clk -clamp_value 0
set_isolation ISO -domain PD_TOP -update -exclude_elements {{u_b/d}}
"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        assert!(
            glue.report.join("\n").contains(
                "option -exclude_elements cannot be combined with -update in IEEE 1801-2024"
            ),
            "IEEE 1801-2024 §4.9.1: -exclude_elements is not in the -update allow-list:\n{:?}",
            glue.report
        );
        let earlier = upf.replace("upf_version 4.0", "upf_version 3.1");
        let glue = glue_for(DESIGN, "top", &earlier, None);
        assert!(
            !glue
                .report
                .join("\n")
                .contains("cannot be combined with -update"),
            "IEEE 1801-2018 §6.45: -exclude_elements may refine an isolation strategy:\n{:?}",
            glue.report
        );
    }

    /// IEEE 1801 §6.51: `set_port_attributes` is a modelled command; a
    /// misspelled option must not be silently ignored, since its clamp
    /// attribute would then be missing from isolation simulation.
    #[test]
    fn set_port_attributes_reports_unknown_option() {
        let upf = format!(
            "{ROOT_UPF}
upf_version 4.0
set_port_attributes -ports {{q}} -clamp_valu 1
"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        assert!(
            glue.report
                .join("\n")
                .contains("-clamp_valu is not an option"),
            "IEEE 1801 §6.51: a misspelled set_port_attributes option must be reported:\n{:?}",
            glue.report
        );
    }

    /// IEEE 1801-2024 §6.48: if `-clamp_value` is specified it shall be an
    /// error when it conflicts with the port's UPF_clamp_value attribute.
    #[test]
    fn upf_4_reports_clamp_value_conflicting_with_port_attribute() {
        let upf = format!(
            "{ROOT_UPF}
upf_version 4.0
set_port_attributes -ports {{q}} -clamp_value 1
set_isolation ISO -domain PD_TOP -elements {{u_b/q}} -isolation_signal clk -clamp_value 0
"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        assert!(
            glue.report
                .join("\n")
                .contains("conflicts with the UPF_clamp_value attribute"),
            "IEEE 1801-2024 §6.48: a conflicting -clamp_value must be reported:\n{:?}",
            glue.report
        );
    }

    /// IEEE 1801 §9.10: a repeater corrupts its output when its supply set
    /// has a non-NORMAL simstate. Partial-on changes only `_partial`, so a
    /// process sensitive to the rail state alone never fires.
    #[test]
    fn repeater_watches_partial_on_rail_state() {
        let upf = format!(
            "{ROOT_UPF}
upf_version 3.0
set_repeater REP -domain PD_TOP -elements {{u_b/q}} -repeater_supply PD_TOP.primary
"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        let line = glue
            .items
            .lines()
            .find(|l| l.contains("upf_repeater__REP_"))
            .unwrap_or_else(|| panic!("no repeater process:\n{}", glue.items));
        assert!(
            line.contains("upf__VDD_partial") && line.contains("upf__VSS_partial"),
            "IEEE 1801 §9.10: partial-on must trigger the repeater process:\n{line}"
        );
    }

    /// IEEE 1801 §6.55/§6.59 (2013-2018): `-update_any` is a published
    /// `use_interface_cell` option in UPF 2.1/3.0/3.1.
    #[test]
    fn use_interface_cell_update_any_is_a_published_option() {
        let upf = format!(
            "{ROOT_UPF}
upf_version 3.0
create_power_switch SW -domain PD_TOP -input_supply_port {{in VDD}} -output_supply_port {{out VDD}} -control_port {{ctrl clk}} -on_state {{on in {{clk}}}}
set_isolation ISO -domain PD_TOP -elements {{u_b/q}} -isolation_signal clk -clamp_value 0
use_interface_cell IC -strategy ISO -domain PD_TOP -lib_cells {{ISO1}} -update_any 1
"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        assert!(
            !glue
                .report
                .iter()
                .any(|r| r.contains("-update_any is not an option")),
            "IEEE 1801-2015 §6.55: -update_any is published:\n{:?}",
            glue.report
        );
        assert!(
            glue.report
                .iter()
                .any(|r| r.contains("-update_any is parsed but has no effect")),
            "a published unmodelled option must report that it has no effect:\n{:?}",
            glue.report
        );
    }

    /// IEEE 1801-2015 §6.49: `-update` adds information to the base command,
    /// including `-async_set_reset_effect`.
    #[test]
    fn set_retention_update_merges_async_set_reset_effect() {
        let upf = format!(
            "{ROOT_UPF}
upf_version 3.0
set_retention RET -domain PD_TOP -retention_supply PD_TOP.primary -save_signal {{clk posedge}} -restore_signal {{clk negedge}} -async_set_reset_effect ignored
set_retention RET -domain PD_TOP -update -async_set_reset_effect retained_value
"
        );
        let path = std::env::temp_dir().join(format!(
            "xezim_core_upf_ret_update_{}.upf",
            std::process::id()
        ));
        std::fs::write(&path, upf).unwrap();
        let mut model = Model::default();
        parse_upf_file(path.to_str().unwrap(), &mut model, &mut HashMap::new(), 0).unwrap();
        std::fs::remove_file(&path).ok();
        assert_eq!(
            model.retentions[0].async_set_reset_effect.as_deref(),
            Some("retained_value"),
            "IEEE 1801 §6.53: -update must modify the existing effect"
        );
    }

    /// IEEE 1801 §6.48: it is erroneous if an isolation strategy isolates its
    /// own control signal.
    #[test]
    fn isolation_strategy_isolating_its_own_control_is_reported() {
        let upf = format!(
            "{ROOT_UPF}
upf_version 4.0
set_isolation ISO -domain PD_TOP -elements {{u_b/q}} -isolation_signal u_b/q -clamp_value 0
"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        assert!(
            glue.report
                .join("\n")
                .contains("isolates its own isolation control signal"),
            "IEEE 1801 §6.48: isolating the control signal is erroneous:\n{:?}",
            glue.report
        );
    }

    /// IEEE 1801 §6.48: an explicit `-async_clamp_value` shall be an error if
    /// it conflicts with the port's `UPF_async_clamp_value` attribute.
    #[test]
    fn upf_4_reports_async_clamp_value_conflicting_with_port_attribute() {
        let upf = format!(
            "{ROOT_UPF}
upf_version 4.0
set_port_attributes -ports {{u_b/q}} -async_clamp_value 0
set_isolation ISO -domain PD_TOP -elements {{u_b/q}} -isolation_signal clk -clamp_value latch -async_set_reset {{rst high}} -async_clamp_value 1
"
        );
        let glue = glue_for(DESIGN, "top", &upf, None);
        assert!(
            glue.report
                .join("\n")
                .contains("conflicts with the UPF_async_clamp_value attribute"),
            "IEEE 1801-2024 §6.48: conflicting -async_clamp_value must be reported:\n{:?}",
            glue.report
        );
    }

}
