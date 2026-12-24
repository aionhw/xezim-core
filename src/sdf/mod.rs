//! SDF (Standard Delay Format) parser and annotator.
//! IEEE 1497-2001: Standard Delay Format (SDF) for the Electronic Design Process.
//!
//! Parses SDF files and annotates gate-level netlists with pin-to-pin delays
//! for timing-accurate simulation.
//!
//! Supported constructs:
//!   - IOPATH delays (rise/fall, min:typ:max)
//!   - INTERCONNECT delays
//!   - TIMINGCHECK limits (SETUP, HOLD, SETUPHOLD, RECOVERY, REMOVAL, RECREM,
//!     SKEW, WIDTH, PERIOD, NOCHANGE)
//!   - TIMESCALE
//!   - CELL/INSTANCE hierarchy

use crate::hasher::HashMap;
use std::sync::Arc;

/// A parsed SDF delay file.
#[derive(Debug, Clone)]
pub struct SdfFile {
    pub version: String,
    pub design: String,
    pub timescale: f64, // in seconds (e.g., 1e-9 for 1ns)
    pub cells: Vec<SdfCell>,
}

/// A CELL entry in the SDF file.
#[derive(Debug, Clone)]
pub struct SdfCell {
    pub cell_type: String,
    pub instance: String, // hierarchical instance path
    pub delays: Vec<SdfDelay>,
    /// DELAY constructs read and not annotated (`PATHPULSE`, a `DEVICE`
    /// without a port, ...), by keyword, so the caller can say so.
    pub skipped: Vec<String>,
}

/// A single delay specification. A netlist's file has millions of these, and
/// most repeat the text of another, so the parts are shared.
#[derive(Debug, Clone)]
pub enum SdfDelay {
    /// IOPATH: one input and output, with an output transition delay list.
    IoPath {
        input: Arc<SdfTimingPort>,
        output: Arc<str>,
        values: Arc<Vec<DelayTriple>>,
        increment: bool,
        ifnone: bool,
    },
    /// INTERCONNECT: source → destination wire delay. `PORT` and `NETDELAY`
    /// name only the load: their `source` is empty, standing for every
    /// source on the net (IEEE 1800-2023 §32.4.4).
    Interconnect {
        source: Arc<str>,
        dest: Arc<str>,
        values: Arc<Vec<DelayTriple>>,
        increment: bool,
    },
    /// PATHPULSE / PATHPULSEPERCENT: the reject and error limits of the
    /// module paths from `input` to `output`, or of every path of the cell
    /// when both are empty (§30.7.3, Table 32-1). The error limit defaults
    /// to the reject limit. `percent` values are percentages of each path
    /// delay.
    PathPulse {
        input: Arc<str>,
        output: Arc<str>,
        values: Arc<Vec<DelayTriple>>,
        percent: bool,
    },
    /// TIMINGCHECK entry (`SETUP`, `HOLD`, `SETUPHOLD`, ...) with its ports
    /// in SDF order and its limit values; an empty `()` value is `None`.
    TimingCheck {
        kind: &'static str,
        ports: Arc<Vec<SdfTimingPort>>,
        values: Arc<Vec<Option<DelayTriple>>>,
    },
}

/// A TIMINGCHECK port: `D`, `(posedge CK)` or `(COND expr (posedge CK))`.
#[derive(Debug, Clone, PartialEq)]
pub struct SdfTimingPort {
    pub port: String,
    /// Edge identifier as written (`posedge`, `negedge`, `01`, ...).
    pub edge: Option<String>,
    /// `COND` expression text.
    pub cond: Option<String>,
}

/// A TIMINGCHECK limit for one cell instance, scaled to simulation ticks.
#[derive(Debug, Clone)]
pub struct SdfTimingLimit {
    pub cell_type: String,
    /// Instance path as written (`*` for every instance of `cell_type`).
    pub instance: String,
    pub kind: String,
    pub ports: Vec<SdfTimingPort>,
    pub limits: Vec<Option<i64>>,
}

/// A min:typ:max delay triple. Values in SDF timescale units.
#[derive(Debug, Clone, Copy)]
pub struct DelayTriple {
    pub min: Option<f64>,
    pub typ: Option<f64>,
    pub max: Option<f64>,
}

impl DelayTriple {
    pub fn single(v: f64) -> Self {
        Self {
            min: Some(v),
            typ: Some(v),
            max: Some(v),
        }
    }
}
/// Which delay value to use from the min:typ:max triple.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DelaySelect {
    Min,
    Typ,
    Max,
}

impl DelaySelect {
    pub fn pick(&self, triple: &DelayTriple) -> Option<f64> {
        match self {
            DelaySelect::Min => triple.min,
            DelaySelect::Typ => triple.typ,
            DelaySelect::Max => triple.max,
        }
    }
}

/// An SDF file whose cells name instances of the design by full path, with the
/// value to take from each triple and the scale to simulation ticks.
#[derive(Debug, Clone)]
pub struct ResolvedSdf {
    pub cells: Vec<SdfCell>,
    scale: f64,
    select: DelaySelect,
}

impl ResolvedSdf {
    /// `sim_timescale` is the simulation tick in seconds.
    pub fn new(sdf: SdfFile, sim_timescale: f64, select: DelaySelect) -> Self {
        Self {
            scale: sdf.timescale / sim_timescale,
            cells: sdf.cells,
            select,
        }
    }

    /// The selected value of `t` in ticks; `None` leaves the delay alone.
    pub fn ticks(&self, t: &DelayTriple) -> Option<i64> {
        self.select
            .pick(t)
            .map(|n| (n * self.scale).round() as i64)
    }

    /// The PATHPULSE and PATHPULSEPERCENT limits, in file order.
    pub fn pulse_limits(&self) -> Vec<SdfPulseLimit> {
        self.cells
            .iter()
            .flat_map(|cell| cell.delays.iter().map(move |delay| (cell, delay)))
            .filter_map(|(cell, delay)| pulse_limit(cell, delay, self.scale, self.select))
            .collect()
    }
}

/// The limits of `delay` if it is a PATHPULSE or PATHPULSEPERCENT of `cell`.
fn pulse_limit(
    cell: &SdfCell,
    delay: &SdfDelay,
    scale: f64,
    select: DelaySelect,
) -> Option<SdfPulseLimit> {
    let SdfDelay::PathPulse {
        input,
        output,
        values,
        percent,
    } = delay
    else {
        return None;
    };
    let pick = |v: Option<&DelayTriple>| {
        let v = select.pick(v?)?;
        Some(if *percent { v } else { (v * scale).round() })
    };
    let reject = pick(values.first());
    let error = if values.len() > 1 { pick(values.get(1)) } else { reject };
    let qualified = |t: &str| {
        if t.is_empty() || cell.instance.is_empty() {
            t.to_owned()
        } else {
            format!("{}.{t}", cell.instance)
        }
    };
    Some(SdfPulseLimit {
        instance: cell.instance.clone(),
        input: qualified(input),
        output: qualified(output),
        limits: [reject, error],
        percent: *percent,
    })
}

/// Annotated delays for simulation: maps (signal_id) → delay in simulation time units.
/// For each output signal, stores the delay from any input change to output update.
#[derive(Debug, Clone)]
pub struct SdfAnnotation {
    /// Map from output signal name → delay in simulation time units (integer).
    pub signal_delays: HashMap<String, u64>,
    /// Detailed per-pin delays keyed by destination.
    pub pin_delays: HashMap<String, Vec<PinDelay>>,
    /// Interconnect entries keyed by receiving terminal.
    pub interconnect_delays: HashMap<String, Vec<PinDelay>>,
    /// TIMINGCHECK limits, applied to the matching specify timing checks.
    pub timing_limits: Vec<SdfTimingLimit>,
    /// PATHPULSE and PATHPULSEPERCENT limits, in file order.
    pub pulse_limits: Vec<SdfPulseLimit>,
}

/// The pulse limits one PATHPULSE or PATHPULSEPERCENT entry annotates.
#[derive(Debug, Clone)]
pub struct SdfPulseLimit {
    /// The cell instance; its paths are the ones annotated.
    pub instance: String,
    /// The path's input and output (instance-qualified), both empty for
    /// every path of the cell.
    pub input: String,
    pub output: String,
    /// Reject and error limits: ticks, or percentages of the path delay
    /// when `percent`. A missing value leaves that limit alone.
    pub limits: [Option<f64>; 2],
    pub percent: bool,
}

#[derive(Debug, Clone)]
pub struct PinDelay {
    pub input: SdfTimingPort,
    pub values: Vec<Option<i64>>,
    pub increment: bool,
    pub ifnone: bool,
}

impl Default for SdfAnnotation {
    fn default() -> Self {
        Self::new()
    }
}

impl SdfAnnotation {
    pub fn new() -> Self {
        Self {
            signal_delays: HashMap::default(),
            pin_delays: HashMap::default(),
            interconnect_delays: HashMap::default(),
            timing_limits: Vec::new(),
            pulse_limits: Vec::new(),
        }
    }

    /// Get the maximum delay for an output signal (conservative for settle).
    pub fn get_delay(&self, signal_name: &str) -> u64 {
        self.signal_delays.get(signal_name).copied().unwrap_or(0)
    }
}

// ═══════════════════════════════════════════════════════════════════
// SDF Parser
// ═══════════════════════════════════════════════════════════════════

/// Parse an SDF file from string content.
pub fn parse_sdf(content: &str) -> Result<SdfFile, String> {
    let mut parser = SdfParser::new(content);
    parser.parse()
}

struct SdfParser<'a> {
    input: &'a str,
    pos: usize,
    divider: char,
    /// The parts read so far, by their source text.
    names: HashMap<&'a str, Arc<str>>,
    inputs: HashMap<&'a str, Arc<SdfTimingPort>>,
    delay_lists: HashMap<&'a str, Arc<Vec<DelayTriple>>>,
    check_ports: HashMap<&'a str, Arc<Vec<SdfTimingPort>>>,
    check_limits: HashMap<&'a str, Arc<Vec<Option<DelayTriple>>>>,
}

/// The part made from `text`, made only the first time the text is seen.
fn shared<'a, T: ?Sized>(
    seen: &mut HashMap<&'a str, Arc<T>>,
    text: &'a str,
    part: impl Into<Arc<T>>,
) -> Arc<T> {
    Arc::clone(seen.entry(text).or_insert_with(|| part.into()))
}

impl<'a> SdfParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            input,
            pos: 0,
            divider: '.',
            names: HashMap::default(),
            inputs: HashMap::default(),
            delay_lists: HashMap::default(),
            check_ports: HashMap::default(),
            check_limits: HashMap::default(),
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.input.len() {
            let ch = self.input.as_bytes()[self.pos];
            if ch == b' ' || ch == b'\t' || ch == b'\n' || ch == b'\r' {
                self.pos += 1;
            } else if self.input[self.pos..].starts_with("//") {
                // Line comment
                while self.pos < self.input.len() && self.input.as_bytes()[self.pos] != b'\n' {
                    self.pos += 1;
                }
            } else if self.input[self.pos..].starts_with("/*") {
                // Block comment
                self.pos += 2;
                while self.pos + 1 < self.input.len() {
                    if self.input[self.pos..].starts_with("*/") {
                        self.pos += 2;
                        break;
                    }
                    self.pos += 1;
                }
            } else {
                break;
            }
        }
    }

    fn peek(&self) -> Option<char> {
        self.input[self.pos..].chars().next()
    }

    fn expect_char(&mut self, ch: char) -> Result<(), String> {
        self.skip_ws();
        if self.peek() == Some(ch) {
            self.pos += 1;
            Ok(())
        } else {
            Err(format!("SDF: expected '{}' at pos {}", ch, self.pos))
        }
    }

    fn read_token(&mut self) -> String {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.input.len() {
            let ch = self.input.as_bytes()[self.pos];
            // IEEE 1497: backslash escapes the following character inside an
            // SDF identifier (e.g. `\.`, `\[`, `\]`, `\(`, `\)`, `\/`).
            if ch == b'\\' && self.pos + 1 < self.input.len() {
                self.pos += 2;
                continue;
            }
            if ch == b' '
                || ch == b'\t'
                || ch == b'\n'
                || ch == b'\r'
                || ch == b'('
                || ch == b')'
                || ch == b'"'
            {
                break;
            }
            self.pos += 1;
        }
        self.input[start..self.pos].to_string()
    }

    fn read_quoted_string(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.peek() != Some('"') {
            return Err(format!("SDF: expected '\"' at pos {}", self.pos));
        }
        self.pos += 1;
        let start = self.pos;
        while self.pos < self.input.len() && self.input.as_bytes()[self.pos] != b'"' {
            self.pos += 1;
        }
        let s = self.input[start..self.pos].to_string();
        if self.pos < self.input.len() {
            self.pos += 1;
        } // skip closing "
        Ok(s)
    }

    fn read_number(&mut self) -> f64 {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.input.len() {
            let ch = self.input.as_bytes()[self.pos];
            if ch.is_ascii_digit()
                || ch == b'.'
                || ch == b'-'
                || ch == b'+'
                || ch == b'e'
                || ch == b'E'
            {
                self.pos += 1;
            } else {
                break;
            }
        }
        self.input[start..self.pos].parse().unwrap_or(0.0)
    }

    fn at_end(&self) -> bool {
        self.pos >= self.input.len()
    }

    fn parse(&mut self) -> Result<SdfFile, String> {
        let mut file = SdfFile {
            version: String::new(),
            design: String::new(),
            timescale: 1e-9, // default 1ns
            cells: Vec::new(),
        };

        self.skip_ws();
        self.expect_char('(')?;
        let keyword = self.read_token();
        if keyword != "DELAYFILE" {
            return Err(format!("SDF: expected DELAYFILE, got {}", keyword));
        }

        loop {
            self.skip_ws();
            if self.at_end() {
                break;
            }
            match self.peek() {
                Some(')') => {
                    self.pos += 1;
                    break;
                }
                Some('(') => {
                    self.pos += 1;
                    let kw = self.read_token();
                    match kw.as_str() {
                        "SDFVERSION" => {
                            file.version = self.read_quoted_string()?;
                            self.expect_char(')')?;
                        }
                        "DESIGN" => {
                            file.design = self.read_quoted_string()?;
                            self.expect_char(')')?;
                        }
                        "DIVIDER" => {
                            let divider = self.read_token();
                            self.divider = match divider.as_str() {
                                "/" => '/',
                                "." => '.',
                                _ => return Err(format!("SDF: invalid DIVIDER '{divider}'")),
                            };
                            // The same text may now name another path.
                            self.names.clear();
                            self.inputs.clear();
                            self.check_ports.clear();
                            self.expect_char(')')?;
                        }
                        "DATE" | "VENDOR" | "PROGRAM" | "VERSION" | "VOLTAGE" | "PROCESS"
                        | "TEMPERATURE" => {
                            // Skip value
                            self.skip_to_close_paren();
                        }
                        "TIMESCALE" => {
                            file.timescale = self.parse_timescale()?;
                            self.expect_char(')')?;
                        }
                        "CELL" => {
                            file.cells.push(self.parse_cell()?);
                        }
                        _ => {
                            self.skip_to_close_paren();
                        }
                    }
                }
                _ => {
                    self.pos += 1;
                }
            }
        }

        Ok(file)
    }

    /// Whether the `(` at the current position opens a `(RETAIN ...)` group.
    fn retain_group_follows(&self) -> bool {
        let rest = self.input[self.pos + 1..].trim_start();
        rest.get(..6)
            .is_some_and(|w| w.eq_ignore_ascii_case("RETAIN"))
            && rest[6..]
                .chars()
                .next()
                .is_none_or(|c| c.is_whitespace() || c == '(')
    }

    fn skip_to_close_paren(&mut self) {
        let mut depth = 1;
        while self.pos < self.input.len() && depth > 0 {
            match self.input.as_bytes()[self.pos] {
                b'(' => depth += 1,
                b')' => depth -= 1,
                b'"' => {
                    self.pos += 1;
                    while self.pos < self.input.len() && self.input.as_bytes()[self.pos] != b'"' {
                        self.pos += 1;
                    }
                }
                _ => {}
            }
            self.pos += 1;
        }
    }

    fn parse_timescale(&mut self) -> Result<f64, String> {
        self.skip_ws();
        let num = self.read_number();
        let unit = self.read_token();
        let scale = match unit.as_str() {
            "s" => 1.0,
            "ms" => 1e-3,
            "us" => 1e-6,
            "ns" => 1e-9,
            "ps" => 1e-12,
            "fs" => 1e-15,
            _ => return Err(format!("SDF: unknown timescale unit '{}'", unit)),
        };
        Ok(num * scale)
    }

    fn parse_cell(&mut self) -> Result<SdfCell, String> {
        let mut cell = SdfCell {
            cell_type: String::new(),
            instance: String::new(),
            delays: Vec::new(),
            skipped: Vec::new(),
        };

        loop {
            self.skip_ws();
            match self.peek() {
                Some(')') => {
                    self.pos += 1;
                    break;
                }
                Some('(') => {
                    self.pos += 1;
                    let kw = self.read_token();
                    match kw.as_str() {
                        "CELLTYPE" => {
                            cell.cell_type = self.read_quoted_string()?;
                            self.expect_char(')')?;
                        }
                        "INSTANCE" => {
                            self.skip_ws();
                            // Instance can be empty (for wildcard) or a path
                            if self.peek() == Some(')') {
                                self.pos += 1;
                            } else {
                                cell.instance = self.read_path();
                                self.expect_char(')')?;
                            }
                        }
                        "DELAY" => {
                            self.parse_delay_section(&mut cell)?;
                        }
                        "TIMINGCHECK" => {
                            self.parse_timingcheck_section(&mut cell)?;
                        }
                        _ => {
                            self.skip_to_close_paren();
                        }
                    }
                }
                None => break,
                _ => {
                    self.pos += 1;
                }
            }
        }

        cell.delays.shrink_to_fit();
        Ok(cell)
    }

    fn parse_delay_section(&mut self, cell: &mut SdfCell) -> Result<(), String> {
        loop {
            self.skip_ws();
            match self.peek() {
                Some(')') => {
                    self.pos += 1;
                    return Ok(());
                }
                Some('(') => {
                    self.pos += 1;
                    let kw = self.read_token();
                    match kw.as_str() {
                        "ABSOLUTE" | "INCREMENT" => {
                            self.parse_delay_entries(cell, kw == "INCREMENT")?;
                        }
                        _ => {
                            self.skip_to_close_paren();
                        }
                    }
                }
                None => return Ok(()),
                _ => {
                    self.pos += 1;
                }
            }
        }
    }

    fn parse_delay_entries(&mut self, cell: &mut SdfCell, increment: bool) -> Result<(), String> {
        loop {
            self.skip_ws();
            match self.peek() {
                Some(')') => {
                    self.pos += 1;
                    return Ok(());
                }
                Some('(') => {
                    self.pos += 1;
                    let start = self.pos;
                    let kw = self.read_token();
                    match kw.as_str() {
                        "IOPATH" | "COND" | "CONDELSE" => {
                            let mut cond = None;
                            if kw == "COND" || kw == "CONDELSE" {
                                if kw == "COND" {
                                    cond = Some(self.read_iopath_condition()?);
                                }
                                self.expect_char('(')?;
                                if self.read_token() != "IOPATH" {
                                    return Err(format!(
                                        "SDF: expected IOPATH at pos {}",
                                        self.pos
                                    ));
                                }
                            }
                            let mut input = self.parse_timing_port()?;
                            input.cond = cond;
                            let text = &self.input[start..self.pos];
                            let input = shared(&mut self.inputs, text, input);
                            let output = self.read_shared_path();
                            let values = self.parse_delay_list()?;
                            if kw != "IOPATH" {
                                self.expect_char(')')?;
                            }
                            cell.delays.push(SdfDelay::IoPath {
                                input,
                                output,
                                values,
                                increment,
                                ifnone: kw == "CONDELSE",
                            });
                        }
                        "INTERCONNECT" => {
                            let source = self.read_shared_path();
                            let dest = self.read_path().into();
                            let values = self.parse_delay_list()?;
                            cell.delays.push(SdfDelay::Interconnect {
                                source,
                                dest,
                                values,
                                increment,
                            });
                        }
                        // §32.4.4: an interconnect delay to the load port from
                        // every source on its net.
                        "PORT" | "NETDELAY" => {
                            let dest = self.read_path().into();
                            let values = self.parse_delay_list()?;
                            cell.delays.push(SdfDelay::Interconnect {
                                source: "".into(),
                                dest,
                                values,
                                increment,
                            });
                        }
                        // §32.4.1, Table 32-1: `(DEVICE port values)` delays
                        // every path into that output, from any input.
                        // §30.7.3, Table 32-1: the pulse limits of a path,
                        // or of every path of the cell when it names none.
                        "PATHPULSE" | "PATHPULSEPERCENT" => {
                            self.skip_ws();
                            let (mut input, mut output): (Arc<str>, Arc<str>) = ("".into(), "".into());
                            if self.peek() != Some('(') {
                                input = self.read_shared_path();
                                self.skip_ws();
                                if self.peek() != Some('(') {
                                    output = self.read_shared_path();
                                }
                            }
                            let values = self.parse_delay_list()?;
                            if values.len() > 2 || output.is_empty() != input.is_empty() {
                                return Err(format!(
                                    "SDF: {kw} takes an optional input and output and one or two values"
                                ));
                            }
                            cell.delays.push(SdfDelay::PathPulse {
                                input,
                                output,
                                values,
                                percent: kw == "PATHPULSEPERCENT",
                            });
                        }
                        "DEVICE" => {
                            self.skip_ws();
                            if self.peek() == Some('(') {
                                cell.skipped.push(kw);
                                self.skip_to_close_paren();
                            } else {
                                let output = self.read_shared_path();
                                let values = self.parse_delay_list()?;
                                cell.delays.push(SdfDelay::IoPath {
                                    input: Arc::new(SdfTimingPort {
                                        port: String::new(),
                                        edge: None,
                                        cond: None,
                                    }),
                                    output,
                                    values,
                                    increment,
                                    ifnone: false,
                                });
                            }
                        }
                        _ => {
                            cell.skipped.push(kw);
                            self.skip_to_close_paren();
                        }
                    }
                }
                None => return Ok(()),
                _ => {
                    self.pos += 1;
                }
            }
        }
    }

    /// Read an SDF hierarchical path or identifier, unescaping backslash
    /// escapes (IEEE 1497) and normalizing unescaped hierarchy dividers to `.`.
    fn read_path(&mut self) -> String {
        let token = self.read_token();
        if self.divider == '.' && !token.contains('\\') {
            return token;
        }
        let mut escaped = false;
        token
            .chars()
            .filter_map(|c| {
                if escaped {
                    escaped = false;
                    Some(c)
                } else if c == '\\' {
                    escaped = true;
                    None
                } else {
                    Some(if c == self.divider { '.' } else { c })
                }
            })
            .collect()
    }

    /// A path that other entries are likely to name too.
    fn read_shared_path(&mut self) -> Arc<str> {
        self.skip_ws();
        let start = self.pos;
        let path = self.read_path();
        let text = &self.input[start..self.pos];
        shared(&mut self.names, text, path)
    }

    fn read_iopath_condition(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.peek() == Some('"') {
            self.read_quoted_string()?;
            self.skip_ws();
        }
        let start = self.pos;
        while let Some(c) = self.peek() {
            if c == '(' {
                let save = self.pos;
                self.pos += 1;
                if self.read_token() == "IOPATH" {
                    self.pos = save;
                    return Ok(self.input[start..save].trim().to_owned());
                }
                self.pos = save + 1;
                self.skip_to_close_paren();
            } else if c == ')' {
                break;
            } else {
                self.pos += c.len_utf8();
            }
        }
        Err(format!("SDF: COND without IOPATH at pos {start}"))
    }

    fn parse_delay_list(&mut self) -> Result<Arc<Vec<DelayTriple>>, String> {
        let mut values = Vec::new();
        self.skip_ws();
        let start = self.pos;
        while self.peek().is_some_and(|c| c != ')') {
            let start = self.pos;
            // IEEE 1497 §5 retain_def: `(RETAIN rvalue_list)` may precede the
            // delay values of an IOPATH. It has no Verilog counterpart, so it
            // is skipped, and the delays that follow are annotated.
            if self.peek() == Some('(') && self.retain_group_follows() {
                self.pos += 1;
                self.read_token();
                self.skip_to_close_paren();
                self.skip_ws();
                continue;
            }
            values.push(self.parse_delay_value()?);
            if self.pos == start {
                return Err(format!("SDF: expected delay at pos {start}"));
            }
            self.skip_ws();
        }
        let text = &self.input[start..self.pos];
        self.expect_char(')')?;
        if !matches!(values.len(), 1 | 2 | 3 | 6 | 12) {
            return Err(format!(
                "SDF: invalid delay list of {} values",
                values.len()
            ));
        }
        values.shrink_to_fit();
        Ok(shared(&mut self.delay_lists, text, values))
    }

    /// `(TIMINGCHECK tchk ...)`: each check's ports and values; trailing
    /// SCOND/CCOND and unknown checks are skipped.
    fn parse_timingcheck_section(&mut self, cell: &mut SdfCell) -> Result<(), String> {
        loop {
            self.skip_ws();
            match self.peek() {
                Some(')') => {
                    self.pos += 1;
                    return Ok(());
                }
                Some('(') => {
                    self.pos += 1;
                    let (kind, n_ports, n_values) = match self
                        .read_token()
                        .to_ascii_uppercase()
                        .as_str()
                    {
                        "SETUP" => ("SETUP", 2, 1),
                        "HOLD" => ("HOLD", 2, 1),
                        "RECOVERY" => ("RECOVERY", 2, 1),
                        "REMOVAL" => ("REMOVAL", 2, 1),
                        "SKEW" => ("SKEW", 2, 1),
                        "SETUPHOLD" => ("SETUPHOLD", 2, 2),
                        "RECREM" => ("RECREM", 2, 2),
                        "NOCHANGE" => ("NOCHANGE", 2, 2),
                        "WIDTH" => ("WIDTH", 1, 1),
                        "PERIOD" => ("PERIOD", 1, 1),
                        _ => {
                            self.skip_to_close_paren();
                            continue;
                        }
                    };
                    let ports_start = self.pos;
                    let mut ports = Vec::with_capacity(n_ports);
                    for _ in 0..n_ports {
                        ports.push(self.parse_timing_port()?);
                    }
                    let start = self.pos;
                    let mut values = Vec::with_capacity(n_values);
                    for _ in 0..n_values {
                        self.skip_ws();
                        values.push(if self.input[self.pos..].starts_with("()") {
                            self.pos += 2;
                            None
                        } else {
                            Some(self.parse_delay_value()?)
                        });
                    }
                    let end = self.pos;
                    let text = &self.input[start..end];
                    let values = shared(&mut self.check_limits, text, values);
                    // An SCOND or CCOND after the limits is part of the ports.
                    self.timing_check_conditions(&mut ports);
                    let conditioned = self.input[end..self.pos].contains('(');
                    let ports_end = if conditioned { self.pos } else { start };
                    let text = &self.input[ports_start..ports_end];
                    let ports = shared(&mut self.check_ports, text, ports);
                    self.skip_to_close_paren();
                    cell.delays.push(SdfDelay::TimingCheck {
                        kind,
                        ports,
                        values,
                    });
                }
                None => return Ok(()),
                _ => {
                    self.pos += 1;
                }
            }
        }
    }

    /// `port`, `(edge port)` or `(COND [name] expr port_spec)`.
    /// IEEE 1497 `scond` and `ccond`: `(SCOND [qstring] cond)` conditions
    /// the stamp event of a two-port check, the data port written first,
    /// and `(CCOND ...)` its check event, the reference port; they match the
    /// conditions of the timing check's terminals as a `COND` on that port
    /// does (§32.4.2). A port's own `COND` is kept.
    fn timing_check_conditions(&mut self, ports: &mut [SdfTimingPort]) {
        loop {
            self.skip_ws();
            let rest = &self.input[self.pos..];
            let Some(body) = rest.strip_prefix('(') else {
                return;
            };
            let kw: String = body
                .trim_start()
                .chars()
                .take_while(|c| c.is_ascii_alphabetic())
                .collect();
            let slot = if kw.eq_ignore_ascii_case("SCOND") {
                0
            } else if kw.eq_ignore_ascii_case("CCOND") {
                1
            } else {
                return;
            };
            self.pos += 1;
            self.read_token();
            let start = self.pos;
            self.skip_to_close_paren();
            let cond = self.input[start..self.pos - 1].trim();
            let cond = match cond.strip_prefix('"').and_then(|c| c.split_once('"')) {
                Some((_, rest)) => rest.trim(),
                None => cond,
            };
            if ports.len() == 2
                && let Some(port) = ports.get_mut(slot)
                && port.cond.is_none()
            {
                port.cond = Some(cond.to_string());
            }
        }
    }

    fn parse_timing_port(&mut self) -> Result<SdfTimingPort, String> {
        self.skip_ws();
        if self.peek() != Some('(') {
            return Ok(SdfTimingPort {
                port: self.read_path(),
                edge: None,
                cond: None,
            });
        }
        let open = self.pos;
        self.pos += 1;
        let kw = self.read_token();
        if kw.eq_ignore_ascii_case("COND") {
            // Balanced body; the port spec is its last element.
            let start = self.pos;
            self.skip_to_close_paren();
            let body = self.input[start..self.pos - 1].trim();
            let (cond, spec) = match body.strip_suffix(')') {
                Some(inner) => {
                    let mut depth = 0i32;
                    let mut at = None;
                    for (i, c) in inner.char_indices().rev() {
                        match c {
                            ')' => depth += 1,
                            '(' if depth == 0 => {
                                at = Some(i);
                                break;
                            }
                            '(' => depth -= 1,
                            _ => {}
                        }
                    }
                    let at = at.ok_or_else(|| format!("SDF: bad COND at pos {}", open))?;
                    (&body[..at], &body[at..])
                }
                None => match body.rfind(char::is_whitespace) {
                    Some(i) => (&body[..i], &body[i + 1..]),
                    None => return Err(format!("SDF: bad COND at pos {}", open)),
                },
            };
            let mut sub = SdfParser::new(spec);
            sub.divider = self.divider;
            let mut p = sub.parse_timing_port()?;
            let cond = cond.trim();
            // An optional QSTRING name precedes the condition.
            let cond = match cond.strip_prefix('"').and_then(|c| c.split_once('"')) {
                Some((_, rest)) => rest.trim(),
                None => cond,
            };
            p.cond = Some(cond.to_string());
            return Ok(p);
        }
        let port = self.read_path();
        self.expect_char(')')?;
        Ok(SdfTimingPort {
            port,
            edge: Some(kw.to_ascii_lowercase()),
            cond: None,
        })
    }

    /// Parse a delay value: either (min:typ:max) or (value)
    fn parse_delay_value(&mut self) -> Result<DelayTriple, String> {
        self.skip_ws();
        if self.peek() != Some('(') {
            // Bare number
            let v = self.read_number();
            return Ok(DelayTriple::single(v));
        }
        self.pos += 1; // skip (
        self.skip_ws();

        let read_part = |p: &mut Self| {
            p.skip_ws();
            (!matches!(p.peek(), Some(':' | ')') | None)).then(|| p.read_number())
        };
        let first = read_part(self);
        self.skip_ws();
        if self.peek() == Some(':') {
            self.pos += 1;
            let typ = read_part(self);
            self.expect_char(':')?;
            let max = read_part(self);
            self.expect_char(')')?;
            Ok(DelayTriple {
                min: first,
                typ,
                max,
            })
        } else if self.peek() == Some(')') {
            self.pos += 1;
            Ok(DelayTriple {
                min: first,
                typ: first,
                max: first,
            })
        } else {
            Err(format!(
                "SDF: unexpected char in delay value at pos {}",
                self.pos
            ))
        }
    }
}

// ═══════════════════════════════════════════════════════════════════
// Annotation: convert SDF delays into simulation-ready form
// ═══════════════════════════════════════════════════════════════════

/// Annotate an elaborated design with SDF delays.
/// `sim_timescale` is the simulation timescale in seconds (e.g., 1e-9 for 1ns).
/// `delay_select` chooses min/typ/max from the SDF triples.
pub fn annotate_sdf(sdf: &SdfFile, sim_timescale: f64, delay_select: DelaySelect) -> SdfAnnotation {
    let mut annotation = SdfAnnotation::new();
    let scale = sdf.timescale / sim_timescale;

    let ticks = |values: &[DelayTriple]| {
        values
            .iter()
            .map(|v| delay_select.pick(v).map(|n| (n * scale).round() as i64))
            .collect::<Vec<_>>()
    };
    let name = |scope: &str, terminal: &str| {
        if scope.is_empty() {
            terminal.to_owned()
        } else {
            format!("{scope}.{terminal}")
        }
    };
    for cell in &sdf.cells {
        for delay in &cell.delays {
            match delay {
                SdfDelay::IoPath {
                    input,
                    output,
                    values,
                    increment,
                    ifnone,
                } => {
                    let dst = name(&cell.instance, output);
                    let mut input = SdfTimingPort::clone(input);
                    // An empty input (DEVICE) stands for every input.
                    if !input.port.is_empty() {
                        input.port = name(&cell.instance, &input.port);
                    }
                    annotation
                        .pin_delays
                        .entry(dst)
                        .or_default()
                        .push(PinDelay {
                            input,
                            values: ticks(values),
                            increment: *increment,
                            ifnone: *ifnone,
                        });
                }
                SdfDelay::Interconnect {
                    source,
                    dest,
                    values,
                    increment,
                } => {
                    let dst = name(&cell.instance, dest);
                    let input = SdfTimingPort {
                        // An empty source (PORT, NETDELAY) stands for every source.
                        port: if source.is_empty() {
                            String::new()
                        } else {
                            name(&cell.instance, source)
                        },
                        edge: None,
                        cond: None,
                    };
                    annotation
                        .interconnect_delays
                        .entry(dst)
                        .or_default()
                        .push(PinDelay {
                            input,
                            values: ticks(values),
                            increment: *increment,
                            ifnone: false,
                        });
                }
                SdfDelay::PathPulse { .. } => annotation
                    .pulse_limits
                    .extend(pulse_limit(cell, delay, scale, delay_select)),
                SdfDelay::TimingCheck {
                    kind,
                    ports,
                    values,
                } => {
                    annotation.timing_limits.push(SdfTimingLimit {
                        cell_type: cell.cell_type.clone(),
                        instance: cell.instance.clone(),
                        kind: kind.to_string(),
                        ports: ports.to_vec(),
                        limits: values
                            .iter()
                            .map(|v| {
                                v.and_then(|t| delay_select.pick(&t))
                                    .map(|n| (n * scale).round() as i64)
                            })
                            .collect(),
                    });
                }
            }
        }
    }

    for table in [&annotation.pin_delays, &annotation.interconnect_delays] {
        for (net, paths) in table {
            if let Some(value) = paths.iter().flat_map(|p| p.values.iter().flatten()).max() {
                let old = annotation.signal_delays.entry(net.clone()).or_default();
                *old = (*old).max((*value).max(0) as u64);
            }
        }
    }
    annotation
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_sdf() {
        let sdf_content = r#"
(DELAYFILE
  (SDFVERSION "4.0")
  (DESIGN "test")
  (TIMESCALE 1ns)
  (CELL
    (CELLTYPE "INV")
    (INSTANCE u1)
    (DELAY
      (ABSOLUTE
        (IOPATH A Y (0.05:0.1:0.15) (0.04:0.08:0.12))
      )
    )
  )
)
"#;
        let sdf = parse_sdf(sdf_content).unwrap();
        assert_eq!(sdf.version, "4.0");
        assert_eq!(sdf.design, "test");
        assert_eq!(sdf.cells.len(), 1);
        assert_eq!(sdf.cells[0].cell_type, "INV");
        assert_eq!(sdf.cells[0].instance, "u1");
        assert_eq!(sdf.cells[0].delays.len(), 1);
        if let SdfDelay::IoPath {
            input,
            output,
            values,
            ..
        } = &sdf.cells[0].delays[0]
        {
            assert_eq!(input.port, "A");
            assert_eq!(&**output, "Y");
            assert!((values[0].typ.unwrap() - 0.1).abs() < 1e-9);
            assert!((values[1].typ.unwrap() - 0.08).abs() < 1e-9);
        } else {
            panic!("expected IoPath");
        }
    }

    #[test]
    fn test_annotate_typ() {
        let sdf_content = r#"
(DELAYFILE
  (SDFVERSION "4.0")
  (TIMESCALE 1ns)
  (CELL
    (CELLTYPE "BUF")
    (INSTANCE top.buf1)
    (DELAY
      (ABSOLUTE
        (IOPATH A X (0.1:0.2:0.3) (0.15:0.25:0.35))
      )
    )
  )
)
"#;
        let sdf = parse_sdf(sdf_content).unwrap();
        let ann = annotate_sdf(&sdf, 1e-9, DelaySelect::Typ);
        // 0.25ns max(rise=0.2, fall=0.25) in 1ns timescale → rounds to 0 ticks
        assert_eq!(ann.get_delay("top.buf1.X"), 0);
        // With ps timescale (1e-12), 0.25ns = 250ps = 250 ticks
        let ann_ps = annotate_sdf(&sdf, 1e-12, DelaySelect::Typ);
        assert_eq!(ann_ps.get_delay("top.buf1.X"), 250);
    }

    #[test]
    fn test_timingcheck_entries() {
        let sdf_content = r#"
(DELAYFILE
  (TIMESCALE 1ns)
  (CELL
    (CELLTYPE "DFF")
    (INSTANCE top.u1)
    (TIMINGCHECK
      (SETUPHOLD D (posedge CK) (0.3:0.4:0.5) (-0.1))
      (HOLD (COND SE==0 D) (posedge CK) ())
      (WIDTH (negedge CK) (1.2))
      (BIDIRECTSKEW A B (1) (1))
    )
  )
)
"#;
        let sdf = parse_sdf(sdf_content).unwrap();
        assert_eq!(sdf.cells[0].delays.len(), 3);
        let ann = annotate_sdf(&sdf, 1e-12, DelaySelect::Typ);
        let l = &ann.timing_limits;
        assert_eq!(l.len(), 3);
        assert_eq!(
            (l[0].kind.as_str(), l[0].instance.as_str()),
            ("SETUPHOLD", "top.u1")
        );
        assert_eq!(
            l[0].ports[0],
            SdfTimingPort {
                port: "D".into(),
                edge: None,
                cond: None
            }
        );
        assert_eq!(l[0].ports[1].edge.as_deref(), Some("posedge"));
        assert_eq!(l[0].limits, vec![Some(400), Some(-100)]);
        assert_eq!(l[1].ports[0].cond.as_deref(), Some("SE==0"));
        assert_eq!(l[1].ports[0].port, "D");
        assert_eq!(l[1].limits, vec![None]);
        assert_eq!(l[2].ports[0].edge.as_deref(), Some("negedge"));
        assert_eq!(l[2].limits, vec![Some(1200)]);
    }

    /// IEEE 1497 (core#330): backslash escapes in INSTANCE and INTERCONNECT
    /// paths must be unescaped under `(DIVIDER .)` just as under `(DIVIDER /)`.
    #[test]
    fn test_dot_divider_unescapes_backslashes() {
        let sdf_content = r#"
(DELAYFILE
  (SDFVERSION "3.0")
  (DESIGN "dut")
  (DIVIDER .)
  (TIMESCALE 1ns)
  (CELL
    (CELLTYPE "buf1")
    (INSTANCE g\.u\[0\]\.b)
    (DELAY
      (ABSOLUTE
        (IOPATH A X (3:3:3) (3:3:3))
        (INTERCONNECT u1.X g\.u\[0\]\.b.A (1:1:1) (1:1:1))
      )
    )
  )
)
"#;
        let sdf = parse_sdf(sdf_content).unwrap();
        assert_eq!(sdf.cells[0].instance, "g.u[0].b");
        match &sdf.cells[0].delays[1] {
            SdfDelay::Interconnect { source, dest, .. } => {
                assert_eq!(&**source, "u1.X");
                assert_eq!(&**dest, "g.u[0].b.A");
            }
            other => panic!("expected Interconnect, got {other:?}"),
        }
        let ann = annotate_sdf(&sdf, 1e-9, DelaySelect::Typ);
        assert_eq!(ann.get_delay("g.u[0].b.X"), 3);
    }

    /// IEEE 1800-2023 §32.4.4 (Table 32-3), §32.4.1 (Table 32-1): `PORT` and
    /// `NETDELAY` are interconnect delays to a load from every source, and
    /// `DEVICE port` delays every path into the output. They were skipped.
    #[test]
    fn test_port_netdelay_and_device_are_annotated() {
        let sdf_content = r#"
(DELAYFILE (SDFVERSION "4.0") (DESIGN "t") (TIMESCALE 1ns)
  (CELL (CELLTYPE "buf1") (INSTANCE u1)
    (DELAY (ABSOLUTE
      (PORT a (4:4:4))
      (NETDELAY b (2:2:2))
      (DEVICE y (3:3:3))
      (DEVICE (5:5:5))
    ))
  )
)
"#;
        let sdf = parse_sdf(sdf_content).unwrap();
        let cell = &sdf.cells[0];
        assert_eq!(cell.delays.len(), 3, "{:?}", cell.delays);
        assert_eq!(cell.skipped, ["DEVICE"]);
        let ann = annotate_sdf(&sdf, 1e-9, DelaySelect::Typ);
        for (load, delay) in [("u1.a", 4), ("u1.b", 2)] {
            let arcs = &ann.interconnect_delays[load];
            assert_eq!(arcs.len(), 1);
            assert_eq!(arcs[0].input.port, "", "every source");
            assert_eq!(ann.get_delay(load), delay);
        }
        let arcs = &ann.pin_delays["u1.y"];
        assert_eq!(arcs[0].input.port, "", "every input");
        assert_eq!(ann.get_delay("u1.y"), 3);
    }

    /// §30.7.3, Table 32-1: PATHPULSE and PATHPULSEPERCENT annotate the
    /// pulse limits of a path, or of every path of the cell. They were
    /// skipped.
    #[test]
    fn pathpulse_entries_give_pulse_limits() {
        let sdf_content = r#"
(DELAYFILE (SDFVERSION "3.0") (DESIGN "t") (TIMESCALE 1ns)
  (CELL (CELLTYPE "buf5") (INSTANCE u1)
    (DELAY (ABSOLUTE
      (IOPATH a y (5) (5))
      (PATHPULSE a y (1) (2))
      (PATHPULSE (3))
      (PATHPULSEPERCENT a y (20) (40))
    ))
  )
)
"#;
        let sdf = parse_sdf(sdf_content).unwrap();
        assert!(sdf.cells[0].skipped.is_empty());
        let ann = annotate_sdf(&sdf, 1e-10, DelaySelect::Typ);
        let got: Vec<_> = ann
            .pulse_limits
            .iter()
            .map(|p| (p.input.as_str(), p.output.as_str(), p.limits, p.percent))
            .collect();
        assert_eq!(
            got,
            [
                ("u1.a", "u1.y", [Some(10.0), Some(20.0)], false),
                ("", "", [Some(30.0), Some(30.0)], false),
                ("u1.a", "u1.y", [Some(20.0), Some(40.0)], true),
            ]
        );
        assert!(parse_sdf(
            "(DELAYFILE (CELL (CELLTYPE \"c\") (INSTANCE u) (DELAY (ABSOLUTE (PATHPULSE a (1))))))"
        )
        .is_err());
    }

    /// IEEE 1497 `scond`/`ccond`: the stamp (data) and check (reference)
    /// conditions of a two-port check. They were skipped.
    #[test]
    fn scond_and_ccond_condition_the_ports() {
        let sdf = parse_sdf(
            r#"(DELAYFILE (TIMESCALE 1ns)
 (CELL (CELLTYPE "ffc") (INSTANCE u1)
  (TIMINGCHECK
   (SETUPHOLD d (posedge clk) (5) (1) (SCOND en))
   (SETUPHOLD d (posedge clk) (5) (1) (CCOND "c" !en))
   (SETUPHOLD (COND m d) (posedge clk) (5) (1) (SCOND en) (CCOND k)))))"#,
        )
        .unwrap();
        let conds: Vec<_> = sdf.cells[0]
            .delays
            .iter()
            .map(|d| match d {
                SdfDelay::TimingCheck { ports, .. } => {
                    (ports[0].cond.clone(), ports[1].cond.clone())
                }
                _ => panic!("{d:?}"),
            })
            .collect();
        let s = |c: &str| Some(c.to_string());
        assert_eq!(
            conds,
            [(s("en"), None), (None, s("!en")), (s("m"), s("k"))]
        );
    }
}
