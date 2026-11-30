//! Opt-in, streaming memory diagnostics. Records describe active work, not
//! allocator ownership: RSS includes the entire process and retained pages.
//!
//! Set `XEZIM_OOM_TRACE_REDACT=1` to replace all source paths, line numbers,
//! definition names, and instance hierarchy paths with opaque per-session
//! ordinal aliases (`file#N`, `def#N`, `inst#N(d=D,g=G)`) so traces from
//! proprietary designs can be shared safely without leaking identifiers or
//! directory layouts.
//!
//! Set `XEZIM_OOM_TRACE_REDACT=2` to also round every count to two
//! significant digits (389,061 signals become 390,000), so that a trace
//! shows a design's scale but not its exact size. Memory and time fields
//! stay exact.
//!
//! Set `XEZIM_OOM_TRACE_MIN_DELTA_KIB=<N>` to suppress high-frequency
//! per-instance records unless resident memory changed by at least `N` KiB
//! since the previous emitted record (phase boundaries and 1 s samples are
//! always emitted, and live context/counts stay updated for the sampler).
//!
//! Besides the per-step records, a session writes:
//! - `environment` (once, at start): machine memory and the memory limit and
//!   usage of the job's control group, which is what an out-of-memory kill is
//!   measured against;
//! - `include file access` (at finish, cumulative for the process): `include
//!   directives, path probes, header reads and the time they took;
//! - `bind.single_pass`, or `bind.discovery_pass` then `bind.rebuild`:
//!   whether bind directives forced a second elaboration of the design, with
//!   counts of the constructs that did;
//! - `error` (on failure): the failing step, with the message reduced to its
//!   class when redacting;
//! - `phase_summary` and `definition_summary` (at finish or failure): for each
//!   phase and for the definitions that grew memory most, the number of
//!   scopes entered, the time, and what the scope itself, excluding nested
//!   scopes, left allocated, released and allocated in all. These are small
//!   enough to share whole.
//! - `note` records: facts about the work in progress, such as what an
//!   identifier reported as undeclared is known as elsewhere.
//!
//! Memory is counted by the process's own allocator wrapper
//! ([`crate::alloc_trace`]): every record carries `heap_kib` (bytes allocated
//! and not freed), `heap_peak_kib`, and the running `alloc_kib` and `allocs`.
//! These are exact and cost no system call; `rss_kib` is still read for the
//! records that are written, and shows what the allocator keeps on top.
//!
//! Set `XEZIM_OOM_TRACE_SITES=1` (or a sampling distance in KiB) to also
//! sample which code holds the heap. `heap_profile`, `heap_function` and
//! `heap_stack` records are then written at the end of each expansion pass,
//! at the end of elaboration, at each clearly higher heap peak, and at
//! finish or failure. Their `frames` are names of this program's functions.

use crate::hasher::HashMap;
use std::cell::RefCell;
use std::fs::OpenOptions;
use std::io::Write;
use std::sync::{Arc, Mutex, mpsc};
use std::time::{Duration, Instant};

thread_local! {
    static ACTIVE: RefCell<Option<Arc<Trace>>> = const { RefCell::new(None) };
}

#[derive(Clone, Default, serde::Serialize)]
struct Context {
    phase: String,
    source: String,
    definition: String,
    instance: String,
}

/// Per-session sequential redactor. Maps distinct file paths and definition
/// names to order-of-first-appearance ordinals (never hashes of proprietary
/// strings) and summarizes instance paths in O(1) memory without retaining any
/// per-instance strings.
#[derive(Default)]
struct Redactor {
    files: HashMap<String, usize>,
    defs: HashMap<String, usize>,
    next_instance: u64,
}

impl Redactor {
    fn strip_location_suffix(raw: &str) -> &str {
        let mut s = raw;
        for _ in 0..2 {
            if let Some((head, tail)) = s.rsplit_once(':')
                && !tail.is_empty()
                && tail.bytes().all(|b| b.is_ascii_digit())
            {
                s = head;
            } else {
                break;
            }
        }
        s
    }

    fn source(&mut self, raw: &str) -> String {
        if raw.is_empty() {
            return String::new();
        }
        let base = Self::strip_location_suffix(raw);
        let next = self.files.len() + 1;
        let id = match self.files.get(base) {
            Some(&id) => id,
            None => {
                self.files.insert(base.to_string(), next);
                next
            }
        };
        format!("file#{id}")
    }

    fn definition(&mut self, raw: &str) -> String {
        if raw.is_empty() {
            return String::new();
        }
        let next = self.defs.len() + 1;
        let id = match self.defs.get(raw) {
            Some(&id) => id,
            None => {
                self.defs.insert(raw.to_string(), next);
                next
            }
        };
        format!("def#{id}")
    }

    fn instance(&mut self, raw: &str) -> String {
        if raw.is_empty() {
            return String::new();
        }
        self.next_instance += 1;
        let depth = raw.bytes().filter(|&b| b == b'.').count() + 1;
        let indexed = raw.bytes().filter(|&b| b == b'[').count();
        format!("inst#{}(d={},g={})", self.next_instance, depth, indexed)
    }
}

/// One open scope, for the exclusive time and memory of the summaries.
struct Frame {
    phase: String,
    definition: String,
    entered_us: u128,
    entered_rss: Option<u64>,
    nested_us: u128,
    nested_rss: i128,
    entered_heap: Option<crate::alloc_trace::Counters>,
    /// Live bytes, allocated bytes and allocation calls of nested scopes.
    nested_heap: (i64, u64, u64),
}

#[derive(Default, Clone, Copy)]
struct Stat {
    scopes: usize,
    self_us: u128,
    grow_kib: u64,
    shrink_kib: u64,
    /// From the allocator's own counters, in bytes: what the scopes left
    /// allocated, what they released, and how much they allocated in all.
    counted: bool,
    heap_grow: u64,
    heap_shrink: u64,
    alloc_bytes: u64,
    alloc_calls: u64,
}

impl Stat {
    fn add(&mut self, self_us: u128, self_rss: i128) {
        self.scopes += 1;
        self.self_us += self_us;
        if self_rss >= 0 {
            self.grow_kib += self_rss as u64;
        } else {
            self.shrink_kib += (-self_rss) as u64;
        }
    }

    fn add_heap(&mut self, live: i64, alloc_bytes: u64, alloc_calls: u64) {
        self.counted = true;
        if live >= 0 {
            self.heap_grow += live as u64;
        } else {
            self.heap_shrink += live.unsigned_abs();
        }
        self.alloc_bytes += alloc_bytes;
        self.alloc_calls += alloc_calls;
    }

    /// What ranks a scope: heap bytes left allocated when counted, else
    /// resident growth.
    fn weight(&self) -> u64 {
        if self.counted {
            self.heap_grow / 1024
        } else {
            self.grow_kib
        }
    }

    fn counts(&self) -> Vec<(&'static str, usize)> {
        let mut counts = vec![
            ("scopes", self.scopes),
            ("self_ms", (self.self_us / 1000) as usize),
        ];
        if self.counted {
            counts.extend([
                ("self_heap_grow_kib", (self.heap_grow / 1024) as usize),
                ("self_heap_shrink_kib", (self.heap_shrink / 1024) as usize),
                ("self_alloc_kib", (self.alloc_bytes / 1024) as usize),
                ("self_allocs", self.alloc_calls as usize),
            ]);
        } else {
            counts.extend([
                ("self_grow_kib", self.grow_kib as usize),
                ("self_shrink_kib", self.shrink_kib as usize),
            ]);
        }
        counts
    }
}

/// Definitions listed in the finish summary, largest growth first.
const SUMMARY_DEFINITIONS: usize = 40;

struct State {
    sink: Box<dyn Write + Send>,
    buffer: Vec<u8>,
    context: Context,
    counts: Vec<(&'static str, usize)>,
    sequence: u64,
    previous_rss: Option<u64>,
    last_emitted_rss: Option<u64>,
    redactor: Option<Redactor>,
    min_delta_kib: u64,
    failed: bool,
    last_rss: Option<u64>,
    last_emitted_heap: Option<i64>,
    /// Function names of the heap-profile record being written.
    frames_out: Vec<String>,
    /// Live heap at the last peak profile, to write the next one at a
    /// clearly higher peak only.
    profiled_peak_kib: i64,
    /// The summaries were written (on failure); finish does not repeat them.
    summarized: bool,
    /// The context of the first scope left since the last scope entry or
    /// checkpoint: where the work was when an error began to unwind.
    unwind_origin: Option<Context>,
    frames: Vec<Frame>,
    phase_stats: HashMap<String, Stat>,
    definition_stats: HashMap<String, Stat>,
}

struct Trace {
    start: Instant,
    redacted: bool,
    /// `XEZIM_OOM_TRACE_REDACT=2`: design counts are rounded too.
    rounded: bool,
    state: Mutex<State>,
}

#[derive(serde::Serialize)]
struct Record<'a> {
    event: &'a str,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    redacted: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    rounded: bool,
    pid: u32,
    sequence: u64,
    elapsed_ms: u128,
    #[serde(flatten)]
    context: &'a Context,
    rss_kib: Option<u64>,
    peak_rss_kib: Option<u64>,
    delta_rss_kib: Option<i128>,
    /// Bytes the process has allocated and not freed, counted by its own
    /// allocator wrapper (`alloc_trace`); exact, unlike resident memory.
    #[serde(skip_serializing_if = "Option::is_none")]
    heap_kib: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    heap_peak_kib: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    delta_heap_kib: Option<i64>,
    /// Bytes and calls ever allocated: the churn behind the live figure.
    #[serde(skip_serializing_if = "Option::is_none")]
    alloc_kib: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    allocs: Option<u64>,
    counts: &'a [(&'static str, usize)],
    /// Function names of a heap-profile record, innermost first.
    #[serde(skip_serializing_if = "<[String]>::is_empty")]
    frames: &'a [String],
}

/// `value` rounded to two significant digits, to the nearest: 389,061 is
/// written as 390,000 and 7 as 7. Hides a design's exact size while keeping
/// every count readable as an order of magnitude and a ratio.
fn two_significant_digits(value: usize) -> usize {
    if value < 100 {
        return value;
    }
    let mut scale = 1usize;
    while value / scale >= 100 {
        scale *= 10;
    }
    let lead = value / scale + usize::from(value % scale >= scale / 2);
    lead.saturating_mul(scale)
}

fn env_flag_enabled(name: &str) -> bool {
    std::env::var_os(name).is_some_and(|v| !v.is_empty() && v != "0")
}

fn env_u64(name: &str) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok())
        .unwrap_or(0)
}

fn is_high_frequency_phase(phase: &str) -> bool {
    matches!(
        phase,
        "inline instance"
            | "prepare instance"
            | "retain instance context"
            | "prepare module body"
            | "instance complete"
    )
}

fn resident_memory() -> (Option<u64>, Option<u64>) {
    // Linux reports KiB directly; do not assume a page size. Unsupported
    // platforms keep the work trace, with null memory fields.
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let field = |key: &str| {
        status.lines().find_map(|line| {
            line.strip_prefix(key)?
                .split_whitespace()
                .next()?
                .parse()
                .ok()
        })
    };
    (field("VmRSS:"), field("VmHWM:"))
}

impl Trace {
    fn record(&self, state: &mut State, event: &str) {
        if state.failed {
            return;
        }
        let heap = crate::alloc_trace::counters();
        let heap_kib = heap.map(|h| h.live_bytes / 1024);
        let frequent = state.min_delta_kib > 0
            && matches!(event, "enter" | "leave" | "checkpoint")
            && is_high_frequency_phase(&state.context.phase);
        // With the allocator's own count there is no need to ask the system
        // for the resident size of a record that will not be written.
        if frequent
            && let (Some(now), Some(last)) = (heap_kib, state.last_emitted_heap)
            && now.abs_diff(last) < state.min_delta_kib
        {
            return;
        }
        let (rss_kib, peak_rss_kib) = resident_memory();
        state.last_rss = rss_kib;
        if frequent
            && heap_kib.is_none()
            && let (Some(now), Some(last)) = (rss_kib, state.last_emitted_rss)
            && now.abs_diff(last) < state.min_delta_kib
        {
            return;
        }
        let delta_heap_kib = heap_kib.zip(state.last_emitted_heap).map(|(now, old)| now - old);
        state.last_emitted_heap = heap_kib;
        let delta_rss_kib = rss_kib
            .zip(state.previous_rss)
            .map(|(now, old)| i128::from(now) - i128::from(old));
        state.previous_rss = rss_kib;
        state.last_emitted_rss = rss_kib;
        state.sequence += 1;
        let rounded_counts: Vec<(&'static str, usize)>;
        let counts: &[(&'static str, usize)] = if self.rounded {
            rounded_counts = state
                .counts
                .iter()
                .map(|&(name, value)| (name, two_significant_digits(value)))
                .collect();
            &rounded_counts
        } else {
            &state.counts
        };
        let record = Record {
            event,
            redacted: self.redacted,
            rounded: self.rounded,
            pid: std::process::id(),
            sequence: state.sequence,
            elapsed_ms: self.start.elapsed().as_millis(),
            context: &state.context,
            rss_kib,
            peak_rss_kib,
            delta_rss_kib,
            heap_kib,
            heap_peak_kib: heap.map(|h| h.peak_bytes / 1024),
            delta_heap_kib,
            alloc_kib: heap.map(|h| h.alloc_bytes / 1024),
            allocs: heap.map(|h| h.alloc_calls),
            counts,
            frames: &state.frames_out,
        };
        state.buffer.clear();
        let result = serde_json::to_writer(&mut state.buffer, &record)
            .map_err(std::io::Error::other)
            .and_then(|()| {
                state.buffer.push(b'\n');
                // One append per record keeps concurrent thread sessions'
                // JSON objects together, rather than interleaving fields.
                state.sink.write_all(&state.buffer)
            })
            .and_then(|()| state.sink.flush());
        if let Err(error) = result {
            state.failed = true;
            crate::log_eprintln(&format!(
                "[oom-trace] write failed; tracing disabled: {error}"
            ));
        }
    }
}

impl Trace {
    /// Write the per-phase and per-definition totals gathered from the
    /// scopes. A definition's name is the alias its scopes already used.
    fn summaries(&self, state: &mut State) {
        if std::mem::replace(&mut state.summarized, true) {
            return;
        }
        self.heap_profile(state, "heap at end");
        let saved = std::mem::take(&mut state.context);
        let mut phases: Vec<(String, Stat)> = state.phase_stats.drain().collect();
        phases.sort_by(|a, b| b.1.weight().cmp(&a.1.weight()).then_with(|| a.0.cmp(&b.0)));
        for (phase, stat) in phases {
            state.context = Context {
                phase,
                ..Context::default()
            };
            state.counts.clear();
            state.counts.extend_from_slice(&stat.counts());
            self.record(state, "phase_summary");
        }
        let mut definitions: Vec<(String, Stat)> = state.definition_stats.drain().collect();
        let total = definitions.len();
        definitions.sort_by(|a, b| b.1.weight().cmp(&a.1.weight()).then_with(|| a.0.cmp(&b.0)));
        for (rank, (definition, stat)) in definitions
            .into_iter()
            .take(SUMMARY_DEFINITIONS)
            .enumerate()
        {
            state.context = Context {
                definition,
                ..Context::default()
            };
            state.counts.clear();
            state.counts.push(("rank", rank + 1));
            state.counts.push(("definitions", total));
            state.counts.extend_from_slice(&stat.counts());
            self.record(state, "definition_summary");
        }
        state.context = Context {
            phase: "include file access".into(),
            ..Context::default()
        };
        state.counts.clear();
        state
            .counts
            .extend_from_slice(&crate::sv_parser::preprocessor::include_stats::snapshot());
        self.record(state, "checkpoint");
        state.counts.clear();
        state.context = saved;
    }

    /// Write the sampled live heap by function and by call stack
    /// (`XEZIM_OOM_TRACE_SITES`). `moment` becomes the records' phase.
    fn heap_profile(&self, state: &mut State, moment: &str) {
        let Some(profile) = crate::alloc_trace::profile(HEAP_STACKS, HEAP_FUNCTIONS) else {
            return;
        };
        let saved = std::mem::take(&mut state.context);
        let saved_counts = std::mem::take(&mut state.counts);
        state.context.phase = moment.into();
        state.counts = vec![
            ("sampled_kib", (profile.sampled_bytes / 1024) as usize),
            ("samples", profile.samples as usize),
            ("functions", profile.functions.len()),
            ("stacks", profile.stacks.len()),
        ];
        self.record(state, "heap_profile");
        for (rank, function) in profile.functions.into_iter().enumerate() {
            state.counts = vec![
                ("rank", rank + 1),
                ("inclusive_kib", (function.inclusive_bytes / 1024) as usize),
                ("own_kib", (function.own_bytes / 1024) as usize),
            ];
            state.frames_out = vec![function.name];
            self.record(state, "heap_function");
        }
        for (rank, stack) in profile.stacks.into_iter().enumerate() {
            state.counts = vec![
                ("rank", rank + 1),
                ("kib", (stack.bytes / 1024) as usize),
                ("samples", stack.samples as usize),
            ];
            state.frames_out = stack.frames;
            self.record(state, "heap_stack");
        }
        state.frames_out.clear();
        state.counts = saved_counts;
        state.context = saved;
    }
}

/// Functions and call stacks listed in one heap profile.
const HEAP_FUNCTIONS: usize = 60;
const HEAP_STACKS: usize = 40;
/// A new heap peak is profiled once it is this far above the last profiled
/// one, and at least `HEAP_PEAK_MIN_KIB`.
const HEAP_PEAK_STEP_PERCENT: i64 = 25;
const HEAP_PEAK_MIN_KIB: i64 = 256 << 10;

/// Machine memory and the job's control-group memory limit and usage, in KiB.
/// A limit of 0 means none was found (no control group, or `max`).
fn environment_counts() -> Vec<(&'static str, usize)> {
    let read = |path: &str| std::fs::read_to_string(path).ok();
    let kib = |text: Option<String>| {
        text.and_then(|t| t.trim().parse::<u64>().ok())
            // An unlimited v1 group reports a value near `i64::MAX`.
            .filter(|&bytes| bytes < 1 << 60)
            .map_or(0, |bytes| (bytes / 1024) as usize)
    };
    let meminfo = read("/proc/meminfo").unwrap_or_default();
    let field = |key: &str| {
        meminfo
            .lines()
            .find_map(|line| line.strip_prefix(key)?.split_whitespace().next()?.parse().ok())
            .unwrap_or(0usize)
    };
    // v2: one line `0::/path`. v1: the line whose controller list has `memory`.
    let cgroups = read("/proc/self/cgroup").unwrap_or_default();
    let v2 = cgroups
        .lines()
        .find_map(|line| line.strip_prefix("0::"))
        .map(|path| format!("/sys/fs/cgroup{}", path.trim_end_matches('/')));
    let v1 = cgroups.lines().find_map(|line| {
        let mut parts = line.splitn(3, ':');
        let controllers = parts.nth(1)?;
        let path = parts.next()?;
        controllers
            .split(',')
            .any(|c| c == "memory")
            .then(|| format!("/sys/fs/cgroup/memory{}", path.trim_end_matches('/')))
    });
    let mut limit = 0;
    let mut usage = 0;
    let mut oom_kills = 0;
    if let Some(mut dir) = v2 {
        // The tightest limit may be on an ancestor group.
        usage = kib(read(&format!("{dir}/memory.current")));
        oom_kills = read(&format!("{dir}/memory.events"))
            .and_then(|t| {
                t.lines()
                    .find_map(|l| l.strip_prefix("oom_kill ")?.trim().parse().ok())
            })
            .unwrap_or(0usize);
        loop {
            let here = kib(read(&format!("{dir}/memory.max")));
            if here > 0 && (limit == 0 || here < limit) {
                limit = here;
            }
            match dir.rfind('/') {
                Some(cut) if dir.len() > "/sys/fs/cgroup".len() => dir.truncate(cut),
                _ => break,
            }
        }
    }
    if limit == 0
        && let Some(dir) = v1
    {
        limit = kib(read(&format!("{dir}/memory.limit_in_bytes")));
        usage = kib(read(&format!("{dir}/memory.usage_in_bytes")));
    }
    vec![
        ("mem_total_kib", field("MemTotal:")),
        ("mem_available_kib", field("MemAvailable:")),
        ("cgroup_limit_kib", limit),
        ("cgroup_usage_kib", usage),
        ("cgroup_oom_kills", oom_kills),
    ]
}

/// The class of an error message: the wording before the first quoted name.
/// With redaction on, anything that is not plain words is withheld, since a
/// message can carry a path or an identifier outside quotes.
fn error_class(message: &str, redacted: bool) -> String {
    // A located diagnostic may open with the chain of files that include
    // the one at fault: the line that says `error:` is the message.
    let line = message
        .lines()
        .find(|line| line.contains(": error: "))
        .or_else(|| message.lines().next())
        .unwrap_or_default();
    if !redacted {
        return line.chars().take(300).collect();
    }
    let Some(cut) = line.find(['\'', '"', '`']) else {
        return "unclassified".into();
    };
    let head = line[..cut].rsplit(": ").next().unwrap_or_default().trim();
    if head.is_empty()
        || head.split(' ').count() > 6
        || !head.chars().all(|c| c.is_ascii_alphabetic() || c == ' ')
    {
        return "unclassified".into();
    }
    head.into()
}

/// Record that the pipeline failed, in the phase the error left first. The counts are the
/// last ones a checkpoint published, so they describe the design at failure.
pub fn failure(message: &str) {
    ACTIVE.with(|active| {
        if let Some(trace) = active.borrow().as_ref()
            && let Ok(mut state) = trace.state.lock()
        {
            let class = error_class(message, trace.redacted);
            let saved = state.context.clone();
            if let Some(origin) = state.unwind_origin.take() {
                state.context = origin;
            }
            state.context.phase = format!("{}: {class}", state.context.phase);
            trace.record(&mut state, "error");
            state.context = saved;
            // A failed run often ends the process without unwinding to the
            // session's owner: write the summaries now.
            trace.summaries(&mut state);
        }
    });
}

/// Owns a trace for this thread. Nested pipeline calls reuse the outer trace.
/// Dropping the owner stops and joins its sampler, including on error paths.
pub struct Session {
    owner: Option<(mpsc::Sender<()>, std::thread::JoinHandle<()>)>,
    _thread: std::marker::PhantomData<std::rc::Rc<()>>,
}

/// Start tracing when `XEZIM_OOM_TRACE` is `1` (stderr) or a JSONL file path.
/// File output appends, so repeated library calls do not discard evidence.
/// No environment mutation, background thread or file I/O occurs when off.
pub fn session() -> Session {
    let mut session = Session {
        owner: None,
        _thread: std::marker::PhantomData,
    };
    if enabled() {
        return session;
    }
    let Some(destination) = std::env::var_os("XEZIM_OOM_TRACE") else {
        return session;
    };
    if destination.is_empty() || destination == "0" {
        return session;
    }
    let sink: Box<dyn Write + Send> = if destination == "1" {
        Box::new(std::io::stderr())
    } else {
        match OpenOptions::new()
            .create(true)
            .append(true)
            .open(destination)
        {
            Ok(file) => Box::new(file),
            Err(error) => {
                crate::log_eprintln(&format!(
                    "[oom-trace] cannot open trace; tracing disabled: {error}"
                ));
                return session;
            }
        }
    };
    let redacted = env_flag_enabled("XEZIM_OOM_TRACE_REDACT");
    let rounded = std::env::var("XEZIM_OOM_TRACE_REDACT").is_ok_and(|v| v.trim() == "2");
    crate::alloc_trace::start(env_u64("XEZIM_OOM_TRACE_SITES") as usize);
    let min_delta_kib = env_u64("XEZIM_OOM_TRACE_MIN_DELTA_KIB");
    let trace = Arc::new(Trace {
        start: Instant::now(),
        redacted,
        rounded,
        state: Mutex::new(State {
            sink,
            buffer: Vec::with_capacity(2048),
            context: Context::default(),
            counts: Vec::new(),
            sequence: 0,
            previous_rss: None,
            last_emitted_rss: None,
            redactor: redacted.then(Redactor::default),
            min_delta_kib,
            failed: false,
            last_rss: None,
            last_emitted_heap: None,
            frames_out: Vec::new(),
            profiled_peak_kib: 0,
            summarized: false,
            unwind_origin: None,
            frames: Vec::new(),
            phase_stats: HashMap::default(),
            definition_stats: HashMap::default(),
        }),
    });
    let (stop, receiver) = mpsc::channel();
    let sampler = Arc::clone(&trace);
    let worker = std::thread::Builder::new()
        .name("oom-trace".into())
        .spawn(move || {
            while matches!(
                receiver.recv_timeout(Duration::from_secs(1)),
                Err(mpsc::RecvTimeoutError::Timeout)
            ) {
                if let Ok(mut state) = sampler.state.lock() {
                    sampler.record(&mut state, "sample");
                    // A kill leaves no summary: keep the profile of the
                    // highest heap seen so far in the file.
                    let live = crate::alloc_trace::counters().map_or(0, |h| h.live_bytes / 1024);
                    if live >= HEAP_PEAK_MIN_KIB
                        && live * 100 >= state.profiled_peak_kib * (100 + HEAP_PEAK_STEP_PERCENT)
                    {
                        state.profiled_peak_kib = live;
                        sampler.heap_profile(&mut state, "heap peak");
                    }
                }
            }
        });
    match worker {
        Ok(worker) => {
            if let Ok(mut state) = trace.state.lock() {
                trace.record(&mut state, "start");
                state.context.phase = "environment".into();
                state.counts = environment_counts();
                trace.record(&mut state, "checkpoint");
                state.context.phase.clear();
                state.counts.clear();
            }
            ACTIVE.with(|active| *active.borrow_mut() = Some(trace));
            session.owner = Some((stop, worker));
        }
        Err(error) => crate::log_eprintln(&format!("[oom-trace] cannot start sampler: {error}")),
    }
    session
}

impl Drop for Session {
    fn drop(&mut self) {
        if let Some((stop, worker)) = self.owner.take() {
            let _ = stop.send(());
            let _ = worker.join();
            ACTIVE.with(|active| {
                if let Some(trace) = active.borrow_mut().take()
                    && let Ok(mut state) = trace.state.lock()
                {
                    trace.summaries(&mut state);
                    trace.record(&mut state, "finish");
                }
            });
        }
    }
}

/// Cheap guard for callers that would otherwise build diagnostic strings.
pub fn enabled() -> bool {
    ACTIVE.with(|active| active.borrow().is_some())
}

/// Whether the active trace redacts proprietary source paths, definition names,
/// instance paths, and byte offsets (`XEZIM_OOM_TRACE_REDACT=1`).
pub fn redacted() -> bool {
    ACTIVE.with(|active| active.borrow().as_ref().is_some_and(|t| t.redacted))
}

/// Restore the enclosing work context on all return paths.
pub struct Scope(
    Option<(Arc<Trace>, Context)>,
    std::marker::PhantomData<std::rc::Rc<()>>,
);

/// Enter source work. Only the active context is retained by the sampler;
/// no ASTs, per-instance history or snapshots are kept in memory.
pub fn scope(phase: &str, source: &str, definition: &str, instance: &str) -> Scope {
    let mut scope = Scope(None, std::marker::PhantomData);
    ACTIVE.with(|active| {
        if let Some(trace) = active.borrow().as_ref()
            && let Ok(mut state) = trace.state.lock()
        {
            let next = match &mut state.redactor {
                Some(redactor) => Context {
                    phase: phase.into(),
                    source: redactor.source(source),
                    definition: redactor.definition(definition),
                    instance: redactor.instance(instance),
                },
                None => Context {
                    phase: phase.into(),
                    source: source.into(),
                    definition: definition.into(),
                    instance: instance.into(),
                },
            };
            let definition = if next.definition.is_empty() {
                state
                    .frames
                    .last()
                    .map(|f| f.definition.clone())
                    .unwrap_or_default()
            } else {
                next.definition.clone()
            };
            let previous = std::mem::replace(&mut state.context, next);
            state.unwind_origin = None;
            trace.record(&mut state, "enter");
            let frame = Frame {
                phase: phase.into(),
                definition,
                entered_us: trace.start.elapsed().as_micros(),
                entered_rss: state.last_rss,
                nested_us: 0,
                nested_rss: 0,
                entered_heap: crate::alloc_trace::counters(),
                nested_heap: (0, 0, 0),
            };
            state.frames.push(frame);
            scope.0 = Some((Arc::clone(trace), previous));
        }
    });
    scope
}

impl Drop for Scope {
    fn drop(&mut self) {
        if let Some((trace, previous)) = self.0.take()
            && let Ok(mut state) = trace.state.lock()
        {
            trace.record(&mut state, "leave");
            let left = std::mem::replace(&mut state.context, previous);
            state.unwind_origin.get_or_insert(left);
            if let Some(frame) = state.frames.pop() {
                let us = trace
                    .start
                    .elapsed()
                    .as_micros()
                    .saturating_sub(frame.entered_us);
                let rss = state
                    .last_rss
                    .zip(frame.entered_rss)
                    .map_or(0, |(now, old)| i128::from(now) - i128::from(old));
                let heap = crate::alloc_trace::counters()
                    .zip(frame.entered_heap)
                    .map(|(now, old)| {
                        (
                            now.live_bytes - old.live_bytes,
                            now.alloc_bytes.saturating_sub(old.alloc_bytes),
                            now.alloc_calls.saturating_sub(old.alloc_calls),
                        )
                    });
                if let Some(parent) = state.frames.last_mut() {
                    parent.nested_us += us;
                    parent.nested_rss += rss;
                    if let Some(heap) = heap {
                        parent.nested_heap.0 += heap.0;
                        parent.nested_heap.1 += heap.1;
                        parent.nested_heap.2 += heap.2;
                    }
                }
                let self_us = us.saturating_sub(frame.nested_us);
                let self_rss = rss - frame.nested_rss;
                let self_heap = heap.map(|heap| {
                    (
                        heap.0 - frame.nested_heap.0,
                        heap.1.saturating_sub(frame.nested_heap.1),
                        heap.2.saturating_sub(frame.nested_heap.2),
                    )
                });
                let phase = state.phase_stats.entry(frame.phase).or_default();
                phase.add(self_us, self_rss);
                if let Some(heap) = self_heap {
                    phase.add_heap(heap.0, heap.1, heap.2);
                }
                if !frame.definition.is_empty() {
                    let definition = state.definition_stats.entry(frame.definition).or_default();
                    definition.add(self_us, self_rss);
                    if let Some(heap) = self_heap {
                        definition.add_heap(heap.0, heap.1, heap.2);
                    }
                }
            }
        }
    }
}

/// Mark a completed pipeline phase and replace the latest table counts.
/// Counts are O(1) lengths, never a recursive heap census or serialized AST.
pub fn checkpoint(phase: &str, counts: &[(&'static str, usize)]) {
    ACTIVE.with(|active| {
        if let Some(trace) = active.borrow().as_ref()
            && let Ok(mut state) = trace.state.lock()
        {
            state.context.phase = phase.into();
            state.unwind_origin = None;
            state.counts.clear();
            state.counts.extend_from_slice(counts);
            trace.record(&mut state, "checkpoint");
            if matches!(phase, "inline.top.ready" | "bind.rebuild" | "elaboration complete") {
                let moment = format!("heap at {phase}");
                trace.heap_profile(&mut state, &moment);
            }
        }
    });
}

/// Write `counts` under `label` without moving the active phase: a fact about
/// the work in progress, not a step of it.
pub fn note(label: &str, counts: &[(&'static str, usize)]) {
    ACTIVE.with(|active| {
        if let Some(trace) = active.borrow().as_ref()
            && let Ok(mut state) = trace.state.lock()
        {
            let phase = std::mem::replace(&mut state.context.phase, label.into());
            let saved = std::mem::replace(&mut state.counts, counts.to_vec());
            trace.record(&mut state, "note");
            state.counts = saved;
            state.context.phase = phase;
        }
    });
}

use crate::elaborate::{Definition, ElaboratedModule};

/// Source context for opt-in memory diagnostics; never evaluate or copy ASTs.
pub(crate) fn definition(def: Definition, phase: &str, instance: &str) -> crate::oom_trace::Scope {
    if !crate::oom_trace::enabled() {
        return crate::oom_trace::scope(phase, "", "", "");
    }
    let span = match def {
        Definition::Module(d) => d.name.span,
        Definition::Interface(d) => d.name.span,
        Definition::Program(d) => d.name.span,
        Definition::Class(d) => d.name.span,
        Definition::Covergroup(d) => d.name.span,
        Definition::Package(d) => d.name.span,
        Definition::Typedef(d) => d.name.span,
        Definition::Udp(d) => d.name.span,
    };
    crate::oom_trace::scope(
        phase,
        &crate::elaborate::audit_location(def.name(), span),
        def.name(),
        instance,
    )
}

/// KiB held by `capacity` slots of `T` themselves, not by what they own.
fn slots_kib<T>(capacity: usize) -> usize {
    capacity.saturating_mul(std::mem::size_of::<T>()) / 1024
}

pub(crate) fn model(phase: &str, elab: &ElaboratedModule, prepared: Option<usize>) {
    if !enabled() {
        return;
    }
    let source_texts_kib = elab.source_texts.iter().map(String::len).sum::<usize>() / 1024;
    let counts = [
        ("signals", elab.signals.len()),
        ("signals_cap", elab.signals.capacity()),
        ("parameters", elab.parameters.len()),
        ("instances", elab.instances.len()),
        ("instances_cap", elab.instances.capacity()),
        ("continuous_assigns", elab.continuous_assigns.len()),
        ("continuous_assigns_cap", elab.continuous_assigns.capacity()),
        ("always_blocks", elab.always_blocks.len()),
        ("initial_blocks", elab.initial_blocks.len()),
        ("pending_always", elab.pending_always.len()),
        ("pending_initial", elab.pending_initial.len()),
        ("pending_assigns", elab.pending_cont_assign.len()),
        ("pending_assigns_cap", elab.pending_cont_assign.capacity()),
        ("functions", elab.functions.len()),
        ("tasks", elab.tasks.len()),
        ("deferred_fns", elab.deferred_function_bodies.len()),
        ("deferred_tasks", elab.deferred_task_bodies.len()),
        ("var_decl_types", elab.var_decl_types.len()),
        ("typedefs", elab.typedefs.len()),
        ("typedef_types", elab.typedef_types.len()),
        ("classes", elab.classes.len()),
        ("nets", elab.nets.len()),
        ("vector_nets", elab.vector_nets.len()),
        ("two_state_signals", elab.two_state_signals.len()),
        ("port_aliases", elab.port_aliases.len()),
        ("input_port_actuals", elab.input_port_actuals.len()),
        ("elided_ports", elab.elided_port_count),
        ("arrays", elab.arrays.len()),
        ("arrays_2d", elab.arrays_2d.len()),
        ("arrays_nd", elab.arrays_nd.len()),
        ("unpacked_decl_dims", elab.unpacked_decl_dims.len()),
        ("packed_full_dims", elab.packed_full_dims.len()),
        ("packed_struct_fields", elab.packed_struct_fields.len()),
        ("packed_elem_widths", elab.packed_signal_elem_widths.len()),
        ("property_decls", elab.property_decls.len()),
        ("property_params", elab.property_params.len()),
        ("sequences", elab.sequences.len()),
        ("decl_sites", elab.decl_sites.len()),
        ("resolved_binds", elab.resolved_binds.len()),
        ("source_texts_kib", source_texts_kib),
        (
            "instances_slots_kib",
            slots_kib::<crate::elaborate::ElabInstance>(elab.instances.capacity()),
        ),
        (
            "continuous_assigns_slots_kib",
            slots_kib::<crate::elaborate::ContinuousAssignment>(elab.continuous_assigns.capacity()),
        ),
        (
            "always_slots_kib",
            slots_kib::<crate::elaborate::AlwaysBlock>(elab.always_blocks.capacity()),
        ),
        (
            "pending_always_slots_kib",
            slots_kib::<crate::elaborate::PendingAlways>(elab.pending_always.capacity()),
        ),
        (
            "pending_assigns_slots_kib",
            slots_kib::<crate::elaborate::PendingContAssign>(elab.pending_cont_assign.capacity()),
        ),
        ("prepared_bodies", prepared.unwrap_or(0)),
    ];
    checkpoint(
        phase,
        if prepared.is_some() {
            &counts
        } else {
            &counts[..counts.len() - 1]
        },
    );
}

#[cfg(test)]
mod summary_tests {
    use super::*;

    #[test]
    fn error_class_keeps_wording_and_withholds_names_when_redacted() {
        let message = "Undeclared identifier 'secret_sig' at dir/secret.sv:7:19";
        assert_eq!(error_class(message, true), "Undeclared identifier");
        assert_eq!(error_class(message, false), message);
        assert_eq!(
            error_class("dir/secret.sv:3: Unknown module 'secret_mod'", true),
            "Unknown module"
        );
        // No quoted name: the text may hold an identifier anywhere.
        assert_eq!(error_class("module secret_mod not found", true), "unclassified");
        assert_eq!(error_class("secret_mod.x 'y'", true), "unclassified");
        assert_eq!(error_class("", true), "unclassified");
        assert_eq!(
            error_class(
                "In file included from dir/a.sv:3:\ndir/b.svh:9:4: error: Undeclared identifier 'x'",
                true
            ),
            "Undeclared identifier"
        );
    }

    #[test]
    fn counts_round_to_two_significant_digits() {
        assert_eq!(two_significant_digits(0), 0);
        assert_eq!(two_significant_digits(7), 7);
        assert_eq!(two_significant_digits(99), 99);
        assert_eq!(two_significant_digits(100), 100);
        assert_eq!(two_significant_digits(104), 100);
        assert_eq!(two_significant_digits(105), 110);
        assert_eq!(two_significant_digits(994), 990);
        assert_eq!(two_significant_digits(995), 1000);
        assert_eq!(two_significant_digits(389_061), 390_000);
        assert_eq!(two_significant_digits(27_164), 27_000);
        assert!(two_significant_digits(usize::MAX) > 0);
    }

    #[test]
    fn stat_splits_growth_from_release() {
        let mut stat = Stat::default();
        stat.add(1500, 40);
        stat.add(2500, -10);
        assert_eq!(
            stat.counts(),
            vec![
                ("scopes", 2),
                ("self_ms", 4),
                ("self_grow_kib", 40),
                ("self_shrink_kib", 10),
            ]
        );
    }

    #[test]
    fn environment_reports_machine_memory_and_group_fields() {
        let counts = environment_counts();
        let names: Vec<&str> = counts.iter().map(|c| c.0).collect();
        assert_eq!(
            names,
            [
                "mem_total_kib",
                "mem_available_kib",
                "cgroup_limit_kib",
                "cgroup_usage_kib",
                "cgroup_oom_kills",
            ]
        );
        if cfg!(target_os = "linux") {
            assert!(counts[0].1 > 0);
        }
    }
}
