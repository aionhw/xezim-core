//! Allocation accounting for the memory trace (`XEZIM_OOM_TRACE`).
//!
//! The global allocator is wrapped so that, while a trace is active, the
//! process counts what it allocates and frees itself: live heap bytes and the
//! number and volume of allocations. Those are exact and need no system
//! call, unlike resident memory, which also includes freed pages the
//! allocator keeps and attributes a page to whoever touched it first.
//!
//! `XEZIM_OOM_TRACE_SITES=<KiB>` additionally samples allocations, one for
//! about every `<KiB>` allocated (`1` picks the default), and remembers the
//! call stack of each sampled block until it is freed. The live samples
//! estimate which code holds the heap at any moment. Only return addresses
//! are kept per sample; names are looked up for the few stacks reported, and
//! those are names of this program's functions, never of the design.
//!
//! With no trace active the wrapper costs one flag test per call.

use std::alloc::{GlobalAlloc, Layout};
use std::cell::Cell;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, AtomicUsize, Ordering::Relaxed};

/// Counting, and with it sampling when an interval is set, is on. It is
/// never turned off again, so a sampled block is always freed on the traced
/// path, which looks it up.
static ON: AtomicBool = AtomicBool::new(false);
/// A sampled block may still be live, so frees must look it up.
static SAMPLED_EVER: AtomicBool = AtomicBool::new(false);
static LIVE_BYTES: AtomicI64 = AtomicI64::new(0);
static PEAK_BYTES: AtomicI64 = AtomicI64::new(0);
static ALLOC_BYTES: AtomicU64 = AtomicU64::new(0);
static ALLOC_CALLS: AtomicU64 = AtomicU64::new(0);
/// Bytes between two samples; 0 turns sampling off.
static INTERVAL: AtomicUsize = AtomicUsize::new(0);

/// A sampled block is given this alignment, which an ordinary block rarely
/// has, so a free can tell with one mask that no lookup is needed.
const SAMPLE_ALIGN: usize = 4096;
/// Default distance between samples.
const DEFAULT_INTERVAL: usize = 512 << 10;
/// Return addresses kept per sample.
const MAX_FRAMES: usize = 48;

thread_local! {
    /// Bytes this thread may still allocate before its next sample.
    static COUNTDOWN: Cell<isize> = const { Cell::new(0) };
    /// The tracer itself is allocating: do not count or sample that.
    static BUSY: Cell<bool> = const { Cell::new(false) };
}

struct Sample {
    stack: u32,
    /// Heap bytes this sample stands for.
    weight: u64,
    layout: Layout,
}

#[derive(Default)]
struct Stack {
    frames: Vec<usize>,
    live_bytes: u64,
    live_samples: u64,
}

#[derive(Default)]
struct Sites {
    samples: crate::hasher::HashMap<usize, Sample>,
    stacks: Vec<Stack>,
    by_frames: crate::hasher::HashMap<Vec<usize>, u32>,
}

static SITES: Mutex<Option<Sites>> = Mutex::new(None);

/// The allocator wrapper. `A` does the work.
pub struct Tracing<A>(pub A);

#[inline]
fn count_alloc(size: usize) {
    let live = LIVE_BYTES.fetch_add(size as i64, Relaxed) + size as i64;
    // A racing update can leave the peak one allocation low; the trace is
    // read on one thread while the frontend runs on one.
    if live > PEAK_BYTES.load(Relaxed) {
        PEAK_BYTES.store(live, Relaxed);
    }
    ALLOC_BYTES.fetch_add(size as u64, Relaxed);
    ALLOC_CALLS.fetch_add(1, Relaxed);
}

/// Whether this allocation of `size` bytes is the next sample.
#[inline]
fn due(size: usize) -> bool {
    let interval = INTERVAL.load(Relaxed);
    if interval == 0 {
        return false;
    }
    COUNTDOWN.with(|left| {
        let now = left.get() - size as isize;
        if now >= 0 {
            left.set(now);
            return false;
        }
        left.set(interval as isize);
        true
    })
}

fn sample_layout(layout: Layout) -> Layout {
    Layout::from_size_align(layout.size(), layout.align().max(SAMPLE_ALIGN)).unwrap_or(layout)
}

/// Remember `ptr` as a sample with the current call stack.
#[cold]
fn record_sample(ptr: *mut u8, layout: Layout) {
    if BUSY.with(|b| b.replace(true)) {
        return;
    }
    let mut frames = [0usize; MAX_FRAMES];
    let mut depth = 0;
    // SAFETY: the unsynchronized walk reads this thread's own stack only,
    // and `BUSY` keeps the tracer from re-entering it.
    unsafe {
        backtrace::trace_unsynchronized(|frame| {
            frames[depth] = frame.ip() as usize;
            depth += 1;
            depth < MAX_FRAMES
        });
    }
    let interval = INTERVAL.load(Relaxed).max(1);
    if let Ok(mut guard) = SITES.lock() {
        let sites = guard.get_or_insert_with(Sites::default);
        let key = &frames[..depth];
        let stack = match sites.by_frames.get(key) {
            Some(&id) => id,
            None => {
                let id = sites.stacks.len() as u32;
                sites.stacks.push(Stack {
                    frames: key.to_vec(),
                    ..Stack::default()
                });
                sites.by_frames.insert(key.to_vec(), id);
                id
            }
        };
        let weight = layout.size().max(interval) as u64;
        let entry = &mut sites.stacks[stack as usize];
        entry.live_bytes += weight;
        entry.live_samples += 1;
        sites.samples.insert(
            ptr as usize,
            Sample {
                stack,
                weight,
                layout: sample_layout(layout),
            },
        );
    }
    BUSY.with(|b| b.set(false));
}

/// Forget the sample at `ptr`, returning the layout it was allocated with.
#[cold]
fn forget_sample(ptr: *mut u8) -> Option<Layout> {
    if BUSY.with(|b| b.replace(true)) {
        return None;
    }
    let mut found = None;
    if let Ok(mut guard) = SITES.lock()
        && let Some(sites) = guard.as_mut()
        && let Some(sample) = sites.samples.remove(&(ptr as usize))
    {
        let stack = &mut sites.stacks[sample.stack as usize];
        stack.live_bytes = stack.live_bytes.saturating_sub(sample.weight);
        stack.live_samples = stack.live_samples.saturating_sub(1);
        found = Some(sample.layout);
    }
    BUSY.with(|b| b.set(false));
    found
}

#[inline]
fn maybe_sampled(ptr: *mut u8) -> bool {
    (ptr as usize) & (SAMPLE_ALIGN - 1) == 0 && SAMPLED_EVER.load(Relaxed)
}

impl<A: GlobalAlloc> Tracing<A> {
    #[cold]
    #[inline(never)]
    unsafe fn alloc_traced(&self, layout: Layout, zeroed: bool) -> *mut u8 {
        let inner = |layout: Layout| unsafe {
            if zeroed {
                self.0.alloc_zeroed(layout)
            } else {
                self.0.alloc(layout)
            }
        };
        if !ON.load(Relaxed) || BUSY.with(Cell::get) {
            return inner(layout);
        }
        count_alloc(layout.size());
        if due(layout.size()) {
            let ptr = inner(sample_layout(layout));
            if !ptr.is_null() {
                SAMPLED_EVER.store(true, Relaxed);
                record_sample(ptr, layout);
            }
            return ptr;
        }
        inner(layout)
    }

    #[cold]
    #[inline(never)]
    unsafe fn dealloc_traced(&self, ptr: *mut u8, layout: Layout) {
        if ON.load(Relaxed) && !BUSY.with(Cell::get) {
            LIVE_BYTES.fetch_sub(layout.size() as i64, Relaxed);
        }
        if maybe_sampled(ptr)
            && let Some(sampled) = forget_sample(ptr)
        {
            return unsafe { self.0.dealloc(ptr, sampled) };
        }
        unsafe { self.0.dealloc(ptr, layout) }
    }

    #[cold]
    #[inline(never)]
    unsafe fn realloc_traced(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let counting = ON.load(Relaxed) && !BUSY.with(Cell::get);
        let grown = new_size.saturating_sub(layout.size());
        // A sampled block, or one that becomes a sample, moves by hand: its
        // alignment differs from what the caller asked for.
        let was_sampled = maybe_sampled(ptr);
        if was_sampled || (counting && grown > 0 && due(grown)) {
            let Ok(new_layout) = Layout::from_size_align(new_size, layout.align()) else {
                return std::ptr::null_mut();
            };
            let old = if was_sampled { forget_sample(ptr) } else { None };
            if !was_sampled || old.is_some() {
                let sample = counting && (old.is_some() || grown > 0);
                let target = if sample {
                    sample_layout(new_layout)
                } else {
                    new_layout
                };
                let fresh = unsafe { self.0.alloc(target) };
                if fresh.is_null() {
                    // Put the sample back: the old block stays live.
                    if old.is_some() {
                        record_sample(ptr, layout);
                    }
                    return fresh;
                }
                // SAFETY: both blocks hold at least the copied bytes and
                // are distinct.
                unsafe {
                    std::ptr::copy_nonoverlapping(ptr, fresh, layout.size().min(new_size));
                    self.0.dealloc(ptr, old.unwrap_or(layout));
                }
                if counting {
                    LIVE_BYTES.fetch_sub(layout.size() as i64, Relaxed);
                    count_alloc(new_size);
                }
                if sample {
                    SAMPLED_EVER.store(true, Relaxed);
                    record_sample(fresh, new_layout);
                }
                return fresh;
            }
        }
        let fresh = unsafe { self.0.realloc(ptr, layout, new_size) };
        if counting && !fresh.is_null() {
            LIVE_BYTES.fetch_sub(layout.size() as i64, Relaxed);
            count_alloc(new_size);
        }
        fresh
    }
}

// SAFETY: every block is obtained from and returned to `A` with the layout
// `A` was given for it: a sampled block's adjusted layout is kept with the
// sample and used for its release. With no trace ever started each call is
// one flag test in front of `A`.
unsafe impl<A: GlobalAlloc> GlobalAlloc for Tracing<A> {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if ON.load(Relaxed) {
            return unsafe { self.alloc_traced(layout, false) };
        }
        unsafe { self.0.alloc(layout) }
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if ON.load(Relaxed) {
            return unsafe { self.alloc_traced(layout, true) };
        }
        unsafe { self.0.alloc_zeroed(layout) }
    }

    #[inline]
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        if ON.load(Relaxed) {
            return unsafe { self.dealloc_traced(ptr, layout) };
        }
        unsafe { self.0.dealloc(ptr, layout) }
    }

    #[inline]
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if ON.load(Relaxed) {
            return unsafe { self.realloc_traced(ptr, layout, new_size) };
        }
        unsafe { self.0.realloc(ptr, layout, new_size) }
    }
}

/// What the process has allocated since counting began.
#[derive(Clone, Copy, Default)]
pub struct Counters {
    /// Bytes allocated and not yet freed. A block allocated before counting
    /// began and freed after it lowers this, so read differences.
    pub live_bytes: i64,
    pub peak_bytes: i64,
    /// Bytes ever allocated: the volume, live or not.
    pub alloc_bytes: u64,
    pub alloc_calls: u64,
}

/// The counters, or `None` when nothing is counting.
#[inline]
pub fn counters() -> Option<Counters> {
    ON.load(Relaxed).then(|| Counters {
        live_bytes: LIVE_BYTES.load(Relaxed),
        peak_bytes: PEAK_BYTES.load(Relaxed),
        alloc_bytes: ALLOC_BYTES.load(Relaxed),
        alloc_calls: ALLOC_CALLS.load(Relaxed),
    })
}

/// Begin counting, and sampling every `interval_kib` when that is non-zero
/// (`1` selects the default). Counting stays on for the rest of the process:
/// a later trace continues the same totals.
pub fn start(interval_kib: usize) {
    if !cfg!(feature = "mimalloc-allocator") {
        return;
    }
    let interval = match interval_kib {
        0 => 0,
        1 => DEFAULT_INTERVAL,
        kib => kib.saturating_mul(1024),
    };
    if interval != 0 {
        INTERVAL.store(interval, Relaxed);
    }
    ON.store(true, Relaxed);
}

/// Whether call sites are being sampled.
pub fn sampling() -> bool {
    ON.load(Relaxed) && INTERVAL.load(Relaxed) != 0
}

/// One function's share of the sampled live heap.
pub struct FunctionShare {
    pub name: String,
    /// Estimated live bytes allocated directly in this function.
    pub own_bytes: u64,
    /// Estimated live bytes allocated in it or in anything it called.
    pub inclusive_bytes: u64,
}

/// One call stack's share of the sampled live heap, innermost frame first.
pub struct StackShare {
    pub frames: Vec<String>,
    pub bytes: u64,
    pub samples: u64,
}

pub struct Profile {
    /// Estimated live bytes over all samples.
    pub sampled_bytes: u64,
    pub samples: u64,
    pub stacks: Vec<StackShare>,
    pub functions: Vec<FunctionShare>,
}

/// A frame of the allocator, the tracer, the standard library or another
/// crate, which says nothing about who asked for the memory. Judged by the
/// source file when the frame has one: an inlined frame's name is the bare
/// function name, without the crate path.
fn is_plumbing(name: &str, file: Option<&std::path::Path>) -> bool {
    if let Some(file) = file {
        let path = file.to_string_lossy();
        if path.contains("/rustc/")
            || path.starts_with("library/")
            || path.contains("/library/")
            || path.contains("/registry/")
            || path.contains("/.cargo/") && !path.contains("xezim")
            || path.ends_with("alloc_trace.rs")
        {
            return true;
        }
    }
    const PREFIXES: [&str; 12] = [
        "alloc::",
        "<alloc::",
        "core::",
        "<core::",
        "std::",
        "<std::",
        "hashbrown::",
        "<hashbrown::",
        "backtrace::",
        "__rust",
        "__rg_",
        "mi_",
    ];
    name.contains("alloc_trace")
        || PREFIXES.iter().any(|p| name.starts_with(p))
        || matches!(name, "start_thread" | "clone3" | "__clone" | "_start" | "main" | "?")
        || file.is_none() && !name.contains("::")
}

/// `(function, file.rs:line)` for every source frame of this program behind
/// a return address, inlined callers included. The directory is dropped: it
/// names the machine the program was built on.
fn resolve(ip: usize) -> Vec<(String, String)> {
    let mut out = Vec::new();
    // The address is a return address: step back into the call.
    let address = ip.saturating_sub(1) as *mut std::ffi::c_void;
    backtrace::resolve(address, |symbol| {
        let name = symbol
            .name()
            .map(|n| format!("{n:#}"))
            .unwrap_or_else(|| "?".into());
        if is_plumbing(&name, symbol.filename()) {
            return;
        }
        let file = symbol
            .filename()
            .and_then(|file| file.file_name())
            .map(|f| f.to_string_lossy().into_owned())
            .unwrap_or_default();
        // Generic arguments can run to hundreds of characters. An inlined
        // frame's name is bare (`clone`, `{closure#1}`): its file tells
        // which one it is.
        let mut name: String = name.chars().take(160).collect();
        if !file.is_empty() {
            name = format!("{name} ({file})");
        }
        let place = symbol.lineno().map(|line| format!(":{line}")).unwrap_or_default();
        out.push((name, place));
    });
    out
}

/// The sampled live heap by call stack and by function: the `stacks`
/// largest stacks and the `functions` largest functions by inclusive bytes.
/// Looks names up, so it costs milliseconds; call it at a few moments only.
pub fn profile(stacks: usize, functions: usize) -> Option<Profile> {
    if !sampling() {
        return None;
    }
    let was_busy = BUSY.with(|b| b.replace(true));
    let live: Vec<(Vec<usize>, u64, u64)> = SITES
        .lock()
        .ok()
        .and_then(|guard| {
            guard.as_ref().map(|sites| {
                sites
                    .stacks
                    .iter()
                    .filter(|s| s.live_bytes > 0)
                    .map(|s| (s.frames.clone(), s.live_bytes, s.live_samples))
                    .collect()
            })
        })
        .unwrap_or_default();
    let mut names: crate::hasher::HashMap<usize, Vec<(String, String)>> = Default::default();
    let mut own: crate::hasher::HashMap<String, u64> = Default::default();
    let mut inclusive: crate::hasher::HashMap<String, u64> = Default::default();
    let mut ranked: Vec<&(Vec<usize>, u64, u64)> = live.iter().collect();
    ranked.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let mut out = Vec::new();
    let mut sampled_bytes = 0;
    let mut samples = 0;
    for (rank, (frames, bytes, count)) in ranked.into_iter().enumerate() {
        sampled_bytes += bytes;
        samples += count;
        let mut calls: Vec<(String, String)> = Vec::new();
        for &ip in frames {
            let resolved = names.entry(ip).or_insert_with(|| resolve(ip));
            calls.extend(resolved.iter().cloned());
        }
        if let Some((name, _)) = calls.first() {
            *own.entry(name.clone()).or_default() += bytes;
        }
        let mut seen: Vec<&str> = Vec::new();
        for (name, _) in &calls {
            if !seen.contains(&name.as_str()) {
                seen.push(name);
                *inclusive.entry(name.clone()).or_default() += bytes;
            }
        }
        if rank < stacks {
            out.push(StackShare {
                frames: calls
                    .into_iter()
                    .take(12)
                    .map(|(name, place)| {
                        format!("{name}{place}")
                    })
                    .collect(),
                bytes: *bytes,
                samples: *count,
            });
        }
    }
    let mut by_function: Vec<FunctionShare> = inclusive
        .into_iter()
        .map(|(name, inclusive_bytes)| FunctionShare {
            own_bytes: own.get(&name).copied().unwrap_or(0),
            name,
            inclusive_bytes,
        })
        .collect();
    by_function.sort_by(|a, b| {
        b.inclusive_bytes
            .cmp(&a.inclusive_bytes)
            .then_with(|| a.name.cmp(&b.name))
    });
    by_function.truncate(functions);
    BUSY.with(|b| b.set(was_busy));
    Some(Profile {
        sampled_bytes,
        samples,
        stacks: out,
        functions: by_function,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plumbing_frames_are_recognized() {
        use std::path::Path;
        assert!(is_plumbing("alloc::vec::Vec<T>::push", None));
        assert!(is_plumbing("<alloc::vec::Vec<T> as core::clone::Clone>::clone", None));
        assert!(is_plumbing("xezim_core::alloc_trace::record_sample", None));
        assert!(is_plumbing("mi_malloc_aligned", None));
        assert!(!is_plumbing("xezim_core::elaborate::expr_rewrite::rewrite_expr_impl", None));
        assert!(!is_plumbing("<xezim_core::elaborate::ElaboratedModule>::set_param", None));
        assert!(is_plumbing("__rust_alloc", Some(Path::new("library/alloc/src/alloc.rs"))));
        assert!(is_plumbing("clone3", None));
        // An inlined frame has a bare name: its file decides.
        assert!(is_plumbing("push", Some(Path::new("/rustc/abc/library/alloc/src/vec/mod.rs"))));
        assert!(is_plumbing("insert", Some(Path::new("/h/.cargo/registry/src/x/hashbrown-0.15/src/map.rs"))));
        assert!(is_plumbing("record_sample", Some(Path::new("/w/xezim-core/src/alloc_trace.rs"))));
        assert!(!is_plumbing("rewrite_expr_impl", Some(Path::new("/w/xezim-core/src/elaborate/expr_rewrite.rs"))));
        assert!(!is_plumbing(
            "inline_module_items",
            Some(Path::new("/h/.cargo/git/checkouts/xezim-core-1a2b/5d5aaa6/src/elaborate/bind_inline.rs"))
        ));
    }

    #[test]
    fn sampled_layout_keeps_size_and_raises_alignment() {
        let layout = Layout::from_size_align(24, 8).unwrap();
        let sampled = sample_layout(layout);
        assert_eq!(sampled.size(), 24);
        assert_eq!(sampled.align(), SAMPLE_ALIGN);
        let wide = Layout::from_size_align(1 << 20, 1 << 16).unwrap();
        assert_eq!(sample_layout(wide).align(), 1 << 16);
    }
}
