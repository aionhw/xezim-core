use super::*;

// §13.4.3 — thread-local FUNCTION table consulted by
// `const_eval_i64_with_params` when a RANGE DIMENSION calls a user sizing
// function directly (`reg [log2(DEPTH)-1:0] a;` with no parameter in
// between). Same shape as TYPEDEFS_TLS: refreshed by `set_funcs_tls`
// wherever function declarations are (pre-)registered, so dimension
// resolution sees them without threading `&elab` through 47 call sites.
thread_local! {
    pub(super) static FUNCS_TLS: std::cell::RefCell<Option<std::rc::Rc<HashMap<String, FunctionDeclaration>>>>
        = const { std::cell::RefCell::new(None) };
}

thread_local! {
    /// The table `FUNCS_TLS` currently mirrors (identity, change-log
    /// position), like `TYPEDEFS_TLS_MIRROR`; None after `funcs_tls_add`
    /// merged in declarations of its own.
    static FUNCS_TLS_MIRROR: std::cell::Cell<Option<(u64, usize)>> =
        const { std::cell::Cell::new(None) };
}

thread_local! {
    /// §20.4: the (unit, precision) power-of-ten exponents of the module
    /// currently being elaborated, for const-eval of the argument-free
    /// `$timeunit`/`$timeprecision` in a constant expression (a localparam
    /// initializer). Both are +10^exp seconds (1ns/1ps -> (-9, -12)). Set in
    /// `lib.rs` around `elaborate_module_with_defs` from `module_timescale_exp`,
    /// so a `localparam int TU = $timeunit;` folds to the module's own
    /// timescale rather than the 0 a bare `_ => Value::zero(32)` fallthrough
    /// gave it. None at the top of a compilation (no module being elaborated).
    pub(super) static MODULE_TIMESCALE_TLS: std::cell::RefCell<Option<(i32, i32)>> =
        const { std::cell::RefCell::new(None) };
}

/// Bind `MODULE_TIMESCALE_TLS` to a module's (unit, precision) exponents while
/// the returned guard lives, restoring the previous binding (or None) on drop.
/// Installed around every `elaborate_module_with_defs` so const-eval of
/// `$timeunit`/`$timeprecision` inside the module reads its own timescale.
pub(crate) struct ModuleTimescaleGuard(Option<(i32, i32)>);

impl ModuleTimescaleGuard {
    pub(crate) fn new((u, p): (i32, i32)) -> Self {
        let prev = MODULE_TIMESCALE_TLS.with(|c| c.replace(Some((u, p))));
        Self(prev)
    }
}

impl Drop for ModuleTimescaleGuard {
    fn drop(&mut self) {
        MODULE_TIMESCALE_TLS.with(|c| *c.borrow_mut() = self.0.take());
    }
}

/// The (unit, precision) exponents of the module being elaborated, defaulting
/// to absent (a compilation-unit/global scope reads no module timescale).
pub(super) fn module_timescale() -> Option<(i32, i32)> {
    MODULE_TIMESCALE_TLS.with(|c| c.borrow().clone())
}

/// Make `FUNCS_TLS` hold exactly the contents of `funcs` (see
/// `sync_typedefs_tls`).
pub(super) fn set_funcs_tls(funcs: &FuncTable) {
    let mirror = FUNCS_TLS_MIRROR.with(|m| m.get());
    FUNCS_TLS.with(|cell| {
        let mut slot = cell.borrow_mut();
        match (slot.as_mut(), mirror) {
            (Some(rc), Some((id, seen))) if id == funcs.ident.0 && seen <= funcs.log.len() => {
                if seen < funcs.log.len() {
                    funcs.replay_into(std::rc::Rc::make_mut(rc), seen);
                }
            }
            _ => *slot = Some(std::rc::Rc::new((*funcs.map).clone())),
        }
    });
    FUNCS_TLS_MIRROR.with(|m| m.set(Some((funcs.ident.0, funcs.log.len()))));
}

/// Incremental FUNCS_TLS refresh for the per-instance inlining path. The full
/// `set_funcs_tls` deep-clones the ENTIRE accumulated function map — which
/// grows with every inlined instance — so calling it per instantiation was
/// O(instances²) in AST clones and dominated big-design elaboration (a 2200-
/// instance design spent ~95% of its 23s compile there). The const-eval
/// consumer only ever looks up BARE names (`h.path.last()`), so it needs just
/// the sub-module's own function declarations merged in, first-wins like the
/// `entry().or_insert` registration it mirrors.
pub(super) fn funcs_tls_add<'a>(
    funcs: &HashMap<String, FunctionDeclaration>,
    names: impl Iterator<Item = &'a String>,
) {
    FUNCS_TLS_MIRROR.with(|m| m.set(None));
    FUNCS_TLS.with(|cell| {
        let mut b = cell.borrow_mut();
        let rc = b.get_or_insert_with(|| std::rc::Rc::new(HashMap::default()));
        let map = std::rc::Rc::make_mut(rc);
        for n in names {
            if !map.contains_key(n) {
                if let Some(fd) = funcs.get(n) {
                    map.insert(n.clone(), fd.clone());
                }
            }
        }
    });
}

// LRM §20.7 — thread-local typedef table consulted by const-eval `$bits`
// when the operand is a typedef-name ident. Avoids changing the signature
// of `const_eval_i64_with_params` at all 47 call sites. Callers that
// have a typedef table in scope wrap their const-eval with
// `with_typedefs(td, || const_eval_…)`; the table is restored on exit.
thread_local! {
    /// The table `TYPEDEFS_TLS` currently mirrors — its identity and how much
    /// of its change log the snapshot already reflects — or None when the
    /// snapshot holds anything else. Every writer of `TYPEDEFS_TLS` keeps
    /// this in step.
    pub(super) static TYPEDEFS_TLS_MIRROR: std::cell::Cell<Option<(u64, usize)>> =
        const { std::cell::Cell::new(None) };
}

/// Make `TYPEDEFS_TLS` hold exactly the contents of `table`: replay the
/// changes since the snapshot was taken when it mirrors this table, copy the
/// whole table otherwise.
pub(super) fn sync_typedefs_tls(table: &TypedefTable) {
    let mirror = TYPEDEFS_TLS_MIRROR.with(|m| m.get());
    TYPEDEFS_TLS.with(|cell| {
        let mut slot = cell.borrow_mut();
        match (slot.as_mut(), mirror) {
            (Some(snap), Some((id, seen))) if id == table.ident.0 && seen <= table.log.len() => {
                table.replay_into(snap, seen)
            }
            _ => *slot = Some((*table.map).clone()),
        }
    });
    TYPEDEFS_TLS_MIRROR.with(|m| m.set(Some((table.ident.0, table.log.len()))));
}

thread_local! {
    pub(super) static TYPEDEFS_TLS: std::cell::RefCell<Option<HashMap<String, u32>>>
        = const { std::cell::RefCell::new(None) };
    /// §6.20.3 / §20.6.2 — the packed widths of the TYPE PARAMETERS of the
    /// instance whose behavioral items are currently being materialized, so
    /// `rewrite_expr_impl` can fold `$bits(T)` to a literal. The binding only
    /// exists during inlining (the `saved_type_binds` rail restores the
    /// bare typedef slot afterwards), so at run time `$bits(T)` found no `T`
    /// and read 1 — wrong in every expression position (cont-assign,
    /// procedural, loop bound) while a `localparam NB = $bits(T)` folded
    /// correctly during elaboration. Same pattern as TYPEDEFS_TLS.
    pub(super) static TYPE_BIND_WIDTHS_TLS: std::cell::RefCell<Option<Rc<HashMap<String, u32>>>>
        = const { std::cell::RefCell::new(None) };
    /// §20.7 — the same instance's type parameters as array-query operands:
    /// `$left(T)` / `$size(T)` / … fold from these. At run time `T` is not a
    /// signal and the queries read 0.
    pub(super) static TYPE_BIND_QUERIES_TLS: std::cell::RefCell<Option<Rc<HashMap<String, TypeQueryDims>>>>
        = const { std::cell::RefCell::new(None) };
    /// §10.9: the same instance's type parameters as types, for a typed
    /// pattern `T'{...}`; `T` resolves only while the instance is inlined.
    pub(super) static TYPE_BIND_TYPES_TLS: std::cell::RefCell<Option<Rc<HashMap<String, DataType>>>>
        = const { std::cell::RefCell::new(None) };
    /// LRM §20.7 — thread-local array-range table for const-eval of
    /// `$size`/`$left`/`$right`/`$high`/`$low`/`$dimensions` on an
    /// array-name ident. Same pattern as TYPEDEFS_TLS to avoid touching
    /// every call site. Maps `name → (lo, hi, ndim)`.
    pub(super) static ARRAYS_TLS: std::cell::RefCell<Option<HashMap<String, (i64, i64, u32)>>>
        = const { std::cell::RefCell::new(None) };
    // Fixed-size live variables supplied by the procedural declaration evaluator.
    static QUERY_WIDTHS_TLS: std::cell::RefCell<HashMap<String, u32>>
        = std::cell::RefCell::new(HashMap::default());
    /// Const-eval support for struct-member select `s.field` (IEEE 1800-2017
    /// §7.2.1): packed-struct field layout `name → [(field, lsb_offset, width)]`,
    /// mirroring `ElaboratedModule.packed_struct_fields`. Lets `eval_const_expr_val`
    /// slice a field out of a struct-typed parameter Value (black-parrot's
    /// `proc_param_lp.icache_sets`). Updated incrementally as struct params/
    /// localparams register their layout, so a later localparam that selects from
    /// an earlier one resolves.
    pub(super) static STRUCT_FIELDS_TLS: std::cell::RefCell<HashMap<String, Vec<(String, u32, u32)>>>
        = std::cell::RefCell::new(HashMap::default());
    /// §13.4.1: a const function returning a typedef'd unpacked array models
    /// its return variable as per-element locals. Per-dimension index lists
    /// (pattern order, left bound first, outermost first), element width and
    /// signedness let `return '<pattern>` address the same slots the body
    /// wrote. Saved/restored around each call.
    pub(super) static CONST_FN_RET_ARRAY: std::cell::RefCell<Option<(Vec<Vec<i64>>, u32, bool)>> =
        const { std::cell::RefCell::new(None) };
    /// §7.4.2: unpacked-array locals, formals and the return variable in a
    /// running const function (`name → (dims, elem_w, signed)`), so
    /// whole-array/slice blocking assignments (`a = '{default: 0}`,
    /// `a[N:0] = '{default: 0}`) and element/bit index chains (`a[i][j]`)
    /// address the per-element slots instead of bailing on a missing scalar.
    pub(super) static CONST_FN_ARRAY_LOCALS: std::cell::RefCell<
        HashMap<String, (Vec<Vec<i64>>, u32, bool)>,
    > = std::cell::RefCell::new(HashMap::default());
    /// The `string` formals, locals and return variable of a running const
    /// function (§6.16), whose values have their own lengths.
    pub(super) static CONST_FN_STRING_LOCALS: std::cell::RefCell<HashSet<String>>
        = std::cell::RefCell::new(HashSet::default());
    /// Const-eval support for packed-array element select `a[i]` on an
    /// array-of-structs parameter: `name → element bit-width`. Lets
    /// `eval_const_expr_val` slice element `i` (`[i*elem_w +: elem_w]`) out of a
    /// packed-array parameter Value (black-parrot's `all_cfgs_gp[bp_params_p]`).
    pub(super) static PACKED_ELEM_W_TLS: std::cell::RefCell<HashMap<String, u32>>
        = std::cell::RefCell::new(HashMap::default());
    /// Packed arrays declared `[0:N]` keep index 0 in the MS bits. The width
    /// map alone numbers index 0 from the LSB, which is `[N-1:0]`.
    pub(super) static PACKED_ELEM_MSB0_TLS: std::cell::RefCell<HashSet<String>>
        = std::cell::RefCell::new(HashSet::default());
    /// The lowest index of a packed array's outermost range when it is not
    /// 0 (`s_t [1:3]`, `s_t [3:1]`): an index counts from it (§7.4.1).
    pub(super) static PACKED_ELEM_LOW_TLS: std::cell::RefCell<HashMap<String, i64>>
        = std::cell::RefCell::new(HashMap::default());
    /// The packed dimensions below the outermost one of a multi-dimensional
    /// packed parameter, outermost first: (element width, ascending, lowest
    /// index) of each, for the second and later selects of `M[i][j]`.
    static PACKED_ELEM_INNER_TLS: std::cell::RefCell<HashMap<String, Vec<(u32, bool, i64)>>>
        = std::cell::RefCell::new(HashMap::default());
    /// Names of STRING-typed parameters, so const-eval knows a concatenation
    /// involving them is TEXT concatenation (§6.16) rather than a bit-vector
    /// concatenation — `localparam string CAT = {PFX, NAME}` produced only the
    /// last operand's text otherwise.
    static STRING_PARAMS_TLS: std::cell::RefCell<HashSet<String>>
        = std::cell::RefCell::new(HashSet::default());
    /// §6.16: the parameters each definition declares, by definition name,
    /// each with whether it is a `string`; package parameters are under
    /// `pkg::name` in `PKG_STRING_PARAMS_TLS`. Decides whether `N[i]` selects
    /// a character, in the scope that wrote it (`names_string_param`).
    static DEF_PARAMS_TLS: std::cell::RefCell<HashMap<String, HashMap<String, bool>>>
        = std::cell::RefCell::new(HashMap::default());
    /// The declared types of the parameters whose type can be an enumeration,
    /// under `definition.name` and `pkg::name`; see `enum_param_type`.
    static DEF_TYPED_PARAMS_TLS: std::cell::RefCell<HashMap<String, DataType>>
        = std::cell::RefCell::new(HashMap::default());
    /// The package whose parameters are being evaluated; see `ParamPackage`.
    static PARAM_PACKAGE_TLS: std::cell::RefCell<Option<String>>
        = const { std::cell::RefCell::new(None) };
    static PKG_STRING_PARAMS_TLS: std::cell::RefCell<HashSet<String>>
        = std::cell::RefCell::new(HashSet::default());
    /// The definition `elaborate_module_with_defs` is elaborating: the scope
    /// of an expression read outside every `ImportScope`.
    static TOP_DEF_TLS: std::cell::RefCell<String>
        = const { std::cell::RefCell::new(String::new()) };
    /// Globally-visible parameter fallback for const-eval: package/$unit params
    /// (snapshot taken after package elaboration, before module inlining). When a
    /// const-eval `Ident` misses the scoped param map — e.g. a sub-module
    /// header localparam `sc = all_cfgs_gp[SEL]` evaluated in the instance-merge
    /// context, which holds only the sub-instance's own params — fall back here so
    /// the imported package parameter still resolves.
    static PARAM_FALLBACK_TLS: std::cell::RefCell<HashMap<String, Value>>
        = std::cell::RefCell::new(HashMap::default());
    /// Global zero-argument package/unit let registry for const-eval (issue
    /// #2029 #6): a `localparam int C = ZERO;` where `ZERO` is a zero-arity
    /// `let` resolves the name here, expanding and folding its body in the
    /// caller's parameter scope, instead of silently defaulting to 0. Snapshot
    /// taken with `set_param_fallback` once the package/unit lets are known.
    pub(super) static LET_FALLBACK_TLS: std::cell::RefCell<HashMap<String, LetDeclaration>>
        = std::cell::RefCell::new(HashMap::default());
    /// Names of `let`s currently being expanded by const-eval, deepest last
    /// (issue #2029 #7): a `let` body that (mutually) names itself as a
    /// constant is recursive and cannot fold. Guarded here so a cycle reports
    /// cleanly instead of overflowing the stack.
    pub(super) static LET_FOLD_CHAIN_TLS: std::cell::RefCell<Vec<String>>
        = const { std::cell::RefCell::new(Vec::new()) };
    /// §26.3: the `import` items of each inlined definition, by definition
    /// name: `(package, Some(item))` for `import p::x`, `(package, None)` for
    /// `import p::*`. Read by `imported_array_element`.
    pub(super) static DEF_IMPORTS_TLS: std::cell::RefCell<HashMap<String, Rc<[(String, Option<String>)]>>>
        = std::cell::RefCell::new(HashMap::default());
    /// §26.3: the definitions whose items are being read, innermost last,
    /// each with the address of its parent's own parameter map
    /// (`ImportScope`).
    static IMPORT_SCOPE_TLS: std::cell::RefCell<Vec<(String, usize)>>
        = const { std::cell::RefCell::new(Vec::new()) };
    /// Typedef bodies for `const_eval_user_call`. That path builds an empty
    /// module shell, so a generate-if that calls a package function could not
    /// see `typedef unit_type_t [0:4] fmt_unit_types_t` and indexed the formal
    /// as bits. Snapshot taken once the package typedefs are complete; it
    /// shares the elaboration's table until either is written, and every
    /// shell shares it, so a call no longer copies every typedef (#721).
    pub(super) static TYPEDEF_TYPES_TLS: std::cell::RefCell<Option<SharedMap<DataType>>>
        = const { std::cell::RefCell::new(None) };
    /// The unpacked dimensions of the typedefs (`typedef int t[3]`), by the
    /// names `typedef_unpacked_dims` has. Taken once with the types.
    pub(super) static TYPEDEF_DIMS_TLS:
        std::cell::RefCell<HashMap<String, Vec<crate::ast::types::UnpackedDimension>>>
        = std::cell::RefCell::new(HashMap::default());
    /// Matching widths. A miss in `resolve_type_width` is 32 bits, which
    /// zero-extends a 10-bit packed array and moves ascending element 0 off
    /// the bits that hold the value. Shared the same way.
    pub(super) static TYPEDEF_WIDTHS_TLS: std::cell::RefCell<Option<Rc<HashMap<String, u32>>>>
        = const { std::cell::RefCell::new(None) };
}

/// Clear the package/$unit parameter and typedef snapshots the constant
/// evaluator falls back to, at the start of an elaboration: they are
/// thread-locals installed part-way through, so an elaboration read the
/// previous one's until it installed its own (#739).
pub(crate) fn reset_const_eval_snapshots() {
    PARAM_FALLBACK_TLS.with(|c| c.borrow_mut().clear());
    LET_FALLBACK_TLS.with(|c| c.borrow_mut().clear());
    LET_FOLD_CHAIN_TLS.with(|c| c.borrow_mut().clear());
    DEF_IMPORTS_TLS.with(|c| c.borrow_mut().clear());
    TYPEDEF_TYPES_TLS.with(|c| *c.borrow_mut() = None);
    TYPEDEF_WIDTHS_TLS.with(|c| *c.borrow_mut() = None);
    TYPEDEF_DIMS_TLS.with(|c| c.borrow_mut().clear());
}

/// Install the global package/$unit parameter snapshot consulted by const-eval
/// `Ident` lookups that miss the scoped map. Idempotent overwrite.
pub(super) fn set_param_fallback(params: &HashMap<String, Value>) {
    PARAM_FALLBACK_TLS.with(|c| *c.borrow_mut() = params.clone());
}

/// Install the global zero-argument package/unit `let` registry for const-eval
/// (see [`LET_FALLBACK_TLS`]). Idempotent overwrite.
pub(super) fn set_let_fallback(lets: &HashMap<String, LetDeclaration>) {
    LET_FALLBACK_TLS.with(|c| {
        *c.borrow_mut() = lets
            .iter()
            .filter(|(_, l)| l.formals().is_empty())
            .map(|(name, l)| (name.clone(), l.clone()))
            .collect()
    });
}

pub(super) fn set_typedef_types_tls(types: &SharedMap<DataType>) {
    TYPEDEF_TYPES_TLS.with(|c| *c.borrow_mut() = Some(types.clone()));
}

pub(super) fn set_typedef_widths_tls(widths: &TypedefTable) {
    TYPEDEF_WIDTHS_TLS.with(|c| *c.borrow_mut() = Some(widths.shared_map()));
}

/// The tables `publish_typedefs` replaced, put back when this is dropped.
pub(super) struct PublishedTypedefs {
    types: Option<SharedMap<DataType>>,
    widths: Option<Rc<HashMap<String, u32>>>,
}

impl Drop for PublishedTypedefs {
    fn drop(&mut self) {
        TYPEDEF_TYPES_TLS.with(|c| *c.borrow_mut() = self.types.take());
        TYPEDEF_WIDTHS_TLS.with(|c| *c.borrow_mut() = self.widths.take());
    }
}

/// §10.9, §26.3: let the constant evaluator read `elab`'s typedefs while it
/// evaluates a package item (`localparam int N = $countones(word_t'{n: 1})`).
/// The snapshots are otherwise taken once every package is complete, and the
/// constant read 0. Hold the result for the evaluation only: a typedef
/// written while the tables are shared copies them.
#[must_use]
pub(super) fn publish_typedefs(elab: &ElaboratedModule) -> PublishedTypedefs {
    PublishedTypedefs {
        types: TYPEDEF_TYPES_TLS.with(|c| c.replace(Some(elab.typedef_types.clone()))),
        widths: TYPEDEF_WIDTHS_TLS.with(|c| c.replace(Some(elab.typedefs.shared_map()))),
    }
}

/// Look up `name` in the global parameter fallback (package/$unit params).
/// Read the package/$unit parameter table as a whole.
pub(super) fn param_fallback_with<T>(read: impl FnOnce(&HashMap<String, Value>) -> T) -> T {
    PARAM_FALLBACK_TLS.with(|c| read(&c.borrow()))
}

pub(super) fn param_fallback_get(name: &str) -> Option<Value> {
    PARAM_FALLBACK_TLS.with(|c| c.borrow().get(name).cloned())
}

/// Look up a zero-arity package/unit `let` by its bare name (issue #2029 #6).
pub(super) fn let_fallback_get(name: &str) -> Option<LetDeclaration> {
    LET_FALLBACK_TLS.with(|c| c.borrow().get(name).cloned())
}

/// §26.3: an instance's items are read with its definition's imports in
/// scope, from where its parent binds them until the instance is inlined.
/// The parent evaluates the expressions it wrote for the instance (its
/// `#(...)` overrides) against its own parameter map, `parent_params`; an
/// expression evaluated against that map is answered by the parent's
/// imports instead.
pub(super) struct ImportScope;

impl ImportScope {
    pub(super) fn enter(def: &str, parent_params: &HashMap<String, Value>) -> Self {
        let parent = parent_params as *const HashMap<String, Value> as usize;
        IMPORT_SCOPE_TLS.with(|s| s.borrow_mut().push((def.to_string(), parent)));
        ImportScope
    }
}

impl Drop for ImportScope {
    fn drop(&mut self) {
        IMPORT_SCOPE_TLS.with(|s| {
            s.borrow_mut().pop();
        });
    }
}

/// §26.3: element `index` of the array `name` (`V`, or a row `V[0]` of it)
/// that the definition being read imports, under its package's qualified key
/// (`p::V[0][index]`). See `imported_item`.
pub(super) fn imported_array_element<P: ParamLookup>(
    name: &str,
    index: i64,
    params: &P,
) -> Option<Value> {
    let (root, rows) = name.split_at(name.find('[').unwrap_or(name.len()));
    imported_item(root, &format!("{rows}[{index}]"), params)
}

/// §26.3: the parameter `name` that the definition being read imports, under
/// its package's qualified key (`p::NA`). See `imported_item`.
pub(super) fn imported_parameter<P: ParamLookup>(name: &str, params: &P) -> Option<Value> {
    imported_item(name, "", params)
}

/// §26.3: `root` followed by `selects` (`""`, or `[0][3]` for an array
/// element) as the definition being read imports it, under its package's
/// qualified key. An explicit `import p::root` names the package; otherwise
/// exactly one of the wildcard-imported packages must declare it. The
/// innermost definition that imports it decides, from the one that wrote the
/// expression outward (`ImportScope`).
fn imported_item<P: ParamLookup>(root: &str, selects: &str, params: &P) -> Option<Value> {
    imported_from(root, selects, params).map(|(_, value)| value)
}

/// §26.3: the package that the definition being read imports the parameter
/// `name` from. See `imported_item`.
pub(super) fn param_import_package<P: ParamLookup>(name: &str, params: &P) -> Option<String> {
    imported_from(name, "", params).map(|(pkg, _)| pkg)
}

fn imported_from<P: ParamLookup>(
    root: &str,
    selects: &str,
    params: &P,
) -> Option<(String, Value)> {
    let read = |pkg: &str| {
        let key = format!("{pkg}::{root}{selects}");
        params
            .get(&key)
            .cloned()
            .or_else(|| param_fallback_get(&key))
            .map(|value| (pkg.to_string(), value))
    };
    let map = params
        .as_hashmap_base()
        .map(|m| m as *const HashMap<String, Value> as usize);
    let scopes = IMPORT_SCOPE_TLS.with(|s| s.borrow().clone());
    // Evaluated against an instance's parent map: the parent (the entry
    // before it, or the top) wrote it.
    let end = scopes
        .iter()
        .rposition(|(_, parent)| map == Some(*parent))
        .unwrap_or(scopes.len());
    for (def, _) in scopes[..end].iter().rev() {
        let Some(imports) = DEF_IMPORTS_TLS.with(|c| c.borrow().get(def).cloned()) else {
            continue;
        };
        if let Some((pkg, _)) = imports
            .iter()
            .find(|(_, item)| item.as_deref() == Some(root))
        {
            return read(pkg);
        }
        let mut found = imports
            .iter()
            .filter(|(_, item)| item.is_none())
            .filter_map(|(pkg, _)| read(pkg));
        if let Some(value) = found.next() {
            return found.next().is_none().then_some(value);
        }
    }
    None
}

/// Fold a bare alias into the global parameter fallback so an inlined
/// submodule's const-eval (`localparam X = PW`, an unpacked `[N]` dimension)
/// can resolve a package parameter its OWN `import P::*` brings in. The
/// fallback snapshot is taken from the top/$unit params before inlining;
/// module-scope imports bind only later (during inlining), so their aliases
/// must be added here to reach the const-eval that reads via
/// `param_fallback_get`.
pub(super) fn param_fallback_set(name: &str, v: &Value) {
    PARAM_FALLBACK_TLS.with(|c| {
        let mut c = c.borrow_mut();
        if !c.contains_key(name) {
            c.insert(name.to_string(), v.clone());
        }
    });
}

/// Record a struct param/localparam's packed field layout for const-eval
/// member selects (`s.field`). Keyed by bare name; later registrations win
/// (matches `packed_struct_fields`).
pub(super) fn tls_register_struct_layout(name: &str, fields: &[(String, u32, u32)]) {
    STRUCT_FIELDS_TLS.with(|c| {
        c.borrow_mut().insert(name.to_string(), fields.to_vec());
    });
}

/// Root parameter and dotted field path of a const select base.
/// An index is the element (`OUTERS[0].rsp` keeps layout `OUTERS`, path `rsp`).
pub(super) fn const_struct_select_root(expr: &Expression) -> Option<(String, String)> {
    // Package and instance prefixes are part of the array's registered key.
    // Resolve that key before interpreting a suffix as a struct member.
    let mut keys = Vec::new();
    const_index_base_keys::<HashMap<String, Value>>(expr, None, &mut keys);
    if let Some(root) = STRUCT_FIELDS_TLS.with(|c| {
        let map = c.borrow();
        keys.into_iter().find(|key| map.contains_key(key))
    }) {
        return Some((root, String::new()));
    }
    match &expr.kind {
        ExprKind::Paren(inner) => const_struct_select_root(inner),
        ExprKind::Index { expr, .. } => const_struct_select_root(expr),
        ExprKind::Ident(bx_ident) => { let h = &**bx_ident;
            let root = h.path.first()?.name.name.clone();
            let prefix = h.path[1..]
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join(".");
            Some((root, prefix))
        }
        ExprKind::MemberAccess(bx_member_access) => {let (expr, member) = (&bx_member_access.expr, &bx_member_access.member);
            let (root, prefix) = const_struct_select_root(expr)?;
            let path = if prefix.is_empty() {
                member.name.clone()
            } else {
                format!("{prefix}.{}", member.name)
            };
            Some((root, path))
        }
        _ => None,
    }
}

/// `(offset within the evaluated base, width)` of `member` (§7.2.2).
/// Nested paths are stored on the root (`rsp.accept`); the offset is relative
/// to the prefix already sliced into the base value.
pub(super) fn const_struct_field_in_base(base: &Expression, member: &str) -> Option<(u32, u32)> {
    if let ExprKind::Ident(bx_ident1) = &base.kind
        && (&**bx_ident1).path.len() == 1
        && (&**bx_ident1).path[0].selects.is_empty()
    { let h = &**bx_ident1;
        return STRUCT_FIELDS_TLS.with(|c| {
            c.borrow().get(&h.path[0].name.name).and_then(|fields| {
                fields
                    .iter()
                    .find(|(name, _, _)| name == member)
                    .map(|(_, offset, width)| (*offset, *width))
            })
        });
    }
    let (root, prefix) = const_struct_select_root(base)?;
    let full = if prefix.is_empty() {
        member.to_string()
    } else {
        format!("{prefix}.{member}")
    };
    STRUCT_FIELDS_TLS.with(|c| {
        let map = c.borrow();
        let layout = map.get(&root)?;
        let (abs, w) = layout
            .iter()
            .find(|(f, _, _)| f == &full)
            .map(|(_, o, w)| (*o, *w))?;
        if prefix.is_empty() {
            return Some((abs, w));
        }
        let poff = layout
            .iter()
            .find(|(f, _, _)| f == &prefix)
            .map(|(_, o, _)| *o)?;
        abs.checked_sub(poff).map(|rel| (rel, w))
    })
}

/// Record a packed-array parameter's element width for const-eval index selects
/// (`a[i]`).
pub(super) fn tls_register_string_param(name: &str) {
    STRING_PARAMS_TLS.with(|c| {
        c.borrow_mut().insert(name.to_string());
    });
    tls_mark_scope_string_param(name);
}

pub(super) fn tls_is_string_param(name: &str) -> bool {
    STRING_PARAMS_TLS.with(|c| c.borrow().contains(name))
}

/// While alive, bare names are read in the parameter declarations of a
/// package (`declared_param`).
pub(super) struct ParamPackage(Option<String>);

impl ParamPackage {
    pub(super) fn enter(package: &str) -> Self {
        Self(PARAM_PACKAGE_TLS.with(|c| c.replace(Some(package.to_string()))))
    }
}

impl Drop for ParamPackage {
    fn drop(&mut self) {
        PARAM_PACKAGE_TLS.with(|c| *c.borrow_mut() = self.0.take());
    }
}

/// §6.16, §6.18: `name`, declared in the scope being read, is a `string`
/// parameter. For a type that names a typedef of `string`, which the
/// declaration scan in `register_definition_params` cannot resolve.
pub(super) fn tls_mark_scope_string_param(name: &str) {
    let def = scope_definition(None);
    DEF_PARAMS_TLS.with(|c| {
        c.borrow_mut()
            .entry(def)
            .or_default()
            .insert(name.to_string(), true);
    });
}

/// §6.16: record the parameters each definition declares, and which of them
/// are declared `string`, before any of them elaborates. An instance's
/// parameters fold through several paths, so recording them where they are
/// evaluated missed an instance's own `localparam byte D = Q[2]`.
pub(super) fn register_definition_params<'a, 'd: 'a>(
    top: &str,
    defs: impl Iterator<Item = &'a Definition<'d>>,
) {
    // Every call is a new design (or the same one again): drop the last
    // one's declarations, which may reuse these definition names.
    TOP_DEF_TLS.with(|c| *c.borrow_mut() = top.to_string());
    DEF_PARAMS_TLS.with(|c| c.borrow_mut().clear());
    PKG_STRING_PARAMS_TLS.with(|c| c.borrow_mut().clear());
    DEF_TYPED_PARAMS_TLS.with(|c| c.borrow_mut().clear());
    let record_type = |scope: String, dt: &DataType| {
        if matches!(dt, DataType::TypeReference { .. } | DataType::Enum(_)) {
            DEF_TYPED_PARAMS_TLS.with(|c| c.borrow_mut().insert(scope, dt.clone()));
        }
    };
    let is_string = |dt: &DataType| matches!(dt, DataType::Simple { kind: SimpleType::String, .. });
    for def in defs {
        if let Definition::Package(p) = def {
            for item in &p.items {
                if let crate::ast::decl::PackageItem::Parameter(pd) = item
                    && let ParameterKind::Data { data_type, assignments } = &pd.kind
                {
                    for a in assignments {
                        record_type(format!("{}::{}", p.name.name, a.name.name), data_type);
                    }
                    if !is_string(data_type) {
                        continue;
                    }
                    PKG_STRING_PARAMS_TLS.with(|c| {
                        let mut c = c.borrow_mut();
                        for a in assignments {
                            c.insert(format!("{}::{}", p.name.name, a.name.name));
                        }
                    });
                }
            }
            continue;
        }
        let mut own: HashMap<String, bool> = HashMap::default();
        let body = def.items().iter().filter_map(|item| match item {
            ModuleItem::ParameterDeclaration(pd) | ModuleItem::LocalparamDeclaration(pd) => {
                Some(pd)
            }
            _ => None,
        });
        for pd in def.params().iter().chain(body) {
            if let ParameterKind::Data { data_type, assignments } = &pd.kind {
                for a in assignments {
                    record_type(format!("{}.{}", def.name(), a.name.name), data_type);
                    *own.entry(a.name.name.clone()).or_default() |= is_string(data_type);
                }
            }
        }
        DEF_PARAMS_TLS.with(|c| {
            let mut c = c.borrow_mut();
            let entry = c.entry(def.name().to_string()).or_default();
            for (name, s) in own {
                *entry.entry(name).or_default() |= s;
            }
        });
    }
}

/// §26.3: the definition that wrote an expression evaluated against
/// `params`: the innermost definition being read, or its parent when the
/// map is that parent's (an instance's `#(...)` overrides), as in
/// `imported_item`; the top definition outside every instance.
fn scope_definition(params: Option<usize>) -> String {
    IMPORT_SCOPE_TLS.with(|s| {
        let scopes = s.borrow();
        let end = scopes
            .iter()
            .rposition(|(_, parent)| params == Some(*parent))
            .unwrap_or(scopes.len());
        match end.checked_sub(1) {
            Some(i) => scopes[i].0.clone(),
            None => TOP_DEF_TLS.with(|t| t.borrow().clone()),
        }
    })
}

/// §6.16: whether `base` names a `string` parameter (`P`, `pkg::P`), so that
/// `base[i]` selects a character, not a bit of the stored vector. A bare
/// name is answered by the definition that wrote the expression when it
/// declares that parameter, so a vector parameter keeps its bit select when
/// another module has a `string` parameter of the same name. Otherwise it
/// may name a package's parameter (`import p::*`).
pub(super) fn names_string_param<P: ParamLookup + ?Sized>(base: &Expression, params: &P) -> bool {
    declared_param(
        base,
        params,
        |name| CONST_FN_STRING_LOCALS.with(|c| c.borrow().contains(name)).then_some(true),
        |def, name| {
            DEF_PARAMS_TLS.with(|c| c.borrow().get(def).and_then(|ps| ps.get(name).copied()))
        },
        |key| PKG_STRING_PARAMS_TLS.with(|c| c.borrow().contains(key)).then_some(true),
    ) == Some(true)
}

/// §6.19.5: the enumeration type of the parameter `base` names, by the same
/// scope rules as `names_string_param`.
pub(super) fn enum_param_type<P: ParamLookup + ?Sized>(
    base: &Expression,
    params: &P,
    types: Option<&SharedMap<DataType>>,
) -> Option<DataType> {
    let declared = declared_param(
        base,
        params,
        |_| None,
        |def, name| {
            DEF_TYPED_PARAMS_TLS.with(|c| c.borrow().get(&format!("{def}.{name}")).cloned())
        },
        |key| DEF_TYPED_PARAMS_TLS.with(|c| c.borrow().get(key).cloned()),
    )?;
    let resolve = |types: &SharedMap<DataType>| {
        let ty = resolve_typedef_chain(&declared, types);
        matches!(ty, DataType::Enum(_)).then(|| ty.clone())
    };
    types
        .and_then(resolve)
        .or_else(|| TYPEDEF_TYPES_TLS.with(|c| c.borrow().as_ref().and_then(resolve)))
        .or_else(|| matches!(declared, DataType::Enum(_)).then(|| declared.clone()))
}

/// §6.23 `type(base)`: the declared type that the parameter `base` names,
/// typedef-expanded via the TLS tables, by the same scope rules as
/// `enum_param_type`. Returns the resolved concrete type (not just enums),
/// for building the canonical per-type key.
pub(super) fn const_declared_type<P: ParamLookup + ?Sized>(
    base: &Expression,
    params: &P,
) -> Option<DataType> {
    let declared = declared_param(
        base,
        params,
        |_| None,
        |def, name| {
            DEF_TYPED_PARAMS_TLS.with(|c| c.borrow().get(&format!("{def}.{name}")).cloned())
        },
        |key| DEF_TYPED_PARAMS_TLS.with(|c| c.borrow().get(key).cloned()),
    )?;
    let resolve = |types: &SharedMap<DataType>| {
        let ty = resolve_typedef_chain(&declared, types);
        if std::ptr::eq(ty, &declared) {
            None
        } else {
            Some(ty.clone())
        }
    };
    TYPEDEF_TYPES_TLS
        .with(|c| c.borrow().as_ref().and_then(resolve))
        .or(Some(declared))
}

/// What `own(definition, name)` and `in_package("pkg::name")` record about
/// the parameter `base` names (`P`, `pkg::P`), by the definition that wrote
/// the expression, then by its imports (§26.3).
fn declared_param<P: ParamLookup + ?Sized, T>(
    base: &Expression,
    params: &P,
    local: impl Fn(&str) -> Option<T>,
    own: impl Fn(&str, &str) -> Option<T>,
    in_package: impl Fn(&str) -> Option<T>,
) -> Option<T> {
    match &base.kind {
        ExprKind::Ident(h) if h.root.is_none() && h.path.iter().all(|s| s.selects.is_empty()) => {
            match h.path.as_slice() {
                [pkg, name] => in_package(&format!("{}::{}", pkg.name.name, name.name.name)),
                [name] => {
                    let name = name.name.name.as_str();
                    let map = params
                        .as_hashmap_base()
                        .map(|m| m as *const HashMap<String, Value> as usize);
                    // A local of the constant function being evaluated.
                    if let Some(found) = local(name) {
                        return Some(found);
                    }
                    // In a package's own parameter declarations.
                    let package = PARAM_PACKAGE_TLS.with(|c| c.borrow().clone());
                    if let Some(found) =
                        package.and_then(|pkg| in_package(&format!("{pkg}::{name}")))
                    {
                        return Some(found);
                    }
                    own(&scope_definition(map), name).or_else(|| {
                        DEF_IMPORTS_TLS.with(|imports| {
                            let imports = imports.borrow();
                            let imports = imports.get(&scope_definition(map))?;
                            if let Some((pkg, _)) = imports
                                .iter()
                                .find(|(_, item)| item.as_deref() == Some(name))
                            {
                                return in_package(&format!("{pkg}::{name}"));
                            }
                            let mut matches = imports
                                .iter()
                                .filter(|(_, item)| item.is_none())
                                .filter_map(|(pkg, _)| {
                                    let key = format!("{pkg}::{name}");
                                    let declared = in_package(&key);
                                    (declared.is_some()
                                        || params.get(&key).is_some()
                                        || param_fallback_get(&key).is_some())
                                        .then_some(declared)
                                });
                            let first = matches.next()?;
                            if matches.next().is_some() { None } else { first }
                        })
                    })
                }
                _ => None,
            }
        }
        // `pkg::P` parses as a member access of the package name.
        ExprKind::MemberAccess(access) => match &access.expr.kind {
            ExprKind::Ident(h)
                if h.root.is_none() && h.path.len() == 1 && h.path[0].selects.is_empty() =>
            {
                in_package(&format!("{}::{}", h.path[0].name.name, access.member.name))
            }
            _ => None,
        },
        _ => None,
    }
}

/// §6.16: character `index` of a `string` parameter's value: a `byte`, 0 when
/// the index is out of range or unknown.
pub(super) fn string_param_char(value: &Value, index: Option<i64>) -> Value {
    let text = value.sv_string_bytes_cow();
    let ch = index
        .and_then(|i| usize::try_from(i).ok())
        .and_then(|i| text.get(i).copied())
        .unwrap_or(0);
    let mut v = Value::from_u64(u64::from(ch), 8);
    v.is_signed = true;
    v
}

pub(super) fn tls_register_elem_w(name: &str, elem_w: u32) {
    if elem_w == 0 {
        return;
    }
    PACKED_ELEM_W_TLS.with(|c| {
        c.borrow_mut().insert(name.to_string(), elem_w);
    });
}

pub(super) fn tls_register_elem_msb0(name: &str) {
    PACKED_ELEM_MSB0_TLS.with(|c| {
        c.borrow_mut().insert(name.to_string());
    });
}

/// Record (or, for 0, forget) the lowest index of `name`'s outermost packed
/// range; returns the previous entry.
pub(super) fn tls_register_elem_low(name: &str, low: i64) -> Option<i64> {
    PACKED_ELEM_LOW_TLS.with(|c| {
        let mut map = c.borrow_mut();
        if low != 0 {
            map.insert(name.to_string(), low)
        } else {
            map.remove(name)
        }
    })
}

/// The bounds of every packed dimension of `dt`, outermost first, and the
/// width of what they hold.
fn packed_dims_shape(
    dt: &DataType,
    params: &dyn ParamLookup,
    typedef_types: &HashMap<String, DataType>,
) -> Option<(Vec<(i64, i64)>, u32)> {
    packed_struct_array_info_env(dt, params, typedef_types)
        .and_then(|(dims, elem)| {
            let leaf = typedefs_snapshot(|td| resolve_type_width_env(&elem, Some(&params), td));
            (leaf > 0).then_some((dims, leaf))
        })
        .or_else(|| {
            let (dims, leaf) = packed_pattern_shape(dt, params, typedef_types)?;
            let mut out = Vec::with_capacity(dims.len());
            for d in &dims {
                let PackedDimension::Range { left, right, .. } = d else {
                    return None;
                };
                out.push((
                    const_eval_i64_with_params_env(left, Some(&params))?,
                    const_eval_i64_with_params_env(right, Some(&params))?,
                ));
            }
            Some((out, leaf.max(1)))
        })
}

/// §7.4.1: the layout (see `packed_select_layout`) that a select under
/// `depth` other selects finds in a parameter's value, when the value still
/// carries the declared type as a cast (`body_const_params`).
fn cast_select_layout(
    root: &Expression,
    depth: usize,
    params: &dyn ParamLookup,
) -> Option<(u32, bool, i64)> {
    let ExprKind::SystemCall(call) = &root.kind else {
        return None;
    };
    let ExprKind::TypeLiteral(dt) = &call.args.first()?.kind else {
        return None;
    };
    if call.name != "$__xz_type_cast" {
        return None;
    }
    let types = TYPEDEF_TYPES_TLS.with(|c| c.borrow().clone());
    let (dims, leaf) = match &types {
        Some(types) => packed_dims_shape(dt, params, types),
        None => packed_dims_shape(dt, params, &HashMap::default()),
    }?;
    let &(l, r) = dims.get(depth)?;
    let mut width = leaf;
    for (l, r) in &dims[depth + 1..] {
        width = width.checked_mul(u32::try_from((l - r).unsigned_abs() + 1).ok()?)?;
    }
    Some((width, l < r, l.min(r)))
}

/// Record the packed dimensions of `dt` below its outermost one for `name`
/// (see `PACKED_ELEM_INNER_TLS`); a type with one packed dimension clears it.
pub(super) fn tls_register_elem_inner(
    name: &str,
    dt: &DataType,
    params: &dyn ParamLookup,
    typedef_types: &HashMap<String, DataType>,
) {
    let shape = packed_dims_shape(dt, params, typedef_types);
    let mut inner = Vec::new();
    if let Some((dims, leaf)) = shape {
        let mut ew = leaf;
        for (l, r) in dims.iter().skip(1).rev() {
            inner.push((ew, l < r, *l.min(r)));
            ew = ew.saturating_mul(((l - r).unsigned_abs() + 1) as u32);
        }
        inner.reverse();
    }
    PACKED_ELEM_INNER_TLS.with(|c| {
        let mut map = c.borrow_mut();
        if inner.is_empty() {
            map.remove(name);
        } else {
            map.insert(name.to_string(), inner);
        }
    });
}

/// Bit offset of element `idx` in a `width`-bit packed array whose elements
/// are `ew` bits: the left bound of the range is the most significant
/// element (§7.4.1), and `low` is the range's lowest index. `None` when the
/// index is outside the range.
pub(super) fn packed_elem_slot_lo(
    width: u32,
    ew: u32,
    msb0: bool,
    low: i64,
    idx: i64,
) -> Option<u32> {
    if ew == 0 || width < ew {
        return None;
    }
    let n = (width / ew) as i64;
    let rel = idx.checked_sub(low)?;
    if rel < 0 || rel >= n {
        return None;
    }
    let slot = if msb0 { n - 1 - rel } else { rel };
    Some(slot as u32 * ew)
}

/// Outermost element of a packed array: its width, and whether index 0 sits
/// in the MS bits (`[0:N]`, not `[N:0]`). A plain bit vector (element width
/// 1) is left to the bit-select path.
pub(super) fn packed_outer_elem(
    dt: &DataType,
    params: &dyn ParamLookup,
    typedef_types: &HashMap<String, DataType>,
) -> Option<(u32, bool, i64)> {
    // §7.4.1: a packed array of packed structures or unions; its element is
    // the whole structure.
    if let Some((dims, elem)) = packed_struct_array_info_env(dt, params, typedef_types) {
        let mut ew = typedefs_snapshot(|td| resolve_type_width_env(&elem, Some(&params), td));
        if ew == 0 {
            return None;
        }
        for (l, r) in dims.iter().skip(1) {
            ew = ew.checked_mul(((l - r).unsigned_abs() + 1) as u32)?;
        }
        let (l, r) = *dims.first()?;
        return Some((ew, l < r, l.min(r)));
    }
    let (dims, leaf) = packed_pattern_shape(dt, params, typedef_types)?;
    let outer = dims.first()?;
    let bounds = |d: &PackedDimension| -> Option<(i64, i64)> {
        let PackedDimension::Range { left, right, .. } = d else {
            return None;
        };
        Some((
            const_eval_i64_with_params_env(left, Some(&params))?,
            const_eval_i64_with_params_env(right, Some(&params))?,
        ))
    };
    let mut ew = leaf.max(1);
    for d in dims.iter().skip(1) {
        let (l, r) = bounds(d)?;
        ew = ew.checked_mul(((l - r).unsigned_abs() + 1) as u32)?;
    }
    let (l, r) = bounds(outer)?;
    if ew <= 1 {
        // A one-bit element is a bit-select. `[N-1:0]` already numbers bit 0
        // from the LSB. `[0:N]` numbers bit 0 from the MSB — fpnew's format
        // masks are declared that way, and reading bit 0 turned FP32 off.
        if l < r {
            return Some((1, true, l));
        }
        return None;
    }
    Some((ew, l < r, l.min(r)))
}

/// `P.Field[i]` on a packed-array member. The field select yields the array
/// value; the index has to take one element, not one bit, and `[0:N]` keeps
/// element 0 at the top of that value.
pub(super) fn register_struct_member_elem_widths(
    param: &str,
    dt: &DataType,
    params: &HashMap<String, Value>,
    typedef_types: &HashMap<String, DataType>,
) {
    let resolved = resolve_typedef_chain(dt, typedef_types).clone();
    let DataType::Struct(su) = resolved else {
        return;
    };
    for member in &su.members {
        let Some((ew, msb0, low)) = packed_outer_elem(&member.data_type, params, typedef_types)
        else {
            continue;
        };
        for decl in &member.declarators {
            let key = format!("{param}.{}", decl.name.name);
            tls_register_elem_w(&key, ew);
            tls_register_elem_low(&key, low);
            tls_register_elem_inner(&key, &member.data_type, params, typedef_types);
            if msb0 {
                tls_register_elem_msb0(&key);
            }
        }
    }
}

/// The registered layout of the packed-array elements that `base[i]`
/// selects: (element width, whether index 0 sits in the MS bits, lowest
/// index). Under `M[i][j]` (`base` itself an element select of a
/// multi-dimensional packed parameter) it is the next dimension's layout.
fn packed_select_layout<P: ParamLookup>(base: &Expression, params: &P) -> Option<(u32, bool, i64)> {
    // §7.4.1: `M[i][j]` — `base` is itself an element select of a
    // multi-dimensional packed parameter; this select takes one element of
    // the next dimension out of the value the selects before it produced.
    let mut root = base;
    let mut depth = 0usize;
    loop {
        match &root.kind {
            ExprKind::Paren(inner) => root = inner,
            ExprKind::Index { expr, .. } => {
                depth += 1;
                root = expr;
            }
            _ => break,
        }
    }
    if let Some(layout) = cast_select_layout(root, depth, params) {
        return Some(layout);
    }
    if depth > 0 {
        let mut keys = Vec::new();
        if let Some(path) = const_parameter_path(root, Some(params)) {
            keys.push(path);
        }
        const_index_base_keys(root, Some(params), &mut keys);
        let level = PACKED_ELEM_INNER_TLS.with(|c| {
            let map = c.borrow();
            keys.iter()
                .find_map(|k| map.get(k))
                .and_then(|levels| levels.get(depth - 1).copied())
        });
        if level.is_some() {
            return level;
        }
    }
    let mut keys = Vec::new();
    if let Some(path) = const_parameter_path(base, Some(params)) {
        keys.push(path);
    }
    const_index_base_keys(base, Some(params), &mut keys);
    PACKED_ELEM_W_TLS.with(|widths| {
        let widths = widths.borrow();
        PACKED_ELEM_MSB0_TLS.with(|msb| {
            let msb = msb.borrow();
            keys.into_iter().find_map(|k| {
                let ew = *widths.get(&k)?;
                let low = PACKED_ELEM_LOW_TLS.with(|c| c.borrow().get(&k).copied());
                Some((ew, msb.contains(&k), low.unwrap_or(0)))
            })
        })
    })
}

/// Element `idx` of a packed-array value whose element width was registered
/// for `base` (`Implementation.UnitTypes[opgrp]`). `[0:N]` keeps element 0 in
/// the MS bits; `[N:0]` keeps it at the LSB.
pub(super) fn const_packed_array_elem<P: ParamLookup>(
    base: &Expression,
    base_val: &Value,
    idx: i64,
    params: &P,
) -> Option<Value> {
    let (ew, msb0, low) = packed_select_layout(base, params)?;
    let lo = packed_elem_slot_lo(base_val.width, ew, msb0, low, idx)?;
    Some(base_val.range_select((lo + ew - 1) as usize, lo as usize))
}

/// §7.4.6, §11.5.1: a part-select `P[a:b]` (`P[a+:w]`, `P[a-:w]`) of a
/// multi-dimensional packed parameter selects elements `a`..`b` of the
/// dimension it applies to, each as wide as one element, not bits.
/// `lo_idx`/`hi_idx` are the lowest and highest index selected; `None` when
/// `base` has no registered element layout. Elements outside that layout return X.
pub(super) fn const_packed_array_slice<P: ParamLookup>(
    base: &Expression,
    base_val: &Value,
    lo_idx: i64,
    hi_idx: i64,
    params: &P,
) -> Option<Value> {
    let (ew, msb0, low) = packed_select_layout(base, params)?;
    if ew == 0 || hi_idx < lo_idx {
        return Some(Value::zero(0));
    }
    let count = i128::from(hi_idx) - i128::from(lo_idx) + 1;
    let width = count * i128::from(ew);
    if width > i128::from(Value::MAX_WIDTH) {
        return Some(Value::all_x(base_val.width));
    }

    // Map even out-of-range elements to bit offsets so the signed select
    // preserves the overlap and fills only the missing elements with X.
    let elements = i128::from(base_val.width / ew);
    let first = if msb0 {
        elements - 1 - (i128::from(hi_idx) - i128::from(low))
    } else {
        i128::from(lo_idx) - i128::from(low)
    };
    let bit_lo = first * i128::from(ew);
    let bit_hi = bit_lo + width - 1;
    if bit_hi < 0 || bit_lo >= i128::from(base_val.width) {
        return Some(Value::all_x(width as u32));
    }
    Some(base_val.range_select_signed(bit_hi as i64, bit_lo as i64))
}

/// §7.4.1, §7.2: the packed shape of a port of the module being elaborated,
/// as a variable declaration records it: the element width and dimensions of
/// a packed multi-D or typedef'd array, and the field layout of a packed
/// structure (and of a packed array of one). The packed dims may live on the
/// TYPEDEF (`typedef b_t [0:3] w_t; output w_t o;`): one step of a bare
/// reference, as the DataDeclaration arm takes. A TYPEDEF'd element with
/// declared dims (`output u8_t [0:7] o;`) chains them with the typedef's;
/// unrecorded, the ascending `[0:7]` fell back to [7:0] element order.
pub(super) fn register_port_packed_shape(
    elab: &mut ElaboratedModule,
    name: &str,
    data_type: &DataType,
) {
    if let Some(ew) =
        packed_inner_elem_width(data_type, &elab.parameters, &elab.typedefs).or_else(|| {
            let one = bare_typedef_step(data_type, &elab.typedef_types)?;
            packed_inner_elem_width(&one, &elab.parameters, &elab.typedefs)
        })
    {
        elab.packed_signal_elem_widths
            .entry(name.to_string())
            .or_insert(ew);
    }
    if let Some(fd) = packed_full_dims_of(data_type, &elab.parameters).or_else(|| {
        packed_full_dims_chained(data_type, &elab.parameters, &elab.typedef_types)
    }) {
        elab.packed_full_dims.insert_if_absent(name, || fd);
    }
    if let Some(fields) = packed_struct_field_layout(
        data_type,
        &elab.parameters,
        &elab.typedefs,
        &elab.typedef_types,
    ) && !fields.is_empty()
    {
        // §7.4.1: a packed ARRAY of the struct (`output s_t [0:3] o;`): its
        // dims, the struct the innermost.
        let struct_w = fields.iter().map(|(_, o, w)| o + w).max().unwrap_or(0);
        if let Some(fd) = packed_typedef_array_dims(data_type, struct_w, &elab.parameters) {
            elab.packed_full_dims.insert_if_absent(name, || fd);
        }
        tls_register_struct_layout(name, &fields);
        elab.packed_struct_fields.insert_if_absent(name, || fields);
        // §7.2, §7.4.1: and its members' packed shapes. Unrecorded,
        // `arg.vec[1]` of a `logic [3:0][7:0] vec` member was a one-bit select.
        register_member_packed_meta(elab, name, data_type, None);
    }
}

/// §6.12: `name` is a `shortreal` variable or net, declared directly or
/// through a typedef.
pub(super) fn signal_is_shortreal(elab: &ElaboratedModule, name: &str) -> bool {
    let Some(sig) = elab.signals.get(name).filter(|s| s.is_real) else {
        return false;
    };
    if sig.type_name.as_deref().map(String::as_str) == Some("shortreal") {
        return true;
    }
    elab.var_decl_types
        .get(name)
        .or_else(|| {
            sig.type_name
                .as_ref()
                .and_then(|ty| elab.typedef_types.get(ty.as_str()))
        })
        .is_some_and(|dt| {
            matches!(
                resolve_typedef_chain(dt, &elab.typedef_types),
                DataType::Real {
                    kind: crate::ast::types::RealType::ShortReal,
                    ..
                }
            )
        })
}

/// Runtime twin of `register_packed_array_elem_w`. Const-eval already slices
/// `FP_ENCODINGS[fmt]` via the TLS tables; a function call with a variable
/// index (`fpnew_pkg::bias(src_fmt_q)`, `exp_bits(dst_fmt_q)`) goes through
/// the simulator, which bit-selects unless the parameter is in
/// `packed_signal_elem_widths`. An ascending `[0:N]` array also needs its
/// declared bounds, or index 0 reads the last element.
pub(super) fn register_packed_param_index(
    elab: &mut ElaboratedModule,
    key: &str,
    data_type: &DataType,
    params: Option<&HashMap<String, Value>>,
) {
    let ew = {
        let params = params.unwrap_or(&elab.parameters);
        packed_inner_elem_width(data_type, params, &elab.typedefs).or_else(|| {
            packed_outer_elem(data_type, params, &elab.typedef_types)
                .map(|(ew, _, _)| ew)
                .filter(|ew| *ew > 1)
        })
    };
    let fdims = {
        let params = params.unwrap_or(&elab.parameters);
        packed_struct_array_info(data_type, params, &elab.typedef_types)
            .map(|(dims, _)| dims)
            .or_else(|| packed_full_dims_chained(data_type, params, &elab.typedef_types))
            .or_else(|| packed_full_dims_of(data_type, params))
            .or_else(|| {
                // A typedef'd enum or mask (`unit_type_t [0:4]`, `logic [0:4]`)
                // keeps its range on the typedef. A lone normalized `[N-1:0]`
                // stays unrecorded; `packed_full_dims_of` already declined it.
                let (dims, _) = packed_pattern_shape(data_type, params, &elab.typedef_types)?;
                let mut out = Vec::with_capacity(dims.len());
                for d in &dims {
                    let PackedDimension::Range { left, right, .. } = d else {
                        return None;
                    };
                    out.push((
                        const_eval_i64_with_params(left, Some(params))?,
                        const_eval_i64_with_params(right, Some(params))?,
                    ));
                }
                if out.len() == 1 {
                    let (l, r) = out[0];
                    if r == 0 && l >= 0 {
                        return None;
                    }
                }
                Some(out)
            })
    };
    if let Some(ew) = ew.filter(|ew| *ew > 0) {
        elab.packed_signal_elem_widths.insert(key.to_string(), ew);
    }
    if let Some(fdims) = fdims {
        elab.packed_full_dims.insert(key.to_string(), fdims);
    }
}

/// If `dt` is a packed array of a named type (`T [hi:lo]…`, e.g. black-parrot's
/// `bp_proc_param_s [max_cfgs-1:0] all_cfgs_gp`), register the element width
/// `$bits(T)` so const-eval `name[i]` can slice one element. No-op otherwise.
pub(super) fn register_packed_array_elem_w(
    name: &str,
    dt: &DataType,
    typedefs: &HashMap<String, u32>,
    params: &HashMap<String, Value>,
) {
    if let DataType::TypeReference {
        name: tn,
        dimensions,
        ..
    } = dt
    {
        if !dimensions.is_empty() {
            let ew = typedefs
                .get(&tn.name.name)
                .copied()
                .filter(|w| *w > 1)
                .or_else(|| {
                    let mut elem = dt.clone();
                    if let DataType::TypeReference { dimensions, .. } = &mut elem {
                        dimensions.clear();
                    }
                    let w = resolve_type_width(&elem, Some(params), Some(typedefs));
                    (w > 1).then_some(w)
                });
            if let Some(ew) = ew {
                tls_register_elem_w(name, ew);
            }
            // `[0:N]` keeps element 0 in the MS bits. The width registration
            // above sliced from the LSB, so `FP_ENCODINGS[FP32]` read the
            // last encoding (16) instead of `{8,23}` (32).
            if let Some(PackedDimension::Range { left, right, .. }) = dimensions.first()
                && let Some(l) = const_eval_i64_with_params(left, Some(params))
                && let Some(r) = const_eval_i64_with_params(right, Some(params))
            {
                tls_register_elem_low(name, l.min(r));
                if l < r {
                    tls_register_elem_msb0(name);
                }
            }
        }
    }
}

/// Collect `name → declared DataType` for a module's ANSI ports and its
/// body variable/net declarations. Used to size `$bits(<port>.<member>)` in a
/// SUB-module's own body localparam, where the elaborated signal table does not
/// yet hold the sub-module's names — the width has to come from the
/// declarations themselves.
/// `elem_out` receives declarators that carry UNPACKED dimensions, mapped to
/// their ELEMENT type — `logic [3:0] arr [4]` gives `arr → logic [3:0]`, which
/// is what `$bits(arr[1])` needs. Those are kept apart from `out` because
/// `$bits(arr)` is the whole array, not one element.
pub(super) fn collect_declared_types(
    ports: &PortList,
    items: &[ModuleItem],
    out: &mut HashMap<String, DataType>,
    elem_out: &mut HashMap<String, DataType>,
) {
    if let PortList::Ansi(ps) = ports {
        for p in ps {
            if let Some(dt) = &p.data_type {
                let target = if p.dimensions.is_empty() {
                    &mut *out
                } else {
                    &mut *elem_out
                };
                target
                    .entry(p.name.name.clone())
                    .or_insert_with(|| dt.clone());
            }
        }
    }
    for item in items {
        if let ModuleItem::DataDeclaration(vd) = item {
            for d in &vd.declarators {
                let target = if d.dimensions.is_empty() {
                    &mut *out
                } else {
                    &mut *elem_out
                };
                target
                    .entry(d.name.name.clone())
                    .or_insert_with(|| vd.data_type.clone());
            }
        }
    }
}

/// `$bits(<expr>)` sized purely from DECLARED types (no signal table). Mirrors
/// `bits_of_signal_expr` for the sub-module-body case.
fn bits_from_declared_types(
    arg: &Expression,
    decls: &HashMap<String, DataType>,
    elem_decls: &HashMap<String, DataType>,
    params: &HashMap<String, Value>,
    typedefs: &HashMap<String, u32>,
    typedef_types: &HashMap<String, DataType>,
) -> Option<u32> {
    if let ExprKind::SystemCall(bx_system_call) = &arg.kind {let (name, args) = (&bx_system_call.name, &bx_system_call.args);
        if (name == "$unsigned" || name == "$signed") && args.len() == 1 {
            return bits_from_declared_types(
                &args[0],
                decls,
                elem_decls,
                params,
                typedefs,
                typedef_types,
            );
        }
        return None;
    }
    // §11.4.12, §20.6.2: a concatenation is as wide as its operands together
    // (`$bits({r_i.fips, r_i.bus})` of a struct port), a replication that
    // many times over.
    let operands = match &arg.kind {
        ExprKind::Concatenation(parts) => Some((parts, 1)),
        ExprKind::Replication(bx_replication) => { let (count, exprs) = (&bx_replication.count, &bx_replication.exprs); Some((
            exprs,
            u32::try_from(const_eval_i64_with_params(count, Some(params))?).ok()?,
        )) },
        _ => None,
    };
    if let Some((parts, count)) = operands {
        let one = parts.iter().try_fold(0u32, |total, part| {
            let width = decl_select_bits(part, Some(params))
                .or_else(|| decl_member_bits(part, Some(params)))
                .and_then(|bits| u32::try_from(bits).ok())
                .filter(|w| *w > 0)
                .or_else(|| {
                    bits_from_declared_types(
                        part,
                        decls,
                        elem_decls,
                        params,
                        typedefs,
                        typedef_types,
                    )
                })
                .or_else(|| const_self_width(part, params))?;
            total.checked_add(width)
        })?;
        return one.checked_mul(count).filter(|w| *w > 0);
    }
    let (base, steps) = decl_select_chain(arg, params)?;
    if params.contains_key(&base) || typedefs.contains_key(&base) {
        return None;
    }
    // `arr[i]`, `arr[i].member` on an unpacked array start from the ELEMENT
    // type; `$bits(arr)` is the whole array, not modelled here.
    let (mut dt, steps) = match (elem_decls.get(&base), steps.first()) {
        (Some(elem), Some(DeclSelect::Element)) => (elem.clone(), &steps[1..]),
        (Some(_), _) => return None,
        (None, _) => (decls.get(&base)?.clone(), &steps[..]),
    };
    // §7.2, §7.4.5, §7.4.6: a member select takes the member's declared
    // type, an element select of a packed dimension drops it, and a final
    // part-select keeps that many elements of it (`k_i.key[0]`,
    // `r_i.bus[7:0]`, `r_a[1].bus`, `r_p[1].ack`).
    let mut elements = None;
    for step in steps {
        if elements.is_some() {
            // A select after a part-select indexes the slice; not modelled.
            return None;
        }
        dt = match step {
            DeclSelect::Member(name) => {
                member_path_type(&dt, std::slice::from_ref(name), typedef_types, 0)?
            }
            DeclSelect::Element => drop_packed_dimension(dt, typedef_types)?,
            DeclSelect::Slice(n) => {
                elements = Some(*n);
                drop_packed_dimension(dt, typedef_types)?
            }
        };
    }
    resolve_type_width(&dt, Some(params), Some(typedefs))
        .checked_mul(elements.unwrap_or(1))
        .filter(|w| *w > 0)
}

/// One select applied to a declared variable, in source order.
enum DeclSelect {
    /// `.name`
    Member(String),
    /// `[i]`
    Element,
    /// `[a:b]`, `[i +: n]`, `[i -: n]`: that many elements.
    Slice(u32),
}

/// Split `r_a[1].bus[7:0]` into its base variable and the selects applied
/// to it. The base comes from `flatten_member_chain`, so callers must
/// confirm it names a declaration.
fn decl_select_chain(
    e: &Expression,
    params: &dyn ParamLookup,
) -> Option<(String, Vec<DeclSelect>)> {
    let (inner, step) = match &e.kind {
        // §26.3: `p::t` is what the package `p` declares, not a member of a
        // variable `p`.
        ExprKind::MemberAccess(m) if m.scoped => return None,
        ExprKind::MemberAccess(bx_member_access1) => { let (expr, member) = (&bx_member_access1.expr, &bx_member_access1.member); (expr, DeclSelect::Member(member.name.clone())) },
        ExprKind::Index { expr, .. } => (expr, DeclSelect::Element),
        ExprKind::RangeSelect(bx_range_select) => {let (expr, kind, left, right) = (&bx_range_select.expr, &bx_range_select.kind, &bx_range_select.left, &bx_range_select.right);
            let n = match kind {
                RangeKind::Constant => {
                    let l = const_eval_i64_with_params_env(left, Some(&params))?;
                    let r = const_eval_i64_with_params_env(right, Some(&params))?;
                    (l - r).abs() + 1
                }
                RangeKind::IndexedUp | RangeKind::IndexedDown => {
                    const_eval_i64_with_params_env(right, Some(&params))?
                }
            };
            (expr, DeclSelect::Slice(u32::try_from(n).ok()?))
        }
        _ => {
            return flatten_member_chain(e)
                .map(|(base, path)| (base, path.into_iter().map(DeclSelect::Member).collect()));
        }
    };
    let (base, mut steps) = decl_select_chain(inner, params)?;
    steps.push(step);
    Some((base, steps))
}

/// `dt` without its outermost packed dimension (`logic [1:0][15:0]` to
/// `logic [15:0]`), read through a type name whose own dimensions are used
/// up (`key_t [1:0]`, then `key_t`'s). None for a type that has none.
fn drop_packed_dimension(
    mut dt: DataType,
    typedef_types: &HashMap<String, DataType>,
) -> Option<DataType> {
    for _ in 0..8 {
        match &mut dt {
            DataType::IntegerVector { dimensions, .. }
            | DataType::Implicit { dimensions, .. }
            | DataType::TypeReference { dimensions, .. }
            | DataType::Struct(StructUnionType { dimensions, .. })
                if !dimensions.is_empty() =>
            {
                dimensions.remove(0);
                return Some(dt);
            }
            DataType::TypeReference { name, .. } => {
                dt = typedef_types.get(&name.name.name)?.clone();
            }
            _ => return None,
        }
    }
    None
}

/// §20.6.2, §7.2, §7.4.5: `$bits` of a select of a declared variable, net or
/// port that goes through a member (`rq.aw.id`, `ra[1].ar.size[1:0]`), by its
/// declared type. None when the base is not such a declaration, when a select,
/// a type name or a bound on the way does not resolve, and for a whole
/// unpacked array.
pub(super) fn decl_member_bits<P: ParamLookup>(e: &Expression, params: Option<&P>) -> Option<i64> {
    let empty = HashMap::default();
    let params: &dyn ParamLookup = match params {
        Some(params) => params,
        None => &empty,
    };
    let mut root = e;
    let head = loop {
        root = match &root.kind {
            ExprKind::MemberAccess(m) => &m.expr,
            ExprKind::Index { expr, .. } => expr,
            ExprKind::RangeSelect(part) => &part.expr,
            ExprKind::Ident(h) if h.root.is_none() && !h.path.iter().any(|s| s.scoped) => break h,
            _ => return None,
        };
    };
    // A generate condition holds `rq[0].aw.id` as one path, which
    // `decl_select_chain` takes for a plain name.
    let mut steps = Vec::new();
    for (i, segment) in head.path.iter().enumerate() {
        if i > 0 {
            steps.push(DeclSelect::Member(segment.name.name.clone()));
        }
        steps.extend(segment.selects.iter().map(|_| DeclSelect::Element));
    }
    steps.extend(decl_select_chain(e, params)?.1);
    let name = &head.path.first()?.name.name;
    // A parameter, or a variable of a constant function, hides the scope's.
    let hidden =
        params.contains_key(name) || CONST_FN_ARRAY_LOCALS.with(|c| c.borrow().contains_key(name));
    if hidden || !steps.iter().any(|s| matches!(s, DeclSelect::Member(_))) {
        return None;
    }
    let var = decl_shape_of(name).filter(|var| !var.param)?;
    let own = inline_instance_typedefs(&var.data_type).unwrap_or(var.data_type);
    let (mut dt, mut owner, mut elements) = (own, None, 1);
    // §7.4.5: the unpacked dimensions are indexed first.
    let mut unpacked = var.unpacked.len();
    for (i, step) in steps.iter().enumerate() {
        if unpacked > 0 {
            if !matches!(step, DeclSelect::Element) {
                return None;
            }
            unpacked -= 1;
            continue;
        }
        dt = named_declaration(dt, &mut owner)?;
        dt = match step {
            DeclSelect::Member(name) => {
                let DataType::Struct(su) = &dt else {
                    return None;
                };
                let (member, dimensions) = su.members.iter().find_map(|m| {
                    let d = m.declarators.iter().find(|d| d.name.name == *name)?;
                    Some((&m.data_type, d.dimensions.len()))
                })?;
                unpacked = dimensions;
                member.clone()
            }
            DeclSelect::Element => packed_element(dt)?,
            DeclSelect::Slice(n) if i + 1 == steps.len() => {
                elements = *n;
                packed_element(dt)?
            }
            // A select after a part-select indexes the slice; not modelled.
            DeclSelect::Slice(_) => return None,
        };
    }
    if unpacked > 0 {
        return None;
    }
    let owned = owner
        .as_ref()
        .map(|owner| owner_param_overrides(owner, params));
    let params = StackedParamEnv {
        base: params,
        top: owned.as_ref().unwrap_or(&empty),
    };
    let (dims, width) = match &dt {
        DataType::TypeReference {
            name, dimensions, ..
        } => {
            let sized =
                typedefs_snapshot(|td| lookup_in_package(name, owner.as_deref(), td?).copied());
            let unpacked = TYPEDEF_SHAPES_TLS
                .with(|c| lookup_in_package(name, owner.as_deref(), &c.borrow().1).is_some());
            (&dimensions[..], sized.filter(|_| !unpacked)?)
        }
        DataType::IntegerVector { dimensions, .. } | DataType::Implicit { dimensions, .. } => {
            (&dimensions[..], 1)
        }
        dt => (
            &[][..],
            typedefs_snapshot(|td| resolve_type_width_env(dt, Some(&params), td)),
        ),
    };
    let width = packed_dims_product_const(dims, &params)?.checked_mul(width)?;
    width
        .checked_mul(elements)
        .filter(|w| *w > 0)
        .map(i64::from)
}

/// What an index selects in a packed value of type `dt`: a bit of a structure
/// (§7.2.1), an integer atom type (§6.11.1) or an enumeration, else an element
/// of the outermost dimension.
fn packed_element(dt: DataType) -> Option<DataType> {
    let vector = match &dt {
        DataType::Struct(su) => su.packed && su.dimensions.is_empty(),
        DataType::Enum(of) => of.dimensions.is_empty(),
        DataType::IntegerAtom { .. } => true,
        _ => false,
    };
    if vector {
        return Some(DataType::Implicit {
            signing: None,
            dimensions: Vec::new(),
            span: Span::dummy(),
        });
    }
    drop_packed_dimension(dt, &HashMap::default())
}

/// The entry of `table` for a type name written in the package or class
/// `owner`, whose own types come first (§26.3).
fn lookup_in_package<'a, T>(
    name: &TypeName,
    owner: Option<&str>,
    table: &'a HashMap<String, T>,
) -> Option<&'a T> {
    owner
        .filter(|_| !name.has_scope())
        .and_then(|owner| table.get(&format!("{owner}::{}", name.name.name)))
        .or_else(|| lookup_scoped_type(name, table))
}

/// The declaration that `dt` stands for when it is a type name, up to a name
/// that adds packed dimensions. `owner` is the package or class that `dt` is
/// written in, then the one that the result is written in. None for a name
/// that is not known, and for one of an unpacked array.
fn named_declaration(mut dt: DataType, owner: &mut Option<String>) -> Option<DataType> {
    for _ in 0..64 {
        let next = match &dt {
            DataType::TypeReference {
                name, dimensions, ..
            } if dimensions.is_empty() => {
                let next = TYPEDEF_SHAPES_TLS.with(|c| {
                    let (types, unpacked) = &*c.borrow();
                    let next = lookup_in_package(name, owner.as_deref(), types)?;
                    let fixed = lookup_in_package(name, owner.as_deref(), unpacked).is_none();
                    fixed.then(|| next.clone())
                })?;
                if name.has_scope() {
                    *owner = Some(name.scope_prefix());
                }
                next
            }
            _ => return Some(dt),
        };
        dt = next;
    }
    None
}

/// Rewrite every `$bits(<decl-rooted expr>)` in `e` to a literal, using
/// declared types only.
pub(super) fn prebind_bits_from_declared_types(
    e: &Expression,
    decls: &HashMap<String, DataType>,
    elem_decls: &HashMap<String, DataType>,
    params: &HashMap<String, Value>,
    typedefs: &HashMap<String, u32>,
    typedef_types: &HashMap<String, DataType>,
) -> Expression {
    let mut out = e.clone();
    if let ExprKind::SystemCall(bx_system_call1) = &e.kind {let (name, args) = (&bx_system_call1.name, &bx_system_call1.args);
        if name == "$bits" && args.len() == 1 {
            // §20.6.2: the installed declared shapes know a type parameter's
            // instance binding and every unpacked dimension.
            let from_shape = decl_var_query("$bits", args, Some(params))
                // §7.4.5: an element or slice of a declared variable has the
                // width its selects leave (`pk[2]` of `logic [3:0][1:0]`);
                // the declared-type walk below sized it as one bit.
                .or_else(|| decl_select_bits(&args[0], Some(params)))
                .or_else(|| decl_member_bits(&args[0], Some(params)))
                .and_then(|b| u32::try_from(b).ok())
                .filter(|w| *w > 0);
            if let Some(w) = from_shape.or_else(|| {
                bits_from_declared_types(
                    &args[0],
                    decls,
                    elem_decls,
                    params,
                    typedefs,
                    typedef_types,
                )
            }) {
                out.kind = ExprKind::Number(Box::new(NumberLiteral::Integer {
                    size: None,
                    signed: false,
                    base: crate::ast::expr::NumberBase::Decimal,
                    value: w.to_string(),
                    cached_val: crate::ast::cache::LiteralCache::new(None),
                }));
            }
            return out;
        }
    }
    macro_rules! rb {
        ($x:expr_2021) => {
            prebind_bits_from_declared_types($x, decls, elem_decls, params, typedefs, typedef_types)
        };
    }
    match &mut out.kind {
        ExprKind::Binary { left, right, .. } => {
            **left = rb!(left);
            **right = rb!(right);
        }
        ExprKind::Unary { operand, .. } => {
            **operand = rb!(operand);
        }
        ExprKind::Paren(inner) => {
            **inner = rb!(inner);
        }
        ExprKind::SystemCall(bx_system_call2) => {let args = &mut bx_system_call2.args;
            for a in args.iter_mut() {
                *a = rb!(a);
            }
        }
        _ => {}
    }
    out
}

/// Does this expression mention `$bits` anywhere? Cheap guard so the prebind
/// walk (which clones) only runs for the expressions that need it.
pub(super) fn expr_mentions_bits(e: &Expression) -> bool {
    match &e.kind {
        ExprKind::SystemCall(bx_system_call3) => {let (name, args) = (&bx_system_call3.name, &bx_system_call3.args);
            name == "$bits" || args.iter().any(expr_mentions_bits)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_mentions_bits(left) || expr_mentions_bits(right)
        }
        ExprKind::Unary { operand, .. } => expr_mentions_bits(operand),
        ExprKind::Concatenation(parts) => parts.iter().any(expr_mentions_bits),
        ExprKind::Paren(inner) => expr_mentions_bits(inner),
        _ => false,
    }
}

/// Bit width of a struct/union member PATH (`.w0`, `.w0.a`) starting from the
/// declared type `dt`. A named type is resolved through `typedef_types` so a
/// nested `hidden_field_t` inside a `prebuf_sync_t` can be walked; anonymous
/// inline structs and unions work directly. Returns None the moment the walk
/// cannot be completed, so callers keep whatever behaviour they had.
fn member_path_width(
    dt: &DataType,
    path: &[String],
    params: &HashMap<String, Value>,
    typedefs: &HashMap<String, u32>,
    typedef_types: &HashMap<String, DataType>,
    depth: u32,
) -> Option<u32> {
    let member = member_path_type(dt, path, typedef_types, depth)?;
    // §7.4.2: a packed dimension on the member multiplies its width, which
    // `resolve_type_width` already accounts for.
    Some(resolve_type_width(&member, Some(params), Some(typedefs))).filter(|w| *w > 0)
}

/// The declared type of the struct/union member PATH (`.w0`, `.w0.a`)
/// starting from `dt`, walked as `member_path_width` describes.
fn member_path_type(
    dt: &DataType,
    path: &[String],
    typedef_types: &HashMap<String, DataType>,
    depth: u32,
) -> Option<DataType> {
    if path.is_empty() {
        return Some(dt.clone());
    }
    if depth > 8 {
        return None;
    }
    let resolved: DataType;
    let su = match dt {
        DataType::Struct(su) => su,
        DataType::TypeReference { name, .. } => {
            resolved = typedef_types.get(&name.name.name)?.clone();
            match &resolved {
                DataType::Struct(su) => su,
                _ => return None,
            }
        }
        _ => return None,
    };
    for m in &su.members {
        for d in &m.declarators {
            if d.name.name == path[0] {
                // An unpacked dimension on the declarator would make `$bits`
                // the whole array; not modelled here, so decline rather than
                // report the element width.
                if !d.dimensions.is_empty() {
                    return None;
                }
                return member_path_type(&m.data_type, &path[1..], typedef_types, depth + 1);
            }
        }
    }
    None
}

/// Flatten `a.b.c` into its base identifier and the member names after it.
/// A `::` scope resolution lowers to the same `MemberAccess` node, so callers
/// must confirm the base actually names a signal before trusting the result.
fn flatten_member_chain(e: &Expression) -> Option<(String, Vec<String>)> {
    match &e.kind {
        ExprKind::Ident(bx_ident2) => { let h = &**bx_ident2; Some((h.path.last()?.name.name.clone(), Vec::new())) },
        ExprKind::MemberAccess(bx_member_access2) => {let (expr, member) = (&bx_member_access2.expr, &bx_member_access2.member);
            let (base, mut path) = flatten_member_chain(expr)?;
            path.push(member.name.clone());
            Some((base, path))
        }
        _ => None,
    }
}

/// Rewrite `$bits(<expr>)` to a literal when `<expr>` is rooted at a SIGNAL in
/// the enclosing scope. Const-eval resolves `$bits` of a parameter or a type
/// NAME, but has no signal table, so `$bits` of a plain variable, a port, a
/// struct-member select, a part-select or an element select all fell through to
/// 0 — silently. `#(.W($bits(some_signal)))` then elaborated a port declared
/// `[W-1:0]` as `[-1:0]`, and `localparam L = $bits(port.member)` came back 0,
/// which sized a whole synchronizer bus to nothing and left its output x.
///
/// Parameters and type names are left untouched: `$bits` resolves those itself,
/// and a `pkg::type_t` lowers to the same `MemberAccess` node as a member
/// select, so only a base that really names a signal is rewritten here.
pub(super) fn prebind_bits_of_signals(
    e: &Expression,
    signals: &SharedNameMap<Signal>,
    params: &HashMap<String, Value>,
    prefix: &str,
    typedefs: &HashMap<String, u32>,
    typedef_types: &HashMap<String, DataType>,
    struct_fields: &crate::shared_names::SharedSliceMap<(String, u32, u32)>,
    arrays: &HashMap<String, (i64, i64, u32)>,
) -> Expression {
    let mut out = e.clone();
    if let ExprKind::SystemCall(bx_system_call4) = &e.kind {let (name, args) = (&bx_system_call4.name, &bx_system_call4.args);
        // §20.7: resolve the parent's dimensions before evaluating the
        // override in the child's environment.
        if name == "$size" && let Some(n) = decl_var_query(name, args, Some(params)) {
            out.kind = lsdd_literal(n);
            return out;
        }
        if name == "$bits" && args.len() == 1 {
            // A typedef may be visible only in this generate scope. Freeze its
            // width before the elaborator's type context is discarded (§20.6.2).
            let from_type = flatten_member_chain(&args[0]).and_then(|(base, path)| {
                let mut parts = vec![base];
                parts.extend(path);
                let dotted = parts.join(".");
                if signals.contains_key(&dotted) || params.contains_key(&dotted) {
                    return None;
                }
                // §20.6.2: the width table holds an unpacked typedef's
                // element width; $bits includes all of its dimensions.
                typedef_unpacked_bits(&dotted, Some(params))
                    .or_else(|| typedef_unpacked_bits(&parts.join("::"), Some(params)))
                    .and_then(|w| u32::try_from(w).ok())
                    .or_else(|| {
                        typedefs
                            .get(&dotted)
                            .or_else(|| typedefs.get(&parts.join("::")))
                            .copied()
                    })
            });
            // §7.4.5, §7.2: an element, slice or member of a declared variable
            // (see `decl_select_bits` and `decl_member_bits`) before the
            // signal table's element width.
            let from_shape = decl_select_bits(&args[0], Some(params))
                .or_else(|| decl_member_bits(&args[0], Some(params)))
                .and_then(|b| u32::try_from(b).ok())
                .filter(|w| *w > 0);
            if let Some(w) = from_shape.or(from_type).or_else(|| {
                bits_of_signal_expr(
                    &args[0],
                    signals,
                    params,
                    prefix,
                    typedefs,
                    typedef_types,
                    struct_fields,
                    arrays,
                )
            }) {
                out.kind = ExprKind::Number(Box::new(NumberLiteral::Integer {
                    size: Some(32),
                    signed: true,
                    base: crate::ast::expr::NumberBase::Decimal,
                    value: w.to_string(),
                    cached_val: crate::ast::cache::LiteralCache::new(None),
                }));
            }
            return out;
        }
    }
    // Recurse into the common composite forms so `$bits(sig)-1` works.
    macro_rules! rb {
        ($x:expr_2021) => {
            prebind_bits_of_signals(
                $x,
                signals,
                params,
                prefix,
                typedefs,
                typedef_types,
                struct_fields,
                arrays,
            )
        };
    }
    match &mut out.kind {
        ExprKind::Concatenation(parts) => {
            for part in parts { *part = rb!(part); }
        }
        ExprKind::Binary { left, right, .. } => {
            **left = rb!(left);
            **right = rb!(right);
        }
        ExprKind::Unary { operand, .. } => {
            **operand = rb!(operand);
        }
        ExprKind::Paren(inner) => {
            **inner = rb!(inner);
        }
        ExprKind::SystemCall(bx_system_call5) => {let args = &mut bx_system_call5.args;
            for a in args.iter_mut() {
                *a = rb!(a);
            }
        }
        _ => {}
    }
    out
}

/// `$bits(arg)` where `arg` is rooted at a declared signal, or None when it is
/// not (a parameter, a type name, or anything this cannot size confidently).
#[allow(clippy::too_many_arguments)]
fn bits_of_signal_expr(
    arg: &Expression,
    signals: &SharedNameMap<Signal>,
    params: &HashMap<String, Value>,
    prefix: &str,
    typedefs: &HashMap<String, u32>,
    typedef_types: &HashMap<String, DataType>,
    struct_fields: &crate::shared_names::SharedSliceMap<(String, u32, u32)>,
    arrays: &HashMap<String, (i64, i64, u32)>,
) -> Option<u32> {
    // §11.6: arithmetic and conditional operands use the larger width.
    // A real signal stores a floating value, but contributes 64 bits.
    let width = |e: &Expression| {
        bits_of_signal_expr(e, signals, params, prefix, typedefs, typedef_types, struct_fields, arrays)
            .or_else(|| const_self_width(e, params))
    };
    match &arg.kind {
        ExprKind::Paren(e) => return width(e),
        ExprKind::Binary { op: BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul |
            BinaryOp::Div | BinaryOp::Mod | BinaryOp::BitAnd | BinaryOp::BitOr |
            BinaryOp::BitXor | BinaryOp::BitXnor, left, right } =>
            return Some(width(left)?.max(width(right)?)),
        ExprKind::Conditional { then_expr, else_expr, .. } =>
            return Some(width(then_expr)?.max(width(else_expr)?)),
        _ => {}
    }
    // §20.6.2: a concatenation's width is the sum of its operands.
    // Instance-port substitution can leave operands named by their stored
    // signals or replaced by literals, so check both sources of width.
    if let ExprKind::Concatenation(parts) = &arg.kind {
        return parts.iter().try_fold(0u32, |total, part| {
            let width = decl_select_bits(part, Some(params))
                .or_else(|| decl_member_bits(part, Some(params)))
                .and_then(|bits| u32::try_from(bits).ok())
                .or_else(|| {
                    bits_of_signal_expr(
                        part, signals, params, prefix, typedefs, typedef_types, struct_fields, arrays,
                    )
                })
                .or_else(|| const_self_width(part, params))?;
            total.checked_add(width)
        });
    }
    // `$signed`/`$unsigned` are width-preserving wrappers.
    if let ExprKind::SystemCall(bx_system_call6) = &arg.kind {let (name, args) = (&bx_system_call6.name, &bx_system_call6.args);
        if (name == "$unsigned" || name == "$signed") && args.len() == 1 {
            return bits_of_signal_expr(
                &args[0],
                signals,
                params,
                prefix,
                typedefs,
                typedef_types,
                struct_fields,
                arrays,
            );
        }
        return None;
    }
    // §20.6.2 `$bits(<typedef> [dims])` — `$bits(pkg::t [0:0][1:0])`. A scoped
    // or plain TYPE NAME is not a data-type keyword, so the parser cannot emit
    // a TypeLiteral and produces a RangeSelect chain over the type name
    // instead. It looks exactly like a part-select, and the arm below sized it
    // by its own bounds: `$bits(t [0:0][1:0])` came back 2 rather than
    // `$bits(t) * 1 * 2`. A flattened pipeline stage declared
    // `logic [DATA_BITS-1:0]` then held two bits instead of 292 and dropped
    // every payload. Must be tried BEFORE the part-select arm, and only when
    // the base names a type that is NOT also a signal — a real part-select of
    // a signal keeps its ordinary meaning.
    {
        let mut dims: Vec<(i64, i64)> = Vec::new();
        let mut cur: &Expression = arg;
        while let ExprKind::RangeSelect(bx_range_select1) = &cur.kind
        {let (kind, left, right, expr) = (&bx_range_select1.kind, &bx_range_select1.left, &bx_range_select1.right, &bx_range_select1.expr);
            if !matches!(kind, RangeKind::Constant) {
                break;
            }
            let (Some(l), Some(r)) = (
                const_eval_i64_with_params(left, Some(params)),
                const_eval_i64_with_params(right, Some(params)),
            ) else {
                break;
            };
            dims.push((l, r));
            cur = expr.as_ref();
        }
        if !dims.is_empty() {
            let tname = match &cur.kind {
                // `pkg::t` lowers to the same MemberAccess node as a struct
                // member select.
                ExprKind::MemberAccess(bx_member_access3) => { let member = &bx_member_access3.member; Some(member.name.clone()) },
                ExprKind::Ident(bx_ident3) => { let h = &**bx_ident3; h.path.last().map(|sg| sg.name.name.clone()) },
                _ => None,
            };
            if let Some(tname) = tname {
                let is_signal =
                    signals.contains_key(&tname) || signals.contains_key(&cat2(&prefix, &tname));
                if !is_signal && let Some(&base_w) = typedefs.get(&tname) {
                    let mut total = base_w as i64;
                    for (l, r) in dims {
                        total = total.checked_mul((l - r).abs() + 1)?;
                    }
                    return u32::try_from(total).ok().filter(|w| *w > 0);
                }
            }
        }
    }
    // A part-select is sized by its own bounds, whatever the base is.
    if let ExprKind::RangeSelect(bx_range_select2) = &arg.kind
    {let (kind, left, right) = (&bx_range_select2.kind, &bx_range_select2.left, &bx_range_select2.right);
        let l = const_eval_i64_with_params(left, Some(params))?;
        let r = const_eval_i64_with_params(right, Some(params))?;
        let w = match kind {
            RangeKind::Constant => (l - r).abs() + 1,
            // §7.4.6 `[base +: n]` / `[base -: n]` — the width is the operand.
            RangeKind::IndexedUp | RangeKind::IndexedDown => r,
        };
        return u32::try_from(w).ok().filter(|w| *w > 0);
    }
    // An element select: an unpacked-array element keeps the declared width, a
    // bit-select of a packed vector is one bit.
    if let ExprKind::Index { expr, .. } = &arg.kind {
        let (base, path) = flatten_member_chain(expr)?;
        if params.contains_key(&base) || !path.is_empty() {
            return None;
        }
        let scoped = cat2(&prefix, &base);
        let is_unpacked = arrays.contains_key(&scoped) || arrays.contains_key(&base);
        if is_unpacked {
            // An unpacked array's ELEMENTS are the signals; the declaration
            // name may not be one at all, so take the width from an element.
            let w = signals
                .get(&scoped)
                .or_else(|| signals.get(&base))
                .map(|s| s.width)
                .or_else(|| {
                    let (lo, hi, _) = *arrays.get(&scoped).or_else(|| arrays.get(&base))?;
                    signals
                        .get(&format!("{}[{}]", scoped, lo))
                        .or_else(|| signals.get(&format!("{}[{}]", base, lo)))
                        .or_else(|| signals.get(&format!("{}[{}]", scoped, hi)))
                        .or_else(|| signals.get(&format!("{}[{}]", base, hi)))
                        .map(|s| s.width)
                })?;
            return Some(w).filter(|w| *w > 0);
        }
        let sig = signals.get(&scoped).or_else(|| signals.get(&base))?;
        return Some(1).filter(|_| sig.width > 0);
    }

    let (base, path) = flatten_member_chain(arg)?;
    // A parameter or type name resolves inside `$bits` itself — leave it.
    if params.contains_key(&base) || typedefs.contains_key(&base) {
        return None;
    }
    // §20.6.2: a declared variable is sized from its declared type — every
    // unpacked dimension included, a typedef's too (`arr_t ta;`). Its signal
    // only records one element.
    if path.is_empty()
        && decl_has_unpacked_dims(arg)
        && let Some(b) = decl_var_query("$bits", std::slice::from_ref(arg), Some(params))
    {
        return u32::try_from(b).ok().filter(|w| *w > 0);
    }
    let scoped = cat2(&prefix, &base);
    let sig = signals.get(&scoped).or_else(|| signals.get(&base))?;
    if path.is_empty() {
        return Some(sig.width).filter(|w| *w > 0);
    }
    // One level of member select also works for an ANONYMOUS inline struct,
    // which has no type name to walk — the packed field layout is recorded
    // under the signal's own name.
    if path.len() == 1 {
        if let Some(fields) = struct_fields
            .get(&scoped)
            .or_else(|| struct_fields.get(&base))
        {
            if let Some((_, _, w)) = fields.iter().find(|(f, _, _)| *f == path[0]) {
                if *w > 0 {
                    return Some(*w);
                }
            }
        }
    }
    // Otherwise walk the declared type, which handles nesting.
    let tn = sig.type_name.as_deref()?;
    let dt = typedef_types.get(tn)?;
    member_path_width(dt, &path, params, typedefs, typedef_types, 0)
}

/// Run `f` with `typedefs` installed as the thread-local typedef table
/// consulted by const-eval `$bits(typedef_name)`. The previous binding
/// is restored on exit so nested calls compose correctly.
pub fn with_typedefs<R>(typedefs: &HashMap<String, u32>, f: impl FnOnce() -> R) -> R {
    with_typedefs_owned(typedefs.clone(), f)
}

/// `with_typedefs` taking the table by value (no copy of a table the caller
/// built just for this call).
pub(super) fn with_typedefs_owned<R>(typedefs: HashMap<String, u32>, f: impl FnOnce() -> R) -> R {
    type_trace_tls_refresh("with_typedefs", &typedefs);
    let prev = TYPEDEFS_TLS.with(|td| (*td.borrow_mut()).replace(typedefs));
    let prev_mirror = TYPEDEFS_TLS_MIRROR.with(|m| m.replace(None));
    let r = f();
    TYPEDEFS_TLS.with(|td| *td.borrow_mut() = prev);
    TYPEDEFS_TLS_MIRROR.with(|m| m.set(prev_mirror));
    r
}

/// Make the widths of fixed-size procedural variables available to `$bits`.
pub fn with_query_widths<R>(widths: HashMap<String, u32>, f: impl FnOnce() -> R) -> R {
    struct Restore(HashMap<String, u32>);
    impl Drop for Restore {
        fn drop(&mut self) {
            QUERY_WIDTHS_TLS.with(|w| w.replace(std::mem::take(&mut self.0)));
        }
    }
    let _restore = Restore(QUERY_WIDTHS_TLS.with(|w| w.replace(widths)));
    f()
}

pub(super) fn live_query_width(hier: &HierarchicalIdentifier) -> Option<u32> {
    if hier.path.len() != 1 || hier.root.is_some() || !hier.path[0].selects.is_empty() {
        return None;
    }
    QUERY_WIDTHS_TLS.with(|widths| widths.borrow().get(&hier.path[0].name.name).copied())
}

/// LRM §20.7 — install the array-range table for the duration of `f`.
/// Restored on exit so nested calls compose.
pub fn with_arrays<R>(arrays: &HashMap<String, (i64, i64, u32)>, f: impl FnOnce() -> R) -> R {
    let snapshot = arrays.clone();
    let prev = ARRAYS_TLS.with(|ar| (*ar.borrow_mut()).replace(snapshot));
    let r = f();
    ARRAYS_TLS.with(|ar| *ar.borrow_mut() = prev);
    r
}
