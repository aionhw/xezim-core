use super::*;

/// A name→`Value` environment a constant-expression evaluator can resolve
/// parameter names against. The plain `&HashMap` is the common case; a
/// `ParamEnv::Overlay` backs a lookup with a second map without copying the
/// first, which is what lets a constant-function call read the whole module
/// parameter table (`base`) with only a small map of locals (`top`) stacked
/// on it.
pub trait ParamLookup {
    fn get(&self, key: &str) -> Option<&Value>;
    #[inline]
    fn contains_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }
    /// Every key this lookup answers for. Rows underneath an `Overlay` are
    /// reported too, so the rare whole-table scans (`name.starts_with(...)`)
    /// keep seeing every candidate.
    fn keys(&self) -> crate::hasher::HashSet<&str>;

    /// Every `(key, value)` row this lookup answers for, top rows first and
    /// deduplicated (a row shadowed by an overlaid row is dropped). Materializing
    /// the caller scope for a nested constant-function call needs the values,
    /// not just the keys.
    fn rows(&self) -> Vec<(&str, &Value)>;

    /// A complete flat view, only when no overlay needs materialization.
    fn as_hashmap_base(&self) -> Option<&HashMap<String, Value>> {
        None
    }

    /// Preserve all visible bindings at boundaries that require a flat map.
    /// Plain tables remain borrowed; overlay rows retain their precedence.
    fn to_hashmap(&self) -> std::borrow::Cow<'_, HashMap<String, Value>> {
        if let Some(map) = self.as_hashmap_base() {
            std::borrow::Cow::Borrowed(map)
        } else {
            std::borrow::Cow::Owned(self.rows().into_iter()
                .map(|(name, value)| (name.to_owned(), value.clone())).collect())
        }
    }
}

/// The one constant-expression evaluation surface the Chapter 11 audit
/// (#2025 / #2030 Part 3.2) calls a `ConstEnv`: a name→`Value` lookup plus
/// the *type* questions the §11.8.1/§11.8.2 evaluators ask about a bound
/// name before applying an operator. Extends [`ParamLookup`] so every
/// existing environment (a bare `&HashMap`, `ParamEnv`, an overlay, or the
/// bytecode compiler's resolution) already implements it. The two type
/// queries default to the historical answers so adopting the trait never
/// changes an evaluator's behaviour on its own.
pub trait ConstEnv: ParamLookup {
    /// Whether the bound name holds a String-typed value used as a literal
    /// in the constant expression (a string is not integral, so it is
    /// excluded from width/signedness joins). Defaults to the subsystem's
    /// `thread_local` string-parameter registry, preserving the current
    /// behaviour for environments that do not track it explicitly.
    fn name_is_string(&self, name: &str) -> bool {
        crate::elaborate::const_tls::tls_is_string_param(name)
    }

    /// Signedness of an *unnamed* intermediate result at a node, when the
    /// environment knows it better than the node shape alone (§11.8.1).
    /// Most evaluators use the classic integral-to-binary rule and do not
    /// need this; the default `None` leaves the shape-driven rule in charge.
    #[inline]
    fn node_signed_hint(&self, _kind: &crate::ast::expr::ExprKind) -> Option<bool> {
        None
    }
}

impl<T: ConstEnv + ?Sized> ConstEnv for &T {}
impl ConstEnv for HashMap<String, Value> {}

impl ParamLookup for HashMap<String, Value> {
    #[inline]
    fn get(&self, key: &str) -> Option<&Value> {
        self.get(key)
    }
    #[inline]
    fn contains_key(&self, key: &str) -> bool {
        self.contains_key(key)
    }
    #[inline]
    fn keys(&self) -> crate::hasher::HashSet<&str> {
        self.iter().map(|(k, _)| k.as_str()).collect()
    }
    #[inline]
    fn rows(&self) -> Vec<(&str, &Value)> {
        self.iter().map(|(k, v)| (k.as_str(), v)).collect()
    }
    #[inline]
    fn as_hashmap_base(&self) -> Option<&HashMap<String, Value>> {
        Some(self)
    }
}

impl<T: ParamLookup + ?Sized> ParamLookup for &T {
    #[inline]
    fn get(&self, key: &str) -> Option<&Value> {
        (**self).get(key)
    }
    #[inline]
    fn contains_key(&self, key: &str) -> bool {
        (**self).contains_key(key)
    }
    #[inline]
    fn keys(&self) -> crate::hasher::HashSet<&str> {
        (**self).keys()
    }
    #[inline]
    fn rows(&self) -> Vec<(&str, &Value)> {
        (**self).rows()
    }
    #[inline]
    fn as_hashmap_base(&self) -> Option<&HashMap<String, Value>> {
        (**self).as_hashmap_base()
    }
}

impl ParamLookup for StackedParamEnv<'_> {
    #[inline]
    fn get(&self, key: &str) -> Option<&Value> {
        self.top.get(key).or_else(|| self.base.get(key))
    }
    #[inline]
    fn contains_key(&self, key: &str) -> bool {
        self.top.contains_key(key) || self.base.contains_key(key)
    }
    fn keys(&self) -> crate::hasher::HashSet<&str> {
        let mut set = self.base.keys();
        set.extend(self.top.keys().map(String::as_str));
        set
    }
    fn rows(&self) -> Vec<(&str, &Value)> {
        let mut out: Vec<(&str, &Value)> = Vec::new();
        let mut seen: crate::hasher::HashSet<&str> = crate::hasher::HashSet::default();
        for (k, v) in self.top {
            out.push((k.as_str(), v));
            seen.insert(k.as_str());
        }
        for (k, v) in self.base.rows() {
            if !seen.contains(k) {
                out.push((k, v));
            }
        }
        out
    }
    #[inline]
    fn as_hashmap_base(&self) -> Option<&HashMap<String, Value>> {
        None
    }
}

impl ConstEnv for StackedParamEnv<'_> {}

/// A parameter environment: one table, or one laid over a base (top wins).
#[derive(Clone, Copy)]
pub enum ParamEnv<'a> {
    /// Just one table.
    Single(&'a HashMap<String, Value>),
    /// `top` wins; `base` is consulted only for keys `top` lacks.
    Overlay {
        base: &'a HashMap<String, Value>,
        top: &'a HashMap<String, Value>,
    },
}

impl<'a> ParamLookup for ParamEnv<'a> {
    #[inline]
    fn get(&self, key: &str) -> Option<&Value> {
        match self {
            ParamEnv::Single(m) => m.get(key),
            ParamEnv::Overlay { base, top } => top.get(key).or_else(|| base.get(key)),
        }
    }
    #[inline]
    fn contains_key(&self, key: &str) -> bool {
        match self {
            ParamEnv::Single(m) => m.contains_key(key),
            ParamEnv::Overlay { base, top } => top.contains_key(key) || base.contains_key(key),
        }
    }
    #[inline]
    fn keys(&self) -> crate::hasher::HashSet<&str> {
        use crate::hasher::HashSet;
        match self {
            ParamEnv::Single(m) => m.iter().map(|(k, _)| k.as_str()).collect::<HashSet<&str>>(),
            ParamEnv::Overlay { base, top } => base
                .iter()
                .map(|(k, _)| k.as_str())
                .chain(top.iter().map(|(k, _)| k.as_str()))
                .collect(),
        }
    }
    #[inline]
    fn as_hashmap_base(&self) -> Option<&HashMap<String, Value>> {
        match self {
            ParamEnv::Single(m) => Some(m),
            ParamEnv::Overlay { .. } => None,
        }
    }

    #[inline]
    fn rows(&self) -> Vec<(&str, &Value)> {
        use crate::hasher::HashSet;
        match self {
            ParamEnv::Single(m) => m.iter().map(|(k, v)| (k.as_str(), v)).collect(),
            ParamEnv::Overlay { base, top } => {
                let mut out: Vec<(&str, &Value)> = Vec::new();
                let mut seen: HashSet<&str> = HashSet::default();
                // top wins: emit top rows first, then base rows not shadowed.
                for (k, v) in top.iter() {
                    out.push((k.as_str(), v));
                    seen.insert(k.as_str());
                }
                for (k, v) in base.iter() {
                    if !seen.contains(k.as_str()) {
                        out.push((k.as_str(), v));
                    }
                }
                out
            }
        }
    }
}

impl ConstEnv for ParamEnv<'_> {}

/// Resolve the width of a data type.
pub fn resolve_type_width(
    dt: &DataType,
    params: Option<&HashMap<String, Value>>,
    typedefs: Option<&HashMap<String, u32>>,
) -> u32 {
    resolve_type_width_env(dt, params, typedefs)
}

/// Generic core of [`resolve_type_width`]: same logic, but `params` may be any
/// [`ParamLookup`] so a constant-function body overlays its small locals on
/// the whole elaboration parameter table instead of cloning it.
pub fn resolve_type_width_env<P: ParamLookup>(
    dt: &DataType,
    params: Option<&P>,
    typedefs: Option<&HashMap<String, u32>>,
) -> u32 {
    resolve_type_width_inner(dt, params, typedefs, None, None)
}

/// [`resolve_type_width_env`] with explicit typedef type and unpacked-dimension
/// tables (for runtime queries after `TYPEDEF_SHAPES_TLS` is cleared).
pub fn resolve_type_width_with_typedef_dims<P: ParamLookup>(
    dt: &DataType,
    params: Option<&P>,
    typedefs: Option<&HashMap<String, u32>>,
    typedef_types: &HashMap<String, DataType>,
    typedef_unpacked_dims: &HashMap<String, Vec<UnpackedDimension>>,
) -> u32 {
    resolve_type_width_inner(
        dt,
        params,
        typedefs,
        Some(typedef_types),
        Some(typedef_unpacked_dims),
    )
}

fn typedef_unpacked_elem_count<P: ParamLookup>(
    dt: &DataType,
    params: Option<&P>,
    typedef_types: Option<&HashMap<String, DataType>>,
    typedef_unpacked_dims: Option<&HashMap<String, Vec<UnpackedDimension>>>,
) -> u32 {
    // Only a bare typedef name can carry unpacked dimensions; every other
    // member type (most of them) answers 1 without the clone below.
    if !matches!(dt, DataType::TypeReference { dimensions, .. } if dimensions.is_empty()) {
        return 1;
    }
    let mut mul = 1u32;
    let mut cur = dt.clone();
    for _ in 0..64 {
        let DataType::TypeReference {
            name, dimensions, ..
        } = &cur
        else {
            break;
        };
        if !dimensions.is_empty() {
            break;
        }
        let (dim_n, next) = match (typedef_types, typedef_unpacked_dims) {
            (Some(types), Some(dims_map)) => {
                let d = lookup_scoped_type(name, dims_map)
                    .map(|dims| unpacked_dims_elem_count(dims, params))
                    .unwrap_or(1);
                let n = lookup_scoped_type(name, types).cloned();
                (d, n)
            }
            _ => TYPEDEF_SHAPES_TLS.with(|c| {
                let c = c.borrow();
                let d = lookup_scoped_type(name, &c.1)
                    .map(|dims| unpacked_dims_elem_count(dims, params))
                    .unwrap_or(1);
                let n = lookup_scoped_type(name, &c.0).cloned();
                (d, n)
            }),
        };
        mul = mul.saturating_mul(dim_n);
        match next {
            Some(n) => cur = n,
            None => break,
        }
    }
    mul
}

fn resolve_type_width_inner<P: ParamLookup>(
    dt: &DataType,
    params: Option<&P>,
    typedefs: Option<&HashMap<String, u32>>,
    typedef_types: Option<&HashMap<String, DataType>>,
    typedef_unpacked_dims: Option<&HashMap<String, Vec<UnpackedDimension>>>,
) -> u32 {
    match dt {
        DataType::IntegerVector { dimensions, .. } => {
            if dimensions.is_empty() {
                return 1;
            }
            let mut total = 1u64;
            let mut culprit: Option<String> = None;
            let mut dims_desc = String::new();
            let mut first_span: Option<u32> = None;
            for dim in dimensions {
                if let PackedDimension::Range { left, right, .. } = dim {
                    let lv = const_eval_i64_with_params_env(left, params);
                    let rv = const_eval_i64_with_params_env(right, params);
                    if let (Some(l), Some(r)) = (lv, rv) {
                        let w = l.abs_diff(r).saturating_add(1);
                        if w > max_packed_width() as u64 && culprit.is_none() {
                            culprit = Some(describe_packed_range(left, right, l, r, params.map(ParamLookup::to_hashmap).as_deref()));
                        }
                        dims_desc.push_str(&format!("[{}:{}]", l, r));
                        if first_span.is_none() {
                            first_span = Some(left.span.start as u32);
                        }
                        total = total.saturating_mul(w);
                    }
                }
            }
            // A PRODUCT of sane dims can still exceed the cap
            // (`[2047:0][2047:0]`); name the dims and the source byte offset
            // so the offending declaration is findable (grep the
            // --dump-merged-sv output at that offset).
            if total > max_packed_width() as u64 && culprit.is_none() {
                culprit = Some(format!(
                    "dims {} at {}",
                    dims_desc,
                    published_span_location(Span::new(
                        first_span.unwrap_or(0),
                        first_span.unwrap_or(0),
                    ))
                ));
            }
            clamp_packed_width(total, "IntegerVector", culprit.as_deref().unwrap_or(""))
        }
        DataType::IntegerAtom { kind, .. } => match kind {
            IntegerAtomType::Byte => 8,
            IntegerAtomType::ShortInt => 16,
            IntegerAtomType::Int => 32,
            IntegerAtomType::LongInt => 64,
            IntegerAtomType::Integer => 32,
            IntegerAtomType::Time => 64,
        },
        DataType::Real { .. } => 64,
        DataType::Implicit { dimensions, .. } => {
            if dimensions.is_empty() {
                return 1;
            }
            let mut total = 1u64;
            for dim in dimensions {
                if let PackedDimension::Range { left, right, .. } = dim {
                    let lv = const_eval_i64_with_params_env(left, params);
                    let rv = const_eval_i64_with_params_env(right, params);
                    if let (Some(l), Some(r)) = (lv, rv) {
                        let w = l.abs_diff(r).saturating_add(1);
                        total = total.saturating_mul(w);
                    }
                }
            }
            clamp_packed_width(total, "Implicit", "")
        }
        DataType::TypeReference {
            name, dimensions, ..
        } => {
            // XEZIM_TRACE_TYPE: this fn is HOT, so the guard runs before any
            // formatting; `hit` records which table answered for the trace.
            let traced = type_trace_on(&name.name.name);
            let mut hit = "no-table";
            let mut base_width = if let Some(td) = typedefs {
                // §26.3: prefer the package-qualified key for `P::T` so a
                // module-local `typedef ... T` cannot capture it.
                let scoped = lookup_scoped_type(name, td).copied();
                let raw = scoped.or_else(|| td.get(&name.name.name).copied());
                if traced {
                    hit = if scoped.is_some() {
                        "scoped"
                    } else if raw.is_some() {
                        "bare"
                    } else {
                        "miss"
                    };
                }
                raw.map(|w| if w == 0 { 32 } else { w }).unwrap_or(32)
            } else {
                32
            };
            let traced_base = base_width;
            if !dimensions.is_empty() {
                let mut total = base_width as u64;
                for dim in dimensions {
                    if let PackedDimension::Range { left, right, .. } = dim {
                        if let (Some(l), Some(r)) = (
                            const_eval_i64_with_params_env(left, params),
                            const_eval_i64_with_params_env(right, params),
                        ) {
                            let w = l.abs_diff(r).saturating_add(1);
                            total = total.saturating_mul(w);
                        }
                    }
                }
                let detail = format!(
                    "type '{}' at {}",
                    name.name.name,
                    published_span_location(name.span)
                );
                base_width = clamp_packed_width(total, "TypeReference", &detail);
            }
            if traced {
                type_trace(
                    "resolve:type_ref",
                    &name.name.name,
                    &format!(
                        "hit={hit} base={traced_base} dims={} final={base_width}",
                        dimensions.len()
                    ),
                );
            }
            base_width
        }
        DataType::Simple { kind, .. } => match kind {
            SimpleType::String => 1024, // Dynamic string, allocate 128 chars max
            SimpleType::Chandle => 64,
            SimpleType::Event => 1,
        },
        DataType::Enum(e) => {
            let base = if let Some(bt) = &e.base_type {
                resolve_type_width_inner(bt, params, typedefs, typedef_types, typedef_unpacked_dims)
            } else {
                32
            };
            // §7.4.2: body-suffix packed dims (`enum {...} [1:0] x;`) make a
            // packed ARRAY of the enum — multiply like the struct arm does.
            let mut total = base as u64;
            for d in &e.dimensions {
                if let PackedDimension::Range { left, right, .. } = d {
                    if let (Some(l), Some(r)) = (
                        const_eval_i64_with_params_env(left, params),
                        const_eval_i64_with_params_env(right, params),
                    ) {
                        total = total.saturating_mul((l - r).unsigned_abs() + 1);
                    }
                }
            }
            clamp_packed_width(total, "Enum", "")
        }
        DataType::Struct(s) => {
            let is_union = matches!(s.kind, StructUnionKind::Union);
            let mut total = 0u32;
            let mut max_w = 0u32;
            let mut member_count = 0u32;
            for member in &s.members {
                let mw = resolve_type_width_inner(
                    &member.data_type,
                    params,
                    typedefs,
                    typedef_types,
                    typedef_unpacked_dims,
                );
                let td_n = typedef_unpacked_elem_count(
                    &member.data_type,
                    params,
                    typedef_types,
                    typedef_unpacked_dims,
                );
                for mdecl in &member.declarators {
                    // §7.4.2: an UNPACKED dimension on the member (or on its
                    // typedef) multiplies its contribution — `logic [7:0] arr [3]`
                    // or `a3_t a` is 24 bits of the struct, not 8.
                    let n = unpacked_dims_elem_count(&mdecl.dimensions, params)
                        .saturating_mul(td_n);
                    let dw = mw.saturating_mul(n);
                    total += dw;
                    if dw > max_w {
                        max_w = dw;
                    }
                    member_count += 1;
                }
            }
            let elem_w = if is_union {
                if s.tagged {
                    let tag_w = if member_count <= 1 {
                        1
                    } else {
                        (member_count as u64 - 1).ilog2() + 1
                    };
                    max_w + tag_w
                } else {
                    max_w
                }
            } else {
                total
            };
            // Packed array dimensions after the body (`struct {...} [N-1:0]`)
            // multiply the element width.
            let mut w = elem_w as u64;
            for dim in &s.dimensions {
                if let PackedDimension::Range { left, right, .. } = dim {
                    if let (Some(l), Some(r)) = (
                        const_eval_i64_with_params_env(left, params),
                        const_eval_i64_with_params_env(right, params),
                    ) {
                        w = w.saturating_mul(l.abs_diff(r).saturating_add(1));
                    }
                }
            }
            clamp_packed_width(w, "Struct", "")
        }
        DataType::Void(_) => 0,
        _ => 32,
    }
}

/// Check if a data type is signed.
/// Compute `(tag_bits, max_member_bits, members)` for a tagged union in
/// declaration order (void members have width 0).
pub fn tagged_union_layout(
    su: &StructUnionType,
    params: Option<&HashMap<String, Value>>,
    typedefs: Option<&HashMap<String, u32>>,
    typedef_types: Option<&HashMap<String, DataType>>,
    typedef_unpacked_dims: Option<&HashMap<String, Vec<UnpackedDimension>>>,
) -> (u32, u32, Vec<(String, u32, DataType)>) {
    let mut members = Vec::new();
    let mut max_w = 0u32;
    for member in &su.members {
        let mw = resolve_type_width_inner(
            &member.data_type,
            params,
            typedefs,
            typedef_types,
            typedef_unpacked_dims,
        );
        let td_n =
            typedef_unpacked_elem_count(&member.data_type, params, typedef_types, typedef_unpacked_dims);
        for d in &member.declarators {
            let n = unpacked_dims_elem_count(&d.dimensions, params).saturating_mul(td_n);
            let dw = mw.saturating_mul(n);
            if dw > max_w {
                max_w = dw;
            }
            members.push((d.name.name.clone(), dw, member.data_type.clone()));
        }
    }
    let tag_w = if members.len() <= 1 {
        1
    } else {
        (members.len() as u64 - 1).ilog2() + 1
    };
    (tag_w, max_w, members)
}

pub fn is_type_signed(dt: &DataType) -> bool {
    match dt {
        DataType::IntegerVector { signing, .. } => matches!(signing, Some(Signing::Signed)),
        DataType::IntegerAtom { kind, signing, .. } => {
            if let Some(s) = signing {
                return matches!(s, Signing::Signed);
            }
            match kind {
                IntegerAtomType::Byte
                | IntegerAtomType::ShortInt
                | IntegerAtomType::Int
                | IntegerAtomType::LongInt
                | IntegerAtomType::Integer => true,
                IntegerAtomType::Time => false,
            }
        }
        DataType::Implicit { signing, .. } => matches!(signing, Some(Signing::Signed)),
        DataType::Real { .. } => true,
        // §7.4.1: a packed array of a struct or enum is unsigned as a whole,
        // even when its element type is declared `signed`.
        DataType::Struct(su) => {
            su.dimensions.is_empty() && matches!(su.signing, Some(Signing::Signed))
        }
        // §6.19: an enum takes the signedness of its BASE type, and the
        // default base is `int` — which is signed. This arm was missing, so
        // every enum was unsigned: `enum shortint {A=-1,...} es;` read `es`
        // as 65534 instead of -2, `es.first()` as 65535 instead of -1, and
        // `es.first() < 0` was false (ivtest enum_method_signed1..4).
        DataType::Enum(e) => {
            e.dimensions.is_empty() && e.base_type.as_deref().map(is_type_signed).unwrap_or(true)
        }
        _ => false,
    }
}

/// Result of looking up a §6.6.7 nettype resolution function — either a free /
/// package function or a `static` class method (or an explicit error when the
/// named class method is non-static).
pub(super) enum ResolverLookup<'a> {
    Found {
        fd: &'a crate::ast::decl::FunctionDeclaration,
        class_ctx: Option<&'a ElaboratedClass>,
    },
    NonStaticMethod {
        class_name: String,
        method_name: String,
    },
    Missing,
}

fn resolve_resolver_class<'a>(
    elab: &'a ElaboratedModule,
    scope: &str,
) -> Option<&'a ElaboratedClass> {
    let mut cur = scope.to_string();
    for _ in 0..8 {
        let base = cur.split_once('#').map_or(cur.as_str(), |(b, _)| b).trim();
        if let Some(ec) = elab.classes.get(base) {
            return Some(ec);
        }
        if let Some((_, leaf)) = base.rsplit_once("::")
            && let Some(ec) = elab.classes.get(leaf)
        {
            return Some(ec);
        }
        match elab.typedef_types.get(base) {
            Some(DataType::TypeReference { name, .. }) => {
                let q = nettype_decl_key(name);
                if let Some(ec) = elab.classes.get(&q).or_else(|| elab.classes.get(&name.name.name))
                {
                    return Some(ec);
                }
                if q != cur && elab.typedef_types.contains_key(&q) {
                    cur = q;
                } else if name.name.name != cur && elab.typedef_types.contains_key(&name.name.name) {
                    cur = name.name.name.clone();
                } else {
                    return None;
                }
            }
            _ => return None,
        }
    }
    None
}

pub(super) fn lookup_resolver_full<'a>(
    elab: &'a ElaboratedModule,
    name: &str,
) -> ResolverLookup<'a> {
    if let Some(fd) = elab.functions.get(name) {
        return ResolverLookup::Found { fd, class_ctx: None };
    }
    if let Some((scope, method)) = name.rsplit_once("::") {
        if let Some(ec) = resolve_resolver_class(elab, scope)
            && let Some(cm) = ec.methods.get(method)
        {
            let is_static = ec.static_methods.contains(method)
                || cm.qualifiers.contains(&ClassQualifier::Static);
            match &cm.kind {
                ClassMethodKind::Function(fd) | ClassMethodKind::Extern(fd) => {
                    if !is_static {
                        return ResolverLookup::NonStaticMethod {
                            class_name: ec.name.clone(),
                            method_name: method.to_string(),
                        };
                    }
                    return ResolverLookup::Found {
                        fd,
                        class_ctx: Some(ec),
                    };
                }
                _ => {}
            }
        }
        return ResolverLookup::Missing;
    }
    let suffix = format!("::{}", name);
    let mut keys: Vec<&String> = elab
        .functions
        .keys()
        .filter(|k| k.ends_with(&suffix))
        .collect();
    keys.sort();
    match keys.first().and_then(|k| elab.functions.get(*k)) {
        Some(fd) => ResolverLookup::Found { fd, class_ctx: None },
        None => ResolverLookup::Missing,
    }
}

/// Look up a §6.6.7 nettype resolution function — by bare name, or as a package
/// member hoisted under a `pkg::name` key, or as a class static method.
pub(super) fn lookup_resolver<'a>(
    elab: &'a ElaboratedModule,
    name: &str,
) -> Option<&'a crate::ast::decl::FunctionDeclaration> {
    match lookup_resolver_full(elab, name) {
        ResolverLookup::Found { fd, .. } => Some(fd),
        _ => None,
    }
}

fn has_illegal_nettype_dim(dims: &[UnpackedDimension]) -> bool {
    dims.iter().any(|d| {
        matches!(
            d,
            UnpackedDimension::Unsized(_)
                | UnpackedDimension::Queue { .. }
                | UnpackedDimension::Associative { .. }
        )
    })
}

/// §6.6.7(a)-(d): validate the data type of a user-defined `nettype`.
pub(super) fn validate_nettype_data_type(
    elab: &ElaboratedModule,
    nt_name: &str,
    dt: &DataType,
    visited: &mut HashSet<String>,
    depth: usize,
) -> Result<(), String> {
    if depth >= 64 {
        return Ok(());
    }
    match dt {
        DataType::Simple { kind, .. } => Err(format!(
            "illegal nettype '{}' data type '{}': string, chandle, and event are not permitted in a user-defined nettype (IEEE 1800-2023 §6.6.7)",
            nt_name,
            format!("{:?}", kind).to_lowercase()
        )),
        DataType::Void(_) => Err(format!(
            "illegal nettype '{}' data type 'void' (IEEE 1800-2023 §6.6.7)",
            nt_name
        )),
        DataType::Interface { .. } => Err(format!(
            "illegal nettype '{}' data type 'virtual interface' (IEEE 1800-2023 §6.6.7)",
            nt_name
        )),
        DataType::Struct(su) => {
            for m in &su.members {
                for d in &m.declarators {
                    let eff_dims =
                        struct_member_dims(&m.data_type, &d.dimensions, &elab.typedef_unpacked_dims);
                    if has_illegal_nettype_dim(&d.dimensions) || has_illegal_nettype_dim(&eff_dims) {
                        return Err(format!(
                            "illegal nettype '{}' struct member '{}': dynamic, queue, and associative arrays are not permitted in a user-defined nettype (IEEE 1800-2023 §6.6.7)",
                            nt_name, d.name.name
                        ));
                    }
                }
                validate_nettype_data_type(elab, nt_name, &m.data_type, visited, depth + 1)?;
            }
            Ok(())
        }
        DataType::Enum(e) => {
            if let Some(bt) = &e.base_type {
                validate_nettype_data_type(elab, nt_name, bt, visited, depth + 1)?;
            }
            Ok(())
        }
        DataType::TypeReference { name, .. } => {
            let key = nettype_decl_key(name);
            let bad_dims = lookup_scoped_type(name, &elab.typedef_unpacked_dims)
                .or_else(|| elab.typedef_unpacked_dims.get(&key))
                .or_else(|| elab.typedef_unpacked_dims.get(&name.name.name))
                .is_some_and(|dims| has_illegal_nettype_dim(dims));
            if bad_dims {
                return Err(format!(
                    "illegal nettype '{}' data type '{}': dynamic, queue, and associative arrays are not permitted in a user-defined nettype (IEEE 1800-2023 §6.6.7)",
                    nt_name, key
                ));
            }
            let inner = lookup_scoped_type(name, &elab.typedef_types)
                .or_else(|| elab.typedef_types.get(&key))
                .or_else(|| elab.typedef_types.get(&name.name.name));
            if let Some(next) = inner
                && !matches!(next, DataType::Void(_))
            {
                let self_ref = matches!(
                    next,
                    DataType::TypeReference { name: nn, .. }
                        if nettype_decl_key(nn) == key || nn.name.name == key
                );
                if !self_ref && key != nt_name && visited.insert(key.clone()) {
                    let res = validate_nettype_data_type(elab, nt_name, next, visited, depth + 1);
                    visited.remove(&key);
                    return res;
                }
                return Ok(());
            }
            if elab.classes.contains_key(&key) || elab.classes.contains_key(&name.name.name) {
                return Err(format!(
                    "illegal nettype '{}' data type '{}': class handles are not permitted in a user-defined nettype (IEEE 1800-2023 §6.6.7)",
                    nt_name, key
                ));
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn unwrap_typedef_for_nettype<'a>(
    elab: &'a ElaboratedModule,
    mut dt: &'a DataType,
    class_ctx: Option<&'a ElaboratedClass>,
) -> &'a DataType {
    for _ in 0..64 {
        let DataType::TypeReference {
            name, dimensions, ..
        } = dt
        else {
            break;
        };
        if !dimensions.is_empty() {
            break;
        }
        let key = nettype_decl_key(name);
        let class_local = (name.scopes.is_empty()).then(|| {
            class_ctx.and_then(|ec| {
                let scoped = format!("{}::{}", ec.name, name.name.name);
                ec.typedef_targets
                    .get(&name.name.name)
                    .or_else(|| ec.typedef_targets.get(&scoped))
                    .or_else(|| {
                        ec.typedef_targets.iter().find_map(|(k, v)| {
                            (k.rsplit("::").next() == Some(name.name.name.as_str())).then_some(v)
                        })
                    })
            })
        }).flatten();
        let next = class_local
            .or_else(|| lookup_scoped_type(name, &elab.typedef_types))
            .or_else(|| elab.typedef_types.get(&key));
        match next {
            Some(n)
                if !matches!(n, DataType::Void(_))
                    && !matches!(
                        n,
                        DataType::TypeReference { name: nn, dimensions: ndims, .. }
                            if ndims.is_empty()
                                && (nettype_decl_key(nn) == key || nn.name.name == name.name.name)
                    ) =>
            {
                dt = n;
            }
            _ => break,
        }
    }
    dt
}

fn resolve_const_integral_shape(
    dt: &DataType,
    elab: &ElaboratedModule,
    class_ctx: Option<&ElaboratedClass>,
) -> Option<(bool, bool, Option<u32>)> {
    // Returns Some((is_2state, is_signed, const_width_or_None_if_polymorphic))
    fn expr_refs_class_param(e: &Expression, ec: &ElaboratedClass) -> bool {
        fn has_ident(e: &Expression, names: &HashSet<&str>) -> bool {
            match &e.kind {
                ExprKind::Ident(bx_ident) if (&**bx_ident).root.is_none() && (&**bx_ident).path.len() == 1 => { let h = &**bx_ident;
                    names.contains(h.path[0].name.name.as_str())
                }
                ExprKind::Binary { left, right, .. } => {
                    has_ident(left, names) || has_ident(right, names)
                }
                ExprKind::Unary { operand, .. } | ExprKind::Paren(operand) => {
                    has_ident(operand, names)
                }
                ExprKind::Conditional {
                    condition,
                    then_expr,
                    else_expr,
                } => has_ident(condition, names) || has_ident(then_expr, names) || has_ident(else_expr, names),
                _ => false,
            }
        }
        let names: HashSet<&str> = ec.param_defaults.iter().map(|(n, _)| n.as_str()).collect();
        !names.is_empty() && has_ident(e, &names)
    }
    fn dims_const_evaluable(
        dims: &[PackedDimension],
        elab: &ElaboratedModule,
        class_ctx: Option<&ElaboratedClass>,
    ) -> bool {
        dims.iter().all(|d| match d {
            PackedDimension::Range { left, right, .. } => {
                if let Some(ec) = class_ctx
                    && (expr_refs_class_param(left, ec) || expr_refs_class_param(right, ec))
                {
                    return false;
                }
                const_eval_i64_with_params(left, Some(&elab.parameters)).is_some()
                    && const_eval_i64_with_params(right, Some(&elab.parameters)).is_some()
            }
            PackedDimension::Unsized(_) => true,
        })
    }
    let dt = unwrap_typedef_for_nettype(elab, dt, class_ctx);
    match dt {
        DataType::IntegerVector {
            kind,
            signing,
            dimensions,
            ..
        } => {
            let two_state = matches!(kind, IntegerVectorType::Bit);
            let signed = matches!(signing, Some(Signing::Signed));
            let w = if dimensions.is_empty() || dims_const_evaluable(dimensions, elab, class_ctx) {
                Some(resolve_type_width(
                    dt,
                    Some(&elab.parameters),
                    Some(&elab.typedefs),
                ))
            } else {
                None
            };
            Some((two_state, signed, w))
        }
        DataType::Implicit {
            signing,
            dimensions,
            ..
        } => {
            let signed = matches!(signing, Some(Signing::Signed));
            let w = if dimensions.is_empty() || dims_const_evaluable(dimensions, elab, class_ctx) {
                Some(resolve_type_width(
                    dt,
                    Some(&elab.parameters),
                    Some(&elab.typedefs),
                ))
            } else {
                None
            };
            Some((false, signed, w))
        }
        DataType::IntegerAtom { kind, signing, .. } => {
            let two_state = matches!(
                kind,
                IntegerAtomType::Byte
                    | IntegerAtomType::ShortInt
                    | IntegerAtomType::Int
                    | IntegerAtomType::LongInt
            );
            let signed = match signing {
                Some(s) => matches!(s, Signing::Signed),
                None => !matches!(kind, IntegerAtomType::Time),
            };
            let w = match kind {
                IntegerAtomType::Byte => 8,
                IntegerAtomType::ShortInt => 16,
                IntegerAtomType::Int | IntegerAtomType::Integer => 32,
                IntegerAtomType::LongInt | IntegerAtomType::Time => 64,
            };
            Some((two_state, signed, Some(w)))
        }
        DataType::TypeReference {
            dimensions, ..
        } if !dimensions.is_empty() => {
            // Typedef + extra packed dims (e.g. `logic_t [3:0]`)
            let two_state = is_type_two_state_resolved(dt, &elab.typedef_types);
            let signed = is_type_signed_resolved(dt, &elab.typedef_types);
            let w = if dims_const_evaluable(dimensions, elab, class_ctx) {
                Some(resolve_type_width(
                    dt,
                    Some(&elab.parameters),
                    Some(&elab.typedefs),
                ))
            } else {
                None
            };
            Some((two_state, signed, w))
        }
        _ => None,
    }
}

fn nettype_types_match(
    elab: &ElaboratedModule,
    nt_dt: &DataType,
    other_dt: &DataType,
    class_ctx: Option<&ElaboratedClass>,
    depth: usize,
) -> bool {
    if depth >= 32 {
        return true;
    }
    let a = unwrap_typedef_for_nettype(elab, nt_dt, class_ctx);
    let b = unwrap_typedef_for_nettype(elab, other_dt, class_ctx);

    // Parameterized class type parameter (e.g. `T`) in resolver signature:
    if let (Some(ec), DataType::TypeReference { name, .. }) = (class_ctx, b)
        && name.scopes.is_empty()
        && ec.type_param_names.iter().any(|tp| tp == &name.name.name)
    {
        return true;
    }

    if let (DataType::Real { kind: k1, .. }, DataType::Real { kind: k2, .. }) = (a, b) {
        return k1 == k2;
    }
    if matches!(a, DataType::Real { .. }) || matches!(b, DataType::Real { .. }) {
        return false;
    }

    if let (Some((ts1, sg1, w1)), Some((ts2, sg2, w2))) = (
        resolve_const_integral_shape(a, elab, class_ctx),
        resolve_const_integral_shape(b, elab, class_ctx),
    ) {
        if ts1 != ts2 || sg1 != sg2 {
            return false;
        }
        return match (w1, w2) {
            (Some(x), Some(y)) => x == y,
            // Polymorphic class parameter width (e.g. `[W-1:0]` inside generic class resolver):
            _ if class_ctx.is_some() => true,
            _ => true,
        };
    }

    match (a, b) {
        (DataType::Struct(s1), DataType::Struct(s2)) => {
            if s1.packed != s2.packed || s1.kind != s2.kind || s1.members.len() != s2.members.len() {
                return false;
            }
            for (m1, m2) in s1.members.iter().zip(s2.members.iter()) {
                if m1.declarators.len() != m2.declarators.len() {
                    return false;
                }
                for (d1, d2) in m1.declarators.iter().zip(m2.declarators.iter()) {
                    if d1.name.name != d2.name.name {
                        return false;
                    }
                }
                if !nettype_types_match(elab, &m1.data_type, &m2.data_type, class_ctx, depth + 1) {
                    return false;
                }
            }
            true
        }
        (DataType::Enum(e1), DataType::Enum(e2)) => {
            if e1.members.len() != e2.members.len() {
                return false;
            }
            for (m1, m2) in e1.members.iter().zip(e2.members.iter()) {
                if m1.name.name != m2.name.name {
                    return false;
                }
            }
            true
        }
        // Fallback when either resolved into an unresolved TypeReference (e.g. external alias):
        (DataType::TypeReference { name: n1, .. }, DataType::TypeReference { name: n2, .. }) => {
            nettype_decl_key(n1) == nettype_decl_key(n2) || n1.name.name == n2.name.name
        }
        (DataType::TypeReference { .. }, _) | (_, DataType::TypeReference { .. })
            if class_ctx.is_some() =>
        {
            true
        }
        _ => false,
    }
}

fn check_resolver_no_formal_mutation(
    fd: &crate::ast::decl::FunctionDeclaration,
    formal_name: &str,
    nettype: &str,
    resolver_name: &str,
) -> Result<(), String> {
    fn lvalue_root_ident(e: &Expression) -> Option<&str> {
        match &e.kind {
            ExprKind::Ident(bx_ident1) if (&**bx_ident1).root.is_none() => { let h = &**bx_ident1; h.path.first().map(|s| s.name.name.as_str()) },
            ExprKind::Index { expr, .. } => { lvalue_root_ident(expr) },
            ExprKind::RangeSelect(bx_range_select) => { let expr = &bx_range_select.expr; lvalue_root_ident(expr) },
            ExprKind::MemberAccess(bx_member_access) => { let expr = &bx_member_access.expr; lvalue_root_ident(expr) },
            ExprKind::Paren(expr) => { lvalue_root_ident(expr) },
            _ => None,
        }
    }

    fn walk_expr(
        e: &Expression,
        formal: &str,
        nettype: &str,
        resolver: &str,
    ) -> Result<(), String> {
        let err = |what: &str| {
            Err(format!(
                "nettype '{}' resolution function '{}' {} formal '{}' (IEEE 1800-2023 §6.6.7)",
                nettype, resolver, what, formal
            ))
        };
        match &e.kind {
            ExprKind::AssignExpr { lvalue, rvalue } => {
                if lvalue_root_ident(lvalue) == Some(formal) {
                    return err("modifies input");
                }
                walk_expr(lvalue, formal, nettype, resolver)?;
                walk_expr(rvalue, formal, nettype, resolver)?;
            }
            ExprKind::Unary { op, operand } => {
                if matches!(
                    op,
                    UnaryOp::PreIncr | UnaryOp::PreDecr | UnaryOp::PostIncr | UnaryOp::PostDecr
                ) && lvalue_root_ident(operand) == Some(formal)
                {
                    return err("modifies input");
                }
                walk_expr(operand, formal, nettype, resolver)?;
            }
            ExprKind::Call(bx_call) => {let (func, args) = (&bx_call.func, &bx_call.args);
                let mutating_method = match &func.kind {
                    ExprKind::MemberAccess(bx_member_access1)
                        if lvalue_root_ident(&bx_member_access1.expr) == Some(formal)
                            && matches!(
                                bx_member_access1.member.name.as_str(),
                                "delete" | "push_back" | "push_front" | "pop_back" | "pop_front"
                                    | "insert" | "sort" | "rsort" | "reverse" | "shuffle"
                            ) =>
                    {let (_expr, _member) = (&bx_member_access1.expr, &bx_member_access1.member);
                        true
                    }
                    ExprKind::Ident(bx_ident2)
                        if (&**bx_ident2).root.is_none()
                            && (&**bx_ident2).path.len() >= 2
                            && (&**bx_ident2).path[0].name.name == formal
                            && matches!(
                                (&**bx_ident2).path.last().map(|s| s.name.name.as_str()),
                                Some(
                                    "delete" | "push_back" | "push_front" | "pop_back" | "pop_front"
                                        | "insert" | "sort" | "rsort" | "reverse" | "shuffle"
                                )
                            ) =>
                    { let _h = &**bx_ident2;
                        true
                    }
                    _ => false,
                };
                if mutating_method {
                    return err("mutates/resizes input");
                }
                walk_expr(func, formal, nettype, resolver)?;
                for a in args {
                    walk_expr(a, formal, nettype, resolver)?;
                }
            }
            ExprKind::Binary { left, right, .. } => {
                walk_expr(left, formal, nettype, resolver)?;
                walk_expr(right, formal, nettype, resolver)?;
            }
            ExprKind::Conditional {
                condition,
                then_expr,
                else_expr,
            } => {
                walk_expr(condition, formal, nettype, resolver)?;
                walk_expr(then_expr, formal, nettype, resolver)?;
                walk_expr(else_expr, formal, nettype, resolver)?;
            }
            ExprKind::Paren(x) => {
                walk_expr(x, formal, nettype, resolver)?;
             },
            ExprKind::MemberAccess(bx_member_access2) => {let x = &bx_member_access2.expr;
                walk_expr(x, formal, nettype, resolver)?;
             }
            ExprKind::Index { expr, index } => {
                walk_expr(expr, formal, nettype, resolver)?;
                walk_expr(index, formal, nettype, resolver)?;
            }
            ExprKind::RangeSelect(bx_range_select1) => {let (expr, left, right) = (&bx_range_select1.expr, &bx_range_select1.left, &bx_range_select1.right);
                walk_expr(expr, formal, nettype, resolver)?;
                walk_expr(left, formal, nettype, resolver)?;
                walk_expr(right, formal, nettype, resolver)?;
            }
            ExprKind::Concatenation(xs) => {
                for x in xs {
                    walk_expr(x, formal, nettype, resolver)?;
                }
            }
            ExprKind::AssignmentPattern(items) => {
                for it in items {
                    walk_expr(it.expr(), formal, nettype, resolver)?;
                }
            }
            ExprKind::TypedPattern { pattern, .. } => {
                walk_expr(pattern, formal, nettype, resolver)?;
            }
            ExprKind::SystemCall(bx_system_call) => {let args = &bx_system_call.args;
                for a in args {
                    walk_expr(a, formal, nettype, resolver)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn walk_stmt(
        s: &Statement,
        formal: &str,
        nettype: &str,
        resolver: &str,
        shadowed: &mut bool,
    ) -> Result<(), String> {
        if *shadowed {
            return Ok(());
        }
        match &s.kind {
            StatementKind::BlockingAssign { lvalue, rvalue }
            | StatementKind::NonblockingAssign { lvalue, rvalue, .. } => {
                if lvalue_root_ident(lvalue) == Some(formal) {
                    return Err(format!(
                        "nettype '{}' resolution function '{}' modifies input formal '{}' (IEEE 1800-2023 §6.6.7)",
                        nettype, resolver, formal
                    ));
                }
                walk_expr(lvalue, formal, nettype, resolver)?;
                walk_expr(rvalue, formal, nettype, resolver)?;
            }
            StatementKind::Expr(e) => walk_expr(e, formal, nettype, resolver)?,
            StatementKind::Return(Some(e)) => walk_expr(e, formal, nettype, resolver)?,
            StatementKind::If {
                condition,
                then_stmt,
                else_stmt,
                ..
            } => {
                walk_expr(condition, formal, nettype, resolver)?;
                walk_stmt(then_stmt, formal, nettype, resolver, shadowed)?;
                if let Some(eb) = else_stmt {
                    walk_stmt(eb, formal, nettype, resolver, shadowed)?;
                }
            }
            StatementKind::Case { expr, items, .. } => {
                walk_expr(expr, formal, nettype, resolver)?;
                for it in items {
                    for p in &it.patterns {
                        walk_expr(p, formal, nettype, resolver)?;
                    }
                    walk_stmt(&it.stmt, formal, nettype, resolver, shadowed)?;
                }
            }
            StatementKind::For {
                init,
                condition,
                step,
                body,
            } => {
                let mut loop_shadow = false;
                for fi in init {
                    match fi {
                        ForInit::VarDecl { name, init: e, .. } => {
                            walk_expr(e, formal, nettype, resolver)?;
                            if name.name == formal {
                                loop_shadow = true;
                            }
                        }
                        ForInit::Assign { lvalue, rvalue } => {
                            if lvalue_root_ident(lvalue) == Some(formal) {
                                return Err(format!(
                                    "nettype '{}' resolution function '{}' modifies input formal '{}' (IEEE 1800-2023 §6.6.7)",
                                    nettype, resolver, formal
                                ));
                            }
                            walk_expr(lvalue, formal, nettype, resolver)?;
                            walk_expr(rvalue, formal, nettype, resolver)?;
                        }
                    }
                }
                if !loop_shadow {
                    if let Some(c) = condition {
                        walk_expr(c, formal, nettype, resolver)?;
                    }
                    for st in step {
                        walk_expr(st, formal, nettype, resolver)?;
                    }
                    walk_stmt(body, formal, nettype, resolver, shadowed)?;
                }
            }
            StatementKind::Foreach { array, vars, body } => {
                walk_expr(array, formal, nettype, resolver)?;
                if !vars.iter().flatten().any(|v| v.name == formal) {
                    walk_stmt(body, formal, nettype, resolver, shadowed)?;
                }
            }
            StatementKind::While { condition, body }
            | StatementKind::DoWhile { body, condition } => {
                walk_expr(condition, formal, nettype, resolver)?;
                walk_stmt(body, formal, nettype, resolver, shadowed)?;
            }
            StatementKind::Repeat { count, body } => {
                walk_expr(count, formal, nettype, resolver)?;
                walk_stmt(body, formal, nettype, resolver, shadowed)?;
            }
            StatementKind::Forever { body } => {
                walk_stmt(body, formal, nettype, resolver, shadowed)?;
            }
            StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
                let mut inner_shadow = *shadowed;
                for st in stmts.iter() {
                    walk_stmt(st, formal, nettype, resolver, &mut inner_shadow)?;
                    if inner_shadow {
                        break;
                    }
                }
            }
            StatementKind::VarDecl { declarators, .. } => {
                for d in declarators {
                    if let Some(init) = &d.init {
                        walk_expr(init, formal, nettype, resolver)?;
                    }
                    if d.name.name == formal {
                        *shadowed = true;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    let mut shadowed = false;
    for st in fd.items.iter() {
        walk_stmt(st, formal_name, nettype, resolver_name, &mut shadowed)?;
    }
    Ok(())
}

/// §6.6.7 constraints on a nettype resolution function, checked at elaboration
/// where a wrong one can still be reported instead of silently mis-resolving.
pub(super) fn validate_resolver(
    elab: &ElaboratedModule,
    nettype: &str,
    name: &str,
) -> Result<(), String> {
    // A call to a name that resolves to nothing lands on `eval_call_inner`'s
    // terminal fallback, which returns `Value::zero(32)` — a misspelled or
    // out-of-scope resolver would silently drive the net to 0, and
    // single-driver nets (routed through the resolver too) would regress from
    // always-correct to silently wrong.
    let (fd, class_ctx) = match lookup_resolver_full(elab, name) {
        ResolverLookup::Found { fd, class_ctx } => (fd, class_ctx),
        ResolverLookup::NonStaticMethod {
            class_name,
            method_name,
        } => {
            return Err(format!(
                "nettype '{}' names class method '{}::{}', which is not `static` \
                 (IEEE 1800-2023 §6.6.7)",
                nettype, class_name, method_name
            ));
        }
        ResolverLookup::Missing => {
            return Err(format!(
                "nettype '{}' names resolution function '{}', which is not declared \
                 (IEEE 1800-2023 §6.6.7)",
                nettype, name
            ));
        }
    };

    // §6.6.7: "A resolution function shall be automatic (or preserve no state
    // information)". A static one is accepted when it writes each static
    // variable it reads earlier in the same call, as `res = 0.0;` before the
    // accumulating loop does. One that reads a value left by the previous call
    // would resolve to a stale value rather than an error, so it is rejected.
    // Note: class methods have automatic lifetime by default (§8.6) unless
    // explicitly declared `static`.
    let is_automatic = fd.lifetime == Some(crate::ast::types::Lifetime::Automatic)
        || (class_ctx.is_some() && fd.lifetime != Some(crate::ast::types::Lifetime::Static));
    if !is_automatic
        && let Err(var) = super::resolver_state::static_carried_variable(elab, fd)
    {
        return Err(format!(
            "nettype '{}' resolution function '{}' is static and reads {} before writing it, \
             so it preserves state between calls; declare it `automatic` or write the variable \
             first (IEEE 1800-2023 6.6.7)",
            nettype, name, var
        ));
    }

    // §6.6.7: the function takes a single input formal that is a DYNAMIC
    // UNPACKED ARRAY of the nettype's data type.
    // Only checked for an ANSI declaration: a non-ANSI `function f; input T d[];`
    // parses its ports into the body, leaving `ports` empty.
    if !fd.ports.is_empty() {
        if fd.ports.len() != 1 {
            return Err(format!(
                "nettype '{}' resolution function '{}' takes {} formals; it must take exactly one, \
                 a dynamic array of the nettype data type (IEEE 1800-2023 §6.6.7)",
                nettype,
                name,
                fd.ports.len()
            ));
        }
        let port = &fd.ports[0];
        if !matches!(port.direction, PortDirection::Input) {
            return Err(format!(
                "nettype '{}' resolution function '{}' declares formal '{}' as {:?}; it must be an \
                 `input` (IEEE 1800-2023 §6.6.7)",
                nettype, name, port.name.name, port.direction
            ));
        }
        let (eff_dims, typedef_elem): (std::borrow::Cow<'_, [UnpackedDimension]>, Option<&DataType>) =
            if !port.dimensions.is_empty() {
                (std::borrow::Cow::Borrowed(&port.dimensions), None)
            } else if let DataType::TypeReference {
                name: ptn,
                dimensions,
                ..
            } = &port.data_type
                && dimensions.is_empty()
            {
                let td_dims = lookup_scoped_type(ptn, &elab.typedef_unpacked_dims)
                    .or_else(|| {
                        class_ctx.and_then(|ec| ec.typedef_unpacked_dims.get(&ptn.name.name))
                    });
                let td_elem = lookup_scoped_type(ptn, &elab.typedef_types).or_else(|| {
                    class_ctx.and_then(|ec| ec.typedef_targets.get(&ptn.name.name))
                });
                match td_dims {
                    Some(d) => (std::borrow::Cow::Borrowed(d.as_slice()), td_elem),
                    None => (std::borrow::Cow::Borrowed(&port.dimensions), None),
                }
            } else {
                (std::borrow::Cow::Borrowed(&port.dimensions), None)
            };

        if eff_dims.len() != 1 || !matches!(eff_dims[0], UnpackedDimension::Unsized(_)) {
            return Err(format!(
                "nettype '{}' resolution function '{}' formal '{}' must be a single-dimensional \
                 dynamic array `[]` of the nettype data type (IEEE 1800-2023 §6.6.7)",
                nettype, name, port.name.name
            ));
        }

        if let Some(nt_dt) = elab.typedef_types.get(nettype) {
            let elem_dt = typedef_elem.unwrap_or(&port.data_type);
            if !nettype_types_match(elab, nt_dt, elem_dt, class_ctx, 0) {
                return Err(format!(
                    "nettype '{}' resolution function '{}' formal '{}' element type does not match \
                     nettype data type (IEEE 1800-2023 §6.6.7)",
                    nettype, name, port.name.name
                ));
            }
            if !nettype_types_match(elab, nt_dt, &fd.return_type, class_ctx, 0) {
                return Err(format!(
                    "nettype '{}' resolution function '{}' return type does not match \
                     nettype data type (IEEE 1800-2023 §6.6.7)",
                    nettype, name
                ));
            }
        }

        check_resolver_no_formal_mutation(fd, &port.name.name, nettype, name)?;
    }

    Ok(())
}

pub fn is_type_real(dt: &DataType) -> bool {
    matches!(dt, DataType::Real { .. })
}

/// `is_type_real` that resolves a type reference through the typedef/nettype
/// table, so `nettype real rn; rn n;` (and `typedef real r_t; r_t v;`) mark the
/// signal `is_real`. Without this a real-typed NET kept `is_real == false` and
/// read back as its raw f64 bit pattern (3.5 printed as 4615063718147915776).
/// Same bounded iterative walk as `is_type_signed_resolved` — a malformed
/// typedef cycle must diagnose, never overflow the stack.
pub fn is_type_real_resolved(dt: &DataType, typedef_types: &HashMap<String, DataType>) -> bool {
    real_kind_resolved(dt, typedef_types).is_some()
}

/// The real type `dt` names, followed through the typedef table like
/// `is_type_real_resolved`; `None` for a type that is not real.
pub fn real_kind_resolved(
    dt: &DataType,
    typedef_types: &HashMap<String, DataType>,
) -> Option<crate::ast::types::RealType> {
    let mut cur = dt;
    for _ in 0..64 {
        if let DataType::Real { kind, .. } = cur {
            return Some(*kind);
        }
        let DataType::TypeReference { name, .. } = cur else {
            break;
        };
        let key = &name.name.name;
        let inner = lookup_scoped_type(name, typedef_types);
        match inner {
            Some(next) if !matches!(next, DataType::TypeReference { name: n, .. } if &n.name.name == key) => {
                cur = next
            }
            _ => break,
        }
    }
    match cur {
        DataType::Real { kind, .. } => Some(*kind),
        _ => None,
    }
}

/// §6.12, §6.20.2: `v` assigned to a value of real type `kind`. A `real` or
/// `realtime` holds an IEEE 754 binary64 value; a `shortreal` holds a binary32
/// value, so the double rounds to the nearest single (`0.1` reads back as
/// `64'h3fb99999a0000000`).
pub fn conform_to_real_kind(v: &Value, kind: crate::ast::types::RealType) -> Value {
    let f = v.to_f64();
    Value::from_f64(match kind {
        crate::ast::types::RealType::ShortReal => f as f32 as f64,
        _ => f,
    })
}

/// `conform_to_real_kind` for the declared type `dt`; `None` when `dt` is not
/// a real type.
pub fn conform_to_real_type(
    dt: &DataType,
    typedef_types: &HashMap<String, DataType>,
    v: &Value,
) -> Option<Value> {
    real_kind_resolved(dt, typedef_types).map(|k| conform_to_real_kind(v, k))
}

pub fn is_type_shortreal_resolved(
    dt: &DataType,
    typedef_types: &HashMap<String, DataType>,
) -> bool {
    let mut cur = dt;
    for _ in 0..64 {
        if matches!(
            cur,
            DataType::Real {
                kind: crate::ast::types::RealType::ShortReal,
                ..
            }
        ) {
            return true;
        }
        if matches!(cur, DataType::Real { .. }) {
            return false;
        }
        let DataType::TypeReference { name, .. } = cur else {
            break;
        };
        let key = &name.name.name;
        let inner = lookup_scoped_type(name, typedef_types);
        match inner {
            Some(next) if !matches!(next, DataType::TypeReference { name: n, .. } if &n.name.name == key) => {
                cur = next
            }
            _ => break,
        }
    }
    matches!(
        cur,
        DataType::Real {
            kind: crate::ast::types::RealType::ShortReal,
            ..
        }
    )
}

/// `is_type_signed` that resolves a typedef reference (`typedef logic signed
/// [7:0] t; t v;`) against the typedef table so `v` inherits the underlying
/// type's signedness. Without this a signed typedef var read as unsigned,
/// e.g. `t'(-16) !== -16` failed on the high bits.
pub fn is_type_signed_resolved(dt: &DataType, typedef_types: &HashMap<String, DataType>) -> bool {
    // Walk the chain ITERATIVELY under the same bound `resolve_typedef_chain`
    // uses. This was recursive with a guard against a DIRECT self-reference
    // only (`typedef T T;`), so a cycle through two names —
    // `typedef T1; typedef T1 T2; typedef T2 T1;` — recursed until the stack
    // overflowed and the process ABORTED (ivtest sv_typedef_circular1/2).
    // Malformed input must be diagnosed, never crash the tool.
    let mut cur = dt;
    for _ in 0..64 {
        let DataType::TypeReference {
            name, dimensions, ..
        } = cur
        else {
            break;
        };
        // §7.4.1: a packed array of a named signed type is unsigned as a whole.
        if !dimensions.is_empty() {
            return false;
        }
        let key = &name.name.name;
        // §26.3: scoped `P::T` prefers the qualified registration.
        let inner = lookup_scoped_type(name, typedef_types);
        match inner {
            // Self-referential name: stop here, as before.
            Some(next) if !matches!(next, DataType::TypeReference { name: n, .. } if &n.name.name == key) => {
                cur = next
            }
            _ => break,
        }
    }
    // §6.19: an enum's signedness is its BASE type's, and that base may itself
    // be a typedef (`typedef byte sb_t; typedef enum sb_t {B0=-2,…} eb_t;`).
    // `is_type_signed` cannot resolve it without the table, so the enum read
    // unsigned and `e < 0` was false.
    if let DataType::Enum(e) = cur {
        if !e.dimensions.is_empty() {
            return false;
        }
        return match e.base_type.as_deref() {
            Some(bt) => is_type_signed_resolved(bt, typedef_types),
            None => true, // default base is `int` — signed
        };
    }
    is_type_signed(cur)
}

/// Returns the default value for a type: 0 for 2-state types, X for 4-state types.
/// §6.20.2 + §5.7.1: signedness of an UNTYPED parameter, taken from its value.
/// An unsized decimal (`parameter P = 240;`) is a signed int, but a SIZED
/// literal is unsigned unless it carries the `s` designator — so
/// `parameter P = 8'hF0;` is 240, not -16. Untyped parameters were marked
/// signed unconditionally, which made `P > 100` false.
///
/// An expression follows §11.8.1 over the shapes `untyped_param_width` sizes:
/// signed only when every operand is. Now that such a parameter keeps its
/// self-determined width, the old signed default for them would turn
/// `UP + SP` (8-bit, one operand unsigned) into -6 instead of 250. Any other
/// shape keeps the signed default.
pub fn untyped_param_is_signed(init: &Expression, params: &HashMap<String, Value>) -> bool {
    let s = |x: &Expression| untyped_param_is_signed(x, params);
    let lookup = |name: &str| params.get(name).filter(|v| !v.is_real).map(|v| v.is_signed);
    match &init.kind {
        // An unsized decimal is signed, an unsized based literal (`'hFF`)
        // is not unless it carries `s` (§5.7.1) — the parser records both.
        ExprKind::Number(bx_number)
            if matches!(&**bx_number, NumberLiteral::Integer { .. }) => { let NumberLiteral::Integer {  signed, ..  } = &**bx_number else { unreachable!() }; *signed },
        ExprKind::Paren(inner) => s(inner),
        ExprKind::StringLiteral(_) => false,
            ExprKind::Concatenation(_) => false,
            ExprKind::Replication(_bx_replication) => false,
            ExprKind::RangeSelect(_bx_range_select2) => false,
        ExprKind::Ident(bx_ident3) if (&**bx_ident3).root.is_none() && (&**bx_ident3).path.len() == 1 => { let h = &**bx_ident3;
            if !h.path[0].selects.is_empty() {
                return true;
            }
            let raw = h.path[0].name.name.as_str();
            lookup(raw)
                .or_else(|| lookup(crate::sv_parser::strip_unit_scope_name(raw).unwrap_or(raw)))
                .unwrap_or(true)
        }
        ExprKind::MemberAccess(bx_member_access3) => { let (expr, member) = (&bx_member_access3.expr, &bx_member_access3.member); match &expr.kind {
            ExprKind::Ident(bx_ident4) if (&**bx_ident4).root.is_none() && (&**bx_ident4).path.len() == 1 => { let h = &**bx_ident4;
                lookup(&format!("{}::{}", h.path[0].name.name, member.name)).unwrap_or(true)
            }
            _ => true,
        } },
        ExprKind::Unary { op, operand } => match op {
            UnaryOp::Plus | UnaryOp::Minus | UnaryOp::BitNot => s(operand),
            UnaryOp::LogNot
            | UnaryOp::BitAnd
            | UnaryOp::BitNand
            | UnaryOp::BitOr
            | UnaryOp::BitNor
            | UnaryOp::BitXor
            | UnaryOp::BitXnor => false,
            _ => true,
        },
        ExprKind::Binary { op, left, right } => match op {
            BinaryOp::Add
            | BinaryOp::Sub
            | BinaryOp::Mul
            | BinaryOp::Div
            | BinaryOp::Mod
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
            | BinaryOp::BitXnor => s(left) && s(right),
            BinaryOp::Eq
            | BinaryOp::Neq
            | BinaryOp::CaseEq
            | BinaryOp::CaseNeq
            | BinaryOp::WildcardEq
            | BinaryOp::WildcardNeq
            | BinaryOp::Lt
            | BinaryOp::Leq
            | BinaryOp::Gt
            | BinaryOp::Geq
            | BinaryOp::LogAnd
            | BinaryOp::CondAnd
            | BinaryOp::LogOr
            | BinaryOp::LogImplies
            | BinaryOp::LogEquiv => false,
            BinaryOp::ShiftLeft
            | BinaryOp::ShiftRight
            | BinaryOp::ArithShiftLeft
            | BinaryOp::ArithShiftRight
            | BinaryOp::Power => s(left),
            _ => true,
        },
        ExprKind::Conditional {
            then_expr,
            else_expr,
            ..
        } => s(then_expr) && s(else_expr),
        ExprKind::SystemCall(bx_system_call1) if bx_system_call1.name == "$unsigned" => { let _name = &bx_system_call1.name; false },
        // §11.4.13: `inside` is an unsigned bit; §13.4.1: a call has its
        // function's return type, the same one `untyped_param_width` sizes by.
        ExprKind::Inside(_bx_inside) => { false },
        ExprKind::Call(bx_call1) => { let func = &bx_call1.func; const_context::function_type_resolved(func, params)
            .filter(|t| t.integral)
            .is_none_or(|t| t.signed) },
        _ => true,
    }
}

/// §6.20.2: a package parameter's DECLARED type fixes its signedness, as a
/// module parameter's does. The package paths only ever SET the flag, so a
/// signed initializer leaked into an unsigned parameter: `parameter bit B = 1`
/// read as a signed 1-bit -1, and `B === 1` was false. Only an untyped,
/// unranged parameter takes the signedness of its value.
pub(super) fn pkg_param_is_signed(
    dt: &DataType,
    init: Option<&Expression>,
    typedef_types: &HashMap<String, DataType>,
    params: &HashMap<String, Value>,
) -> bool {
    match dt {
        DataType::Implicit {
            signing: None,
            dimensions,
            ..
        } if dimensions.is_empty() => init
            .map(|i| untyped_param_is_signed(i, params))
            .unwrap_or(true),
        _ => is_type_signed_resolved(dt, typedef_types),
    }
}

pub fn default_value_for_type_resolved(
    dt: &DataType,
    width: u32,
    typedef_types: &HashMap<String, DataType>,
) -> Value {
    let resolved = resolve_typedef_chain(dt, typedef_types);
    // §7.3 / §7.3.1: an untagged union default-initializes from its FIRST
    // member only (if that member is 4-state, the union starts all X even when
    // later members are 2-state; if it is 2-state, those bits start 0).
    if let DataType::Struct(su) = resolved
        && matches!(su.kind, StructUnionKind::Union)
        && !su.tagged
    {
        if su.packed && is_type_two_state_resolved(resolved, typedef_types) {
            return Value::zero(width);
        }
        let mut out = Value::new(width);
        if let Some(first_m) = su.members.first() {
            let first_dt = resolve_typedef_chain(&first_m.data_type, typedef_types);
            let fw = resolve_type_width_inner::<HashMap<String, Value>>(
                first_dt,
                None,
                None,
                Some(typedef_types),
                None,
            )
            .min(width);
            if fw > 0 {
                let first_v =
                    default_value_for_type_resolved(first_dt, fw, typedef_types);
                out.copy_bits_from(0, &first_v, 0, fw as usize);
            }
        }
        return out;
    }
    // §6.8, §6.19.2: a packed struct or enum may reach a two-state
    // member or base through a typedef.
    if matches!(resolved, DataType::Struct(_) | DataType::Enum(_))
        && is_type_two_state_resolved(resolved, typedef_types)
    {
        return Value::zero(width);
    }
    default_value_for_type(resolved, width)
}

/// §6.16, §6.18 (#1826): whether `dt` is `string` or a typedef chain
/// resolving to `string` (without packed dimensions).
pub fn is_type_string_resolved(
    dt: &DataType,
    typedef_types: &HashMap<String, DataType>,
) -> bool {
    matches!(
        resolve_typedef_chain(dt, typedef_types),
        DataType::Simple {
            kind: SimpleType::String,
            ..
        }
    )
}

pub(super) fn default_value_for_type(dt: &DataType, width: u32) -> Value {
    if is_type_real(dt) {
        return Value::from_f64(0.0);
    }
    if matches!(
        dt,
        DataType::Simple {
            kind: SimpleType::String,
            ..
        }
    ) {
        return Value::zero(0);
    }
    // LRM §6.20.3: `chandle` defaults to null. Module-scope `chandle h;`
    // without explicit init must read as 0 so `if (h == null)` works.
    // Class handles via TypeReference are handled at runtime via the
    // VarDecl/init paths (where module.classes is in scope).
    if matches!(
        dt,
        DataType::Simple {
            kind: SimpleType::Chandle,
            ..
        }
    ) {
        return Value::zero(width);
    }
    // §8.4, §8.30, §15.3, §15.4: a handle of a built-in class of package `std`
    // (`mailbox`, `semaphore`, `process`, `weak_reference`) starts null, like a user class's.
    if let DataType::TypeReference { name, .. } = dt
        && name.scopes.iter().all(|s| s.name.name == "std")
        && matches!(
            name.name.name.as_str(),
            "mailbox" | "semaphore" | "process" | "weak_reference"
        )
    {
        return Value::zero(width);
    }
    if is_type_two_state(dt) {
        Value::zero(width)
    } else {
        Value::new(width)
    }
}

/// §23.2.2.3: the net type a port with NO explicit net type still takes.
///
/// A port declared without a data type (`input a`, `output [3:0] y`, or a
/// non-ANSI `input a;` that no net/variable declaration completes) is a net
/// of the default net type, whatever its direction. An ANSI `input` /
/// `inout` whose data type is `logic` (`input logic [3:0] a`) is a net too:
/// the port kind defaults to net for those directions, and `logic` is a
/// valid net data type. Other data types (`int`, `bit`, typedefs, ...) and
/// `var` make a variable, as does an explicitly typed output. A non-ANSI
/// `output d; reg d;` is completed to a variable by the declaration arm,
/// which unregisters the net again.
///
/// Returning None for these left every such port out of `nets`, so VPI
/// reported `vpiReg` for what the standard (and the reference simulator)
/// call a `vpiNet`.
fn implicit_port_net_type(
    direction: Option<PortDirection>,
    var_kw: bool,
    data_type: Option<&DataType>,
    ansi: bool,
) -> Option<NetType> {
    if var_kw || matches!(direction, Some(PortDirection::Ref)) {
        return None;
    }
    match data_type {
        None | Some(DataType::Implicit { .. }) => Some(NetType::Wire),
        Some(DataType::IntegerVector {
            kind: IntegerVectorType::Logic,
            ..
        }) if ansi && matches!(direction, Some(PortDirection::Input | PortDirection::Inout)) => {
            Some(NetType::Wire)
        }
        _ => None,
    }
}

/// The net type of an ANSI port: the declared one, else the §23.2.2.3
/// implicit one (`output o` and `input logic i` are wires).
pub(super) fn ansi_port_net_type(port: &AnsiPort) -> Option<NetType> {
    port.net_type.or_else(|| {
        implicit_port_net_type(port.direction, port.var_kw, port.data_type.as_ref(), true)
    })
}

/// The net type of a non-ANSI port declaration (`output o;` is a wire).
pub(super) fn port_decl_net_type(pd: &PortDeclaration) -> Option<NetType> {
    pd.net_type
        .or_else(|| implicit_port_net_type(Some(pd.direction), false, Some(&pd.data_type), false))
}

/// §6.9 / §6.9.1: whether a declared type is a vector (has a packed
/// dimension, equal bounds included, or is a packed structure) rather than a
/// scalar. Follows typedefs without changing the dimension tables used for
/// §7.4 selects and §20.7 array queries.
pub(super) fn declared_vector_shape(
    data_type: Option<&DataType>,
    typedef_types: &HashMap<String, DataType>,
) -> bool {
    let mut dt = data_type;
    for _ in 0..64 {
        match dt {
            Some(DataType::TypeReference {
                name: ty,
                dimensions,
                ..
            }) if dimensions.is_empty() => {
                dt = lookup_scoped_type(ty, typedef_types);
            }
            Some(
                DataType::IntegerVector { dimensions, .. }
                | DataType::Implicit { dimensions, .. }
                | DataType::TypeReference { dimensions, .. },
            ) => return !dimensions.is_empty(),
            Some(DataType::Struct(st)) => return st.packed,
            Some(DataType::Enum(et)) => {
                // §6.19 / §7.4.1 / §10.3.3: an enum keeps its base's
                // shape, including a one-bit packed vector or scalar logic.
                if !et.dimensions.is_empty() {
                    return true;
                }
                dt = et.base_type.as_deref();
            }
            _ => return false,
        }
    }
    false
}

/// Record every semantic property carried by a built-in net type.  Keeping
/// this in one helper prevents elaboration paths from setting an initial value
/// while forgetting the metadata needed after a driver changes or releases.
pub(super) fn register_net_type(
    elab: &mut ElaboratedModule,
    name: &str,
    net_type: NetType,
    data_type: Option<&DataType>,
) {
    if declared_vector_shape(data_type, &elab.typedef_types) {
        elab.vector_nets.insert(name.to_string());
    }
    elab.nets.insert(name.to_string());
    elab.net_types.insert(name.to_string(), net_type);
    if matches!(net_type, NetType::Supply0 | NetType::Supply1) {
        elab.supply_nets.insert(name.to_string());
    }
    if let Some(kind) = ResolvedNetKind::from_net_type(net_type) {
        elab.resolved_net_kinds.insert(name.to_string(), kind);
    }
    if matches!(net_type, NetType::Interconnect) {
        elab.interconnect_nets.insert(name.to_string());
    }
}

/// `register_net_type` for a net declaration, with the charge strength it
/// gives a trireg (§6.3.2.1).
pub(super) fn register_declared_net(elab: &mut ElaboratedModule, name: &str, nd: &NetDeclaration) {
    register_net_type(elab, name, nd.net_type, Some(&nd.data_type));
    let charge = match nd.strength() {
        Some("small") => 1,
        Some("large") => 4,
        _ => return,
    };
    if let Some(ResolvedNetKind::ChargeStorage(level)) = elab.resolved_net_kinds.get_mut(name) {
        *level = charge;
    }
}

pub(super) fn unregister_net_type(elab: &mut ElaboratedModule, name: &str) {
    elab.nets.remove(name);
    elab.net_types.remove(name);
    elab.vector_nets.remove(name);
    elab.supply_nets.remove(name);
    elab.resolved_net_kinds.remove(name);
    elab.interconnect_nets.remove(name);
}

pub(super) fn default_net_value(net_type: NetType, width: u32, is_real: bool) -> Value {
    if is_real {
        return Value::from_f64(0.0);
    }
    match net_type {
        NetType::Supply0 | NetType::Tri0 => Value::zero(width),
        NetType::Supply1 | NetType::Tri1 => Value::ones(width),
        // §6.6.4: charge storage has no retained value until first driven.
        NetType::TriReg => Value::all_x(width),
        NetType::Wire
        | NetType::Tri
        | NetType::Wand
        | NetType::Wor
        | NetType::TriAnd
        | NetType::TriOr
        | NetType::Uwire
        | NetType::Interconnect => Value::all_z(width),
        NetType::Wreal => Value::from_f64(0.0),
    }
}

pub(super) fn default_port_value(
    direction: Option<PortDirection>,
    data_type: Option<&DataType>,
    width: u32,
    is_real: bool,
    net_type: Option<NetType>,
    typedef_types: &HashMap<String, DataType>,
) -> Value {
    if is_real {
        return Value::from_f64(0.0);
    }
    if let Some(net_type) = net_type {
        return default_net_value(net_type, width, false);
    }
    let two_state = data_type
        .map(|dt| is_type_two_state_resolved(dt, typedef_types))
        .unwrap_or(false);
    if matches!(direction, Some(PortDirection::Input | PortDirection::Inout)) {
        if two_state {
            Value::zero(width)
        } else {
            Value::all_z(width)
        }
    } else if two_state {
        // §6.8: an `output bit` port is a 2-state variable, 0 until written.
        Value::zero(width)
    } else {
        Value::new(width)
    }
}

/// Returns true for 2-state types (bit, byte, shortint, int, longint) whose default is 0.
/// `is_type_two_state` that resolves a typedef against the type table first.
///
/// §6.8 + Table 6-7: a 2-STATE variable initializes to 0, a 4-state one to x,
/// and §6.18 makes a typedef a pure ALIAS that cannot change that. The plain
/// predicate has no `TypeReference` arm, so a variable reached through a
/// typedef (`typedef bit [7:0] bt8; bt8 a;`) was treated as 4-state and came
/// up x — while the identical direct declaration came up 0. Silent, and it
/// changed which branch of `if (a == 0)` was taken.
pub fn is_type_two_state_resolved(
    dt: &DataType,
    typedef_types: &HashMap<String, DataType>,
) -> bool {
    let resolved = resolve_typedef_chain(dt, typedef_types);
    // §6.19.2: likewise for an enum whose BASE is reached through a typedef.
    if let DataType::Enum(e) = resolved {
        return match e.base_type.as_deref() {
            Some(bt) => is_type_two_state_resolved(bt, typedef_types),
            // §6.19: with NO base type the default is `int`, which is
            // 2-state. Match `is_type_two_state` (`unwrap_or(true)`): a bare
            // `enum {A0,A1} k;` default-initializes to 0, not x.
            None => true,
        };
    }
    // §7.2.1 / §7.3.1: a packed struct or union whose members are all 2-state
    // is 2-state (it starts at 0); one 4-state member makes it 4-state.
    // Members are reached through typedefs here.
    if let DataType::Struct(su) = resolved {
        return su.packed
            && !su.members.is_empty()
            && su
                .members
                .iter()
                .all(|m| is_type_two_state_resolved(&m.data_type, typedef_types));
    }
    is_type_two_state(resolved)
}

pub fn is_type_two_state(dt: &DataType) -> bool {
    match dt {
        DataType::IntegerVector { kind, .. } => matches!(kind, IntegerVectorType::Bit),
        DataType::IntegerAtom { kind, .. } => matches!(
            kind,
            IntegerAtomType::Byte
                | IntegerAtomType::ShortInt
                | IntegerAtomType::Int
                | IntegerAtomType::LongInt
        ),
        DataType::Real { .. } => true,
        // §6.19.2: an enum's state-ness follows its BASE type — `enum bit
        // [3:0] {...} e;` default-initializes to 0, `enum reg [3:0]` to x.
        // §6.19: with NO base type the default is `int` — 2-STATE, so a bare
        // `enum {A0,A1} k;` initializes to 0 (it read x before).
        DataType::Enum(e) => e
            .base_type
            .as_deref()
            .map(is_type_two_state)
            .unwrap_or(true),
        // §7.2.1 / §7.3.1: a packed struct or union is 2-state when every
        // member is (a typedef'd member is not resolved here: 4-state).
        DataType::Struct(su) => {
            su.packed
                && !su.members.is_empty()
                && su.members.iter().all(|m| is_type_two_state(&m.data_type))
        }
        _ => false,
    }
}

/// Ceil-log2 (number of bits to index `n` values): `$clog2(n)`. 0 for n<=1.
pub(super) fn ceil_log2(n: u64) -> u64 {
    if n <= 1 {
        return 0;
    }
    let mut res = 0u64;
    let mut t = n - 1;
    while t > 0 {
        t >>= 1;
        res += 1;
    }
    res
}

/// §6.23 `type(expr_or_type)` canonical per-type constant. The same concrete
/// type must map to the same key no matter how it is spelled (`type(SAMPLE)`
/// via a `six_t` param and `type(six_t)` via the typedef both give the
/// `bit [5:0]` key), while two-state vs four-state (`bit` vs `logic`) differ,
/// so `type(bit[5:0]) != type(logic[5:0])` evaluates true. Bits:
/// kind(3) | two-state(1) | signed(1) | width(42). std::intunsigned is a big
/// enough public output for any packed width; the returned value is meant for
/// equality comparing type-op expressions, not general arithmetic.
pub fn type_op_key(dt: &DataType, typedef_types: &HashMap<String, DataType>) -> u64 {
    let width = resolve_type_width(dt, None, None);
    let kind = match dt {
        DataType::IntegerVector { .. } | DataType::IntegerAtom { .. } => 1u64,
        DataType::Enum(_) => 2,
        DataType::Real { .. } => 3,
        DataType::Struct(s) => if s.packed { 4 } else { 5 },
        // An UNRESOLVED typedef reference (eager folding before the typedef
        // table is fully populated): derive a stable per-name key so equal
        // names fold equal while differing from concrete types. The low
        // 44 bits hold a hash of the qualified name.
        DataType::TypeReference { name, dimensions, .. } => {
            let mut h: u64 = 0xcbf2_9ce4_8422_2325;
            let mut s = name.name.name.as_str().to_string();
            for sc in &name.scopes {
                s = format!("{}::{}", sc.name.name.as_str(), s);
            }
            s.push('[');
            for d in dimensions {
                s.push_str(&format!("{:?}", d));
            }
            s.push(']');
            for b in s.bytes() {
                h ^= b as u64;
                h = h.wrapping_mul(0x1000_0000_01b3);
            }
            return 6u64 << 44 | (h & 0x0f_ffff_ffff);
        }
        _ => 6,
    };
    (kind << 44)
        | ((is_type_two_state_resolved(dt, typedef_types) as u64) << 43)
        | ((is_type_signed_resolved(dt, typedef_types) as u64) << 42)
        | ((width as u64) & 0x3_ffff_ffff)
}
