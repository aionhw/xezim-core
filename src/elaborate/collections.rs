use super::*;

/// Fully resolve a `DataType` through a chain of typedef aliases
/// (`typedef A B; typedef B C; typedef C struct{…}`). A single
/// `typedef_types.get(name)` only peels one level, so a struct reached through
/// several aliases (black-parrot's CCE types) loses its layout. Follow the chain
/// until a non-`TypeReference` (or an unresolved name) is hit; a small iteration
/// guard prevents looping on recursive typedefs (caught separately at decl time).
/// IEEE 1800-2023 §7.4.5 / §7.8: the dimension at which an unpacked array's
/// ELEMENT becomes a collection of its own, after one or more leading
/// dimensions: the innermost one (`int q[3][$]`, `int a[2][k_t]`), or the
/// FIRST associative one when more dimensions follow it (`int
/// v[2][string][string]`, `int d[][string][string]`: every `v[i]` is an
/// associative array of associative arrays). Requiring the innermost
/// dimension to be the only collection left `v[0]` unregistered, so
/// `v[0]["A"]["B"] = 7` was lost.
pub fn coll_elem_split(dims: &[UnpackedDimension]) -> Option<usize> {
    if dims.len() < 2 {
        return None;
    }
    let is_fixed = |d: &UnpackedDimension| {
        matches!(
            d,
            UnpackedDimension::Range { .. } | UnpackedDimension::Expression { .. }
        )
    };
    if let Some(k) = dims
        .iter()
        .position(|d| matches!(d, UnpackedDimension::Associative { .. }))
        && k >= 1
        && k + 1 < dims.len()
    {
        return Some(k);
    }
    if let Some(k) = dims.iter().position(|d| {
        matches!(
            d,
            UnpackedDimension::Unsized(_) | UnpackedDimension::Queue { .. }
        )
    }) && k >= 1
        && dims[k + 1..].iter().all(is_fixed)
    {
        return Some(k);
    }
    matches!(
        dims[dims.len() - 1],
        UnpackedDimension::Unsized(_)
            | UnpackedDimension::Queue { .. }
            | UnpackedDimension::Associative { .. }
    )
    .then_some(dims.len() - 1)
}

pub fn resolve_typedef_chain<'a>(
    dt: &'a DataType,
    typedef_types: &'a HashMap<String, DataType>,
) -> &'a DataType {
    let mut cur = dt;
    for _ in 0..64 {
        let DataType::TypeReference { name, .. } = cur else {
            break;
        };
        // §26.3: a SCOPED reference (`P::T`) names the package's typedef and
        // must not be captured by a same-named local — try the qualified key
        // first (package walks register both spellings).
        let scoped = lookup_scoped_type(name, typedef_types);
        match scoped {
            Some(next) => cur = next,
            None => break,
        }
    }
    cur
}

/// §7.8.4: the index type of one associative dimension.
#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum KeyKind {
    /// `[*]`: any integral index (§7.8.1).
    Wildcard,
    /// `[string]` (§7.8.2).
    String,
    /// An integral index type of the given width and signedness (§7.8.4).
    Integral { width: u32, signed: bool, two_state: bool },
    /// A named index type not resolved here — a class (§7.8.5), an enum,
    /// or a type parameter bound per specialization.
    Typed(String),
    /// An index type whose width could not be resolved at elaboration.
    Unknown,
}

/// The kind of one unpacked dimension of a collection (§7.4).
#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Dim {
    /// `[N]` / `[L:R]` (§7.4.2), with its inclusive `(lo, hi)` index bounds
    /// when they fold at elaboration (`[3:1]` is `(1, 3)`); `None` when a
    /// bound depends on a class parameter, so a specialization's own size
    /// is never checked against the default one.
    Fixed(Option<(i64, i64)>),
    /// `[]` (§7.5).
    Dyn,
    /// `[$]` / `[$:N]` (§7.10).
    Queue,
    /// `[T]` (§7.8).
    Assoc(KeyKind),
}

/// §7.4.5: the declared shape of an unpacked collection — every dimension,
/// outermost first, whatever their kinds — so each level of a nested
/// collection (`int x[string][int][$]`, `int d[][string][$]`) has a declared
/// kind and key type rather than one guessed from its stored elements.
#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct CollShape {
    pub dims: Vec<Dim>,
    /// Bounded queue max lengths (`(dim_idx, max_size + 1)`) for nested bounded queues (`[$:N]`).
    #[serde(default)]
    pub queue_bounds: Vec<(usize, u32)>,
}

impl CollShape {
    /// Returns the declared max element count (`N + 1` for `[$:N]`) at `depth`, if bounded.
    pub fn queue_max_size_at(&self, depth: usize) -> Option<u32> {
        self.queue_bounds
            .iter()
            .find(|&&(d, _)| d == depth)
            .map(|&(_, cap)| cap)
    }

    /// The shape of a declaration with unpacked dimensions `dims` when it is
    /// a collection of collections — two or more dimensions, one of them
    /// dynamic, queue or associative — else `None`: a one-dimensional
    /// collection has no rows, and an all-fixed array is laid out by its
    /// bounds. `params` folds fixed bounds (`None` folds literals only);
    /// `key_kind` resolves each associative dimension's index type.
    pub fn of(
        dims: &[UnpackedDimension],
        params: Option<&HashMap<String, Value>>,
        key_kind: impl Fn(Option<&DataType>) -> KeyKind,
    ) -> Option<CollShape> {
        let fixed = |d: &UnpackedDimension| {
            matches!(
                d,
                UnpackedDimension::Range { .. } | UnpackedDimension::Expression { .. }
            )
        };
        if dims.len() < 2 || dims.iter().all(fixed) {
            return None;
        }
        let mut queue_bounds = Vec::new();
        let dims: Vec<Dim> = dims
            .iter()
            .enumerate()
            .map(|(idx, d)| match d {
                UnpackedDimension::Range { .. } | UnpackedDimension::Expression { .. } => {
                    Dim::Fixed(const_unpacked_bounds(std::slice::from_ref(d), params))
                }
                UnpackedDimension::Unsized(_) => Dim::Dyn,
                UnpackedDimension::Queue { max_size, .. } => {
                    if let Some(ms) = max_size
                        && let Some(n) = const_eval_i64_with_params(ms, params)
                        && n >= 0
                    {
                        queue_bounds.push((idx, (n + 1) as u32));
                    }
                    Dim::Queue
                }
                UnpackedDimension::Associative { data_type, .. } => {
                    Dim::Assoc(key_kind(data_type.as_deref()))
                }
            })
            .collect();
        Some(CollShape { dims, queue_bounds })
    }
}

/// §7.8.4: the [`KeyKind`] of an associative index type `kdt`. Without a
/// typedef table (a class property) a named type stays `Typed`.
pub fn coll_key_kind(
    kdt: Option<&DataType>,
    params: Option<&HashMap<String, Value>>,
    typedefs: Option<&HashMap<String, u32>>,
    typedef_types: Option<&HashMap<String, DataType>>,
) -> KeyKind {
    let Some(kdt) = kdt else {
        return KeyKind::Wildcard;
    };
    let resolved = typedef_types.map_or(kdt, |t| resolve_typedef_chain(kdt, t));
    let packed_array_of_type = matches!(
        kdt,
        DataType::TypeReference { dimensions, .. } if !dimensions.is_empty()
    );
    if !packed_array_of_type
        && matches!(resolved, DataType::Struct(su) if !su.packed)
        && let DataType::TypeReference { name, .. } = kdt
    {
        return KeyKind::Typed(name.name.name.clone());
    }
    match resolved {
        DataType::Simple {
            kind: SimpleType::String,
            ..
        } => KeyKind::String,
        DataType::TypeReference { name, .. } => KeyKind::Typed(name.name.name.clone()),
        DataType::Struct(su) if !su.packed => KeyKind::Unknown,
        dt => match resolve_type_width(dt, params, typedefs) {
            0 => KeyKind::Unknown,
            width => KeyKind::Integral {
                two_state: super::is_type_two_state_resolved(dt, typedef_types.unwrap_or(&HashMap::default())),
                width,
                signed: is_type_signed_resolved(dt, typedef_types.unwrap_or(&HashMap::default())),
            },
        },
    }
}

/// Records the declared [`CollShape`] of a module/package-scope collection.
pub(super) fn record_coll_shape(
    elab: &mut ElaboratedModule,
    name: &str,
    dims: &[UnpackedDimension],
    params: Option<&HashMap<String, Value>>,
) {
    let params = Some(params.unwrap_or(&elab.parameters));
    let shape = CollShape::of(dims, params, |kdt| {
        coll_key_kind(kdt, params, Some(&elab.typedefs), Some(&elab.typedef_types))
    });
    if let Some(shape) = shape {
        elab.coll_shapes.insert(name.to_string(), shape);
    }
}


/// §7.8.2: what the runtime needs about an associative array's KEY type —
/// its (width, signedness) for an integral key, and the typedef name a
/// `TypeReference` key names (enum key rendering). A string or wildcard key
/// has no index width.
pub fn assoc_key_type_info(
    kdt: Option<&DataType>,
    params: &HashMap<String, Value>,
    typedefs: &HashMap<String, u32>,
    typedef_types: &HashMap<String, DataType>,
) -> (Option<(u32, bool)>, Option<String>) {
    let Some(kdt) = kdt else {
        return (None, None);
    };
    let tn = match kdt {
        DataType::TypeReference {
            name, dimensions, ..
        } if dimensions.is_empty() => Some(name.name.name.clone()),
        _ => None,
    };
    let resolved = resolve_typedef_chain(kdt, typedef_types);
    if matches!(
        resolved,
        DataType::Simple {
            kind: SimpleType::String,
            ..
        }
    ) {
        return (None, tn);
    }
    let packed_array_of_type = matches!(
        kdt,
        DataType::TypeReference { dimensions, .. } if !dimensions.is_empty()
    );
    if !packed_array_of_type && matches!(resolved, DataType::Struct(su) if !su.packed) {
        return (None, tn);
    }
    let kw = resolve_type_width(kdt, Some(params), Some(typedefs));
    (
        (kw > 0).then(|| (kw, is_type_signed_resolved(kdt, typedef_types))),
        tn,
    )
}

/// If `kdt` names an unpacked struct key type (§7.8.5), return the resolved `Struct` `DataType`.
pub fn resolve_unpacked_struct_key_type(
    kdt: Option<&DataType>,
    typedef_types: &HashMap<String, DataType>,
) -> Option<DataType> {
    let dt = kdt?;
    if matches!(
        dt,
        DataType::TypeReference { dimensions, .. } if !dimensions.is_empty()
    ) {
        return None;
    }
    let resolved = resolve_typedef_chain(dt, typedef_types);
    matches!(resolved, DataType::Struct(su) if !su.packed).then(|| resolved.clone())
}

/// Record wildcard and unpacked-struct key metadata for an associative array on `elab`.
pub(super) fn register_assoc_key_kind_meta(
    elab: &mut ElaboratedModule,
    name: &str,
    kdt: Option<&DataType>,
) {
    match kdt {
        None => {
            elab.wildcard_assoc_arrays.insert(name.to_string());
        }
        Some(dt) => {
            if super::is_type_two_state_resolved(dt, &elab.typedef_types) {
                elab.assoc_two_state_keys.insert(name.to_string());
            }
            if let Some(st) = resolve_unpacked_struct_key_type(kdt, &elab.typedef_types) {
                elab.assoc_key_struct_types.insert(name.to_string(), st);
            }
        }
    }
}

/// A fixed outer array's associative rows have the same declared key type
/// as a standalone associative array (§7.8.4 / §12.7.3).
pub(super) fn register_assoc_element_key_type(
    elab: &mut ElaboratedModule,
    name: String,
    kdt: Option<&DataType>,
    string_key: bool,
    width: u32,
    key_info: &(Option<(u32, bool)>, Option<String>),
) {
    register_assoc_key_kind_meta(elab, &name, kdt);
    if let Some(index) = key_info.0 {
        elab.assoc_index_widths.insert(name.clone(), index);
    }
    if let Some(key_type) = &key_info.1 {
        elab.assoc_key_type_names
            .insert(name.clone(), key_type.clone());
    }
    if width > 0 {
        elab.assoc_elem_widths.insert(name.clone(), width);
    }
    elab.associative_arrays.insert(name, string_key);
}

/// [`resolve_typedef_chain`] for a type parameter's actual or default: a
/// packed dimension a link of the chain adds (`typedef word_t [1:0] acc_t;`,
/// `localparam type rt_t = id_t [D-1:0]`) stays in front of the vector,
/// packed struct or enum the chain ends at (§7.4.1, §6.18, §6.20.3), where
/// the plain chain dropped it and `acc_t` was one `word_t` wide. A chain that
/// ends at any other type keeps the plain resolution.
pub(super) fn resolve_typedef_chain_packed(
    dt: &DataType,
    typedef_types: &HashMap<String, DataType>,
) -> DataType {
    let mut outer: Vec<PackedDimension> = Vec::new();
    let mut cur = dt;
    for _ in 0..64 {
        let DataType::TypeReference {
            name, dimensions, ..
        } = cur
        else {
            break;
        };
        let Some(next) = lookup_scoped_type(name, typedef_types) else {
            break;
        };
        outer.extend(dimensions.iter().cloned());
        cur = next;
    }
    if outer.is_empty() {
        return cur.clone();
    }
    match cur {
        DataType::IntegerVector {
            kind,
            signing,
            dimensions,
            span,
        } => DataType::IntegerVector {
            kind: kind.clone(),
            signing: signing.clone(),
            dimensions: outer.into_iter().chain(dimensions.iter().cloned()).collect(),
            span: *span,
        },
        DataType::Implicit {
            signing,
            dimensions,
            span,
        } if !dimensions.is_empty() => DataType::Implicit {
            signing: signing.clone(),
            dimensions: outer.into_iter().chain(dimensions.iter().cloned()).collect(),
            span: *span,
        },
        DataType::Struct(su) if su.packed => {
            let mut su = su.clone();
            outer.append(&mut su.dimensions);
            su.dimensions = outer;
            DataType::Struct(su)
        }
        DataType::Enum(e) => {
            let mut e = e.clone();
            outer.append(&mut e.dimensions);
            e.dimensions = outer;
            DataType::Enum(e)
        }
        _ => resolve_typedef_chain(dt, typedef_types).clone(),
    }
}
