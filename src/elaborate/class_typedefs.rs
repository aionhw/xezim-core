use super::*;

/// §8.3/§8.23: the typedefs of nested classes that `pkg_scope` gave their
/// class-qualified spelling (`Outer::Inner::t`, a name declared elsewhere
/// too) are registered under that unique spelling, which is how every
/// reference to them is now written.
pub(super) fn register_nested_qualified_typedefs(
    c: &ClassDeclaration,
    elab: &mut ElaboratedModule,
) {
    for item in &c.items {
        if let ClassItem::Class(nc) = item {
            for it in &nc.items {
                if let ClassItem::Typedef(td) = it
                    && td.name.name.contains("::")
                    && !elab.typedefs.contains_key(&td.name.name)
                {
                    process_typedef(td, elab);
                }
            }
            register_nested_qualified_typedefs(nc, elab);
        }
    }
}

/// §8.23: register a class's typedefs under their CLASS-QUALIFIED keys so
/// a chained scope reference in a type position — `pkg::Cls::td`,
/// `Cls::td` (imported), and nested `pkg::Cls::Sub::td` — resolves.
/// `register_class_enum_members` registers only the BARE name, so a
/// class-scope reference had no key to hit and fell back to 32 bits (or
/// failed to resolve at all). `pkg` is the enclosing package's name when
/// the class lives in one; both the package-qualified and the imported
/// (class-chain-only) spellings are registered. Widths are sized against
/// the class's own value-parameter scope (the DEFAULT specialization);
/// a `Cls#(args)::td` reference is resolved at its use site by
/// `specialized_class_scope_width`.
pub fn register_class_scoped_typedef_aliases(
    c: &ClassDeclaration,
    pkg: Option<&str>,
    elab: &mut ElaboratedModule,
) {
    let mut prefixes: Vec<String> = Vec::new();
    if let Some(p) = pkg {
        prefixes.push(format!("{}::{}", p, c.name.name));
    }
    prefixes.push(c.name.name.clone());
    register_class_consts(c, &prefixes, elab);
    if c.items.iter().any(|i| {
        matches!(
            i,
            ClassItem::Typedef(_) | ClassItem::Nettype(_) | ClassItem::Class(_)
        ) || class_item_has_anon_enum(i)
    }) || c.params.iter().any(|p| {
        matches!(&p.kind, ParameterKind::Data { data_type, .. } if dt_has_anon_enum(data_type))
    }) {
        let params = class_const_scope(c, Some(&elab.parameters));
        walk_class_typedefs(c, &prefixes, &params, elab);
    }
    type_trace_tls_refresh("class_scope_alias", &elab.typedefs);
    sync_typedefs_tls(&elab.typedefs);
}

/// §8.26.5: after interface classes and their `extends`/`implements` bases are
/// registered in `elab.classes`, populate/refresh `elab.typedefs` (and
/// `TYPEDEFS_TLS`) for every typedef declared on or inherited by an interface
/// class with `extends` or `implements`, so elaboration-time constant
/// evaluation (`$bits(ext_if::wide_t)`, `$bits(M::a_t)`) sees the substituted
/// widths rather than the pre-inheritance placeholder.
pub fn sync_interface_class_inherited_typedefs(elab: &mut ElaboratedModule) {
    let iface_keys: Vec<String> = elab
        .classes
        .iter()
        .filter(|(_, c)| c.is_interface && (c.extends.is_some() || !c.implements.is_empty()))
        .map(|(k, _)| k.clone())
        .collect();
    if iface_keys.is_empty() {
        return;
    }
    let mut updates: Vec<(String, u32, DataType, Vec<UnpackedDimension>)> = Vec::new();
    for cls_key in &iface_keys {
        let mut td_names: Vec<String> = Vec::new();
        let mut seen_cls: HashSet<String> = HashSet::default();
        let mut queue: std::collections::VecDeque<String> = std::collections::VecDeque::new();
        queue.push_back(cls_key.clone());
        while let Some(cn) = queue.pop_front() {
            if !seen_cls.insert(cn.clone()) {
                continue;
            }
            let Some(c) = elab.classes.get(&cn) else {
                continue;
            };
            for td in c.typedef_names.iter() {
                if !td_names.contains(td) {
                    td_names.push(td.clone());
                }
            }
            if let Some(ext) = c.extends.as_deref() {
                queue.push_back(ext.to_string());
            }
            if c.is_interface {
                for imp in c.implements.iter() {
                    queue.push_back(imp.clone());
                }
            }
        }
        let Some(start_cls) = elab.classes.get(cls_key) else {
            continue;
        };
        let mut type_binds: HashMap<String, DataType> = HashMap::default();
        let mut type_udims: HashMap<String, Vec<UnpackedDimension>> = HashMap::default();
        let mut visiting = HashSet::default();
        let params = class_val_params_with_extends(
            start_cls,
            &HashMap::default(),
            &mut type_binds,
            &mut type_udims,
            &elab.parameters,
            elab,
            &mut visiting,
            0,
        );
        for leaf in td_names {
            let mut v = HashSet::default();
            if let Some(res) = resolve_member_in_class_or_base(
                start_cls,
                &leaf,
                &[],
                &params,
                &type_binds,
                &type_udims,
                &elab.parameters,
                elab,
                &mut v,
                0,
            ) {
                updates.push((
                    format!("{cls_key}::{leaf}"),
                    res.width,
                    res.data_type,
                    res.unpacked_dims,
                ));
            }
        }
    }
    if updates.is_empty() {
        return;
    }
    for (key, w, dt, udims) in updates {
        typedefs_insert_traced(
            &mut elab.typedefs,
            "insert:iface_inherited_typedef",
            key.clone(),
            w,
        );
        elab.typedef_types.insert(key.clone(), dt);
        if !udims.is_empty() {
            elab.typedef_unpacked_dims.insert(key, udims);
        }
    }
    type_trace_tls_refresh("iface_inherited_typedef", &elab.typedefs);
    sync_typedefs_tls(&elab.typedefs);
}

/// §6.18: `typedef class C;` in a class body, resolved by the class `C`
/// nested in the same class. It names that class, which is registered
/// itself, so it adds no class-scope typedef: a `Void` placeholder there
/// would hide the class from every typedef-chain walk (aionhw/xezim#1722).
pub fn forward_nested_class_typedef(c: &ClassDeclaration, td: &TypedefDeclaration) -> bool {
    matches!(td.data_type, DataType::Void(_))
        && c.items
            .iter()
            .any(|it| matches!(it, ClassItem::Class(inner) if inner.name.name == td.name.name))
}

/// Whether a type declares an anonymous enum (§6.19), directly or inside
/// a struct member's type.
fn dt_has_anon_enum(dt: &DataType) -> bool {
    match dt {
        DataType::Enum(_) => true,
        DataType::Struct(su) => su.members.iter().any(|m| dt_has_anon_enum(&m.data_type)),
        _ => false,
    }
}

/// Whether a class item declares an anonymous enum in a property or
/// parameter type — its members are class-scope constants (§6.19, §8.23)
/// even though no typedef names the enum.
fn class_item_has_anon_enum(item: &ClassItem) -> bool {
    match item {
        ClassItem::Property(p) => dt_has_anon_enum(&p.data_type),
        ClassItem::Parameter(pd) => {
            matches!(&pd.kind, ParameterKind::Data { data_type, .. } if dt_has_anon_enum(data_type))
        }
        // §6.19: `typedef struct { enum {S0, S1} st; } t;` installs S0/S1
        // in the class scope like a struct property does.
        ClassItem::Typedef(td) => dt_has_anon_enum(&td.data_type),
        _ => false,
    }
}

/// §6.19/§8.23: register an anonymous enum's members under every
/// class-qualified prefix (`Cls::MEMBER`, `pkg::Cls::MEMBER`), the scoped
/// twin of the bare registration in `register_class_enum_members`. Without
/// it `Cls::LOW` read x for a property-declared enum while the typedef
/// form resolved.
fn register_scoped_anon_enum_members(
    dt: &DataType,
    prefixes: &[String],
    params: &HashMap<String, Value>,
    elab: &mut ElaboratedModule,
) {
    if let DataType::Struct(su) = dt {
        for m in &su.members {
            register_scoped_anon_enum_members(&m.data_type, prefixes, params, elab);
        }
        return;
    }
    if let DataType::Enum(et) = dt {
        let enum_signed = is_type_signed_resolved(dt, &elab.typedef_types);
        let base_width = et
            .base_type
            .as_ref()
            .map(|bt| resolve_type_width(bt, Some(params), Some(&elab.typedefs)))
            .unwrap_or(32);
        for (nm, _, v) in enums::enum_members_values(et, base_width, enum_signed, params) {
            for pfx in prefixes {
                elab.set_param(line!(), format!("{}::{}", pfx, nm), v.clone());
            }
        }
    }
}

/// Recursive worker for [`register_class_scoped_typedef_aliases`]: a
/// class's own typedefs under every prefix, then its NESTED classes under
/// the extended chain (§8.23 `pkg::Outer::Inner::td`).
fn walk_class_typedefs(
    c: &ClassDeclaration,
    prefixes: &[String],
    params: &HashMap<String, Value>,
    elab: &mut ElaboratedModule,
) {
    let mut local_td: HashMap<String, u32> = HashMap::default();
    for p in &c.params {
        if let crate::ast::decl::ParameterKind::Data { data_type, .. } = &p.kind {
            register_scoped_anon_enum_members(data_type, prefixes, params, elab);
        }
        if let crate::ast::decl::ParameterKind::Type { assignments } = &p.kind {
            for a in assignments {
                if let Some(dt) = &a.init {
                    let w = resolve_type_width(dt, Some(params), Some(&elab.typedefs));
                    local_td.insert(a.name.name.clone(), w);
                }
            }
        }
    }
    for item in &c.items {
        match item {
            ClassItem::Typedef(td) if !forward_nested_class_typedef(c, td) => {
                // A class with value parameters re-sizes per specialization;
                // fold only its design-wide scoped constants.
                let fold_class = !class_has_value_params(c);
                let sized =
                    size_struct_member_dims(&td.data_type, params, &elab.typedef_types, fold_class);
                let sized = fold_packed_dims_with(
                    sized.as_ref().unwrap_or(&td.data_type),
                    params,
                    &|l, r| !range_refs_class_header_param(c, l, r),
                )
                .or(sized);
                let dt = sized.as_ref().unwrap_or(&td.data_type);
                let w = if local_td.is_empty() {
                    resolve_type_width(dt, Some(params), Some(&elab.typedefs))
                } else {
                    let mut merged_td: HashMap<String, u32> =
                        elab.typedefs.iter().map(|(k, &v)| (k.clone(), v)).collect();
                    merged_td.extend(local_td.iter().map(|(k, &v)| (k.clone(), v)));
                    let w = resolve_type_width(dt, Some(params), Some(&merged_td));
                    local_td.insert(td.name.name.clone(), w);
                    w
                };
                for pfx in prefixes {
                    let key = format!("{}::{}", pfx, td.name.name);
                    let w = class_alias_width(c, item, dt, pfx, params, elab).unwrap_or(w);
                    typedefs_insert_traced(
                        &mut elab.typedefs,
                        "insert:class_scope_alias",
                        key.clone(),
                        w,
                    );
                    elab.typedef_types.insert(key.clone(), dt.clone());
                    if !td.dimensions.is_empty() {
                        elab.typedef_unpacked_dims
                            .insert(key.clone(), td.dimensions.clone());
                    }
                }
                if let DataType::Enum(et) = dt {
                    let enum_signed = is_type_signed_resolved(dt, &elab.typedef_types);
                    let base_width = et
                        .base_type
                        .as_ref()
                        .map(|bt| resolve_type_width(bt, Some(params), Some(&elab.typedefs)))
                        .unwrap_or(32);
                    let resolved = enums::enum_members_values(et, base_width, enum_signed, params);
                    let ordered: Vec<(String, u64)> = resolved
                        .iter()
                        .map(|(nm, val, _)| (nm.clone(), *val))
                        .collect();
                    for pfx in prefixes {
                        elab.enum_members
                            .insert(format!("{}::{}", pfx, td.name.name), ordered.clone());
                        for (nm, _, v) in &resolved {
                            elab.set_param(line!(), format!("{}::{}", pfx, nm), v.clone());
                        }
                    }
                }
                // §6.19: an anonymous enum inside a typedef STRUCT's member
                // installs its members in the class scope (`Cls::S1`), the
                // same as a struct property's. Only the direct
                // `typedef enum` form was registered scoped above.
                if matches!(dt, DataType::Struct(_)) {
                    register_scoped_anon_enum_members(dt, prefixes, params, elab);
                }
            }
            ClassItem::Nettype(nd) => {
                let mut merged_td: HashMap<String, u32> =
                    elab.typedefs.iter().map(|(k, &v)| (k.clone(), v)).collect();
                merged_td.extend(local_td.iter().map(|(k, &v)| (k.clone(), v)));
                let w = resolve_type_width(&nd.data_type, Some(params), Some(&merged_td));
                local_td.insert(nd.name.name.clone(), w);
                let mut resolved_dt = nd.data_type.clone();
                if let DataType::TypeReference { name, .. } = &nd.data_type
                    && name.scopes.is_empty()
                {
                    for pfx in prefixes {
                        if let Some(target_dt) =
                            elab.typedef_types.get(&format!("{}::{}", pfx, name.name.name))
                        {
                            resolved_dt = target_dt.clone();
                            break;
                        }
                    }
                }
                if nd.name.name.contains("::") {
                    typedefs_insert_traced(
                        &mut elab.typedefs,
                        "insert:class_scope_alias",
                        nd.name.name.clone(),
                        w,
                    );
                    elab.typedef_types
                        .insert(nd.name.name.clone(), resolved_dt.clone());
                } else {
                    for pfx in prefixes {
                        let key = format!("{}::{}", pfx, nd.name.name);
                        typedefs_insert_traced(
                            &mut elab.typedefs,
                            "insert:class_scope_alias",
                            key.clone(),
                            w,
                        );
                        elab.typedef_types.insert(key, resolved_dt.clone());
                    }
                }
            }
            ClassItem::Property(p) => {
                register_scoped_anon_enum_members(&p.data_type, prefixes, params, elab);
            }
            ClassItem::Parameter(pd) => {
                if let crate::ast::decl::ParameterKind::Data { data_type, .. } = &pd.kind {
                    register_scoped_anon_enum_members(data_type, prefixes, params, elab);
                }
            }
            ClassItem::Class(sub) => {
                let nested: Vec<String> = prefixes
                    .iter()
                    .map(|p| format!("{}::{}", p, sub.name.name))
                    .collect();
                let mut sub_params = params.clone();
                for p in &sub.params {
                    if let crate::ast::decl::ParameterKind::Data { assignments, .. } = &p.kind {
                        for a in assignments {
                            if let Some(init) = &a.init {
                                let v = eval_const_expr_val(init, &sub_params);
                                sub_params.insert(a.name.name.clone(), v);
                            }
                        }
                    }
                }
                walk_class_typedefs(sub, &nested, &sub_params, elab);
            }
            _ => {}
        }
    }
}

/// §6.18: the default specialization's width of a class typedef whose type
/// names another typedef of the class declared before it (`typedef item_t
/// alias_t;`): the `pfx::item_t` entry registered for it, times the packed
/// dimensions written on the reference. The bare `item_t` of the
/// design-wide table was sized with no class parameter in scope.
fn class_alias_width(
    c: &ClassDeclaration,
    alias: &ClassItem,
    dt: &DataType,
    pfx: &str,
    params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
) -> Option<u32> {
    let DataType::TypeReference {
        name,
        dimensions,
        type_args,
        ..
    } = dt
    else {
        return None;
    };
    if !name.scopes.is_empty() || !type_args.is_empty() {
        return None;
    }
    let leaf = name.name.name.as_str();
    let declared = c
        .items
        .iter()
        .take_while(|it| !std::ptr::eq(*it, alias))
        .any(|it| {
            matches!(it, ClassItem::Typedef(td) if td.name.name == leaf && td.dimensions.is_empty())
        });
    if !declared {
        return None;
    }
    let base = *elab.typedefs.get(&format!("{pfx}::{leaf}"))?;
    let dims = packed_dims_width(dimensions, params)?;
    u32::try_from(u64::from(base).saturating_mul(dims)).ok()
}

/// Resolved specialized class typedef / parameterized member type.
#[derive(Debug, Clone)]
pub struct ResolvedClassTypedef {
    pub data_type: DataType,
    pub width: u32,
    pub elem_width: Option<u32>,
    pub unpacked_dims: Vec<UnpackedDimension>,
    pub signed: bool,
}

pub(crate) fn builtin_keyword_to_data_type(name: &str, span: Span) -> Option<DataType> {
    use crate::ast::types::{IntegerAtomType, IntegerVectorType, RealType, SimpleType};
    match name {
        "bit" => Some(DataType::IntegerVector {
            kind: IntegerVectorType::Bit,
            signing: None,
            dimensions: Vec::new(),
            span,
        }),
        "logic" => Some(DataType::IntegerVector {
            kind: IntegerVectorType::Logic,
            signing: None,
            dimensions: Vec::new(),
            span,
        }),
        "reg" => Some(DataType::IntegerVector {
            kind: IntegerVectorType::Reg,
            signing: None,
            dimensions: Vec::new(),
            span,
        }),
        "byte" => Some(DataType::IntegerAtom {
            kind: IntegerAtomType::Byte,
            signing: None,
            span,
        }),
        "shortint" => Some(DataType::IntegerAtom {
            kind: IntegerAtomType::ShortInt,
            signing: None,
            span,
        }),
        "int" => Some(DataType::IntegerAtom {
            kind: IntegerAtomType::Int,
            signing: None,
            span,
        }),
        "longint" => Some(DataType::IntegerAtom {
            kind: IntegerAtomType::LongInt,
            signing: None,
            span,
        }),
        "integer" => Some(DataType::IntegerAtom {
            kind: IntegerAtomType::Integer,
            signing: None,
            span,
        }),
        "time" => Some(DataType::IntegerAtom {
            kind: IntegerAtomType::Time,
            signing: None,
            span,
        }),
        "real" => Some(DataType::Real {
            kind: RealType::Real,
            span,
        }),
        "shortreal" => Some(DataType::Real {
            kind: RealType::ShortReal,
            span,
        }),
        "realtime" => Some(DataType::Real {
            kind: RealType::RealTime,
            span,
        }),
        "string" => Some(DataType::Simple {
            kind: SimpleType::String,
            span,
        }),
        "chandle" => Some(DataType::Simple {
            kind: SimpleType::Chandle,
            span,
        }),
        "void" => Some(DataType::Void(span)),
        _ => None,
    }
}

pub fn apply_outer_packed_dims_dt(
    base: DataType,
    outer: &[PackedDimension],
    params: &HashMap<String, Value>,
) -> DataType {
    use crate::ast::types::{IntegerAtomType, IntegerVectorType, Signing};
    if outer.is_empty() {
        return base;
    }
    let lit = |n: i64, span: Span| Box::new(int_literal(n, span));
    let folded_outer: Vec<PackedDimension> = outer
        .iter()
        .map(|d| {
            if let PackedDimension::Range { left, right, span } = d
                && let (Some(l), Some(r)) = (
                    const_eval_i64_with_params(left, Some(params)),
                    const_eval_i64_with_params(right, Some(params)),
                )
            {
                PackedDimension::Range {
                    left: lit(l, left.span),
                    right: lit(r, right.span),
                    span: *span,
                }
            } else {
                d.clone()
            }
        })
        .collect();

    match base {
        DataType::IntegerVector {
            kind,
            signing,
            mut dimensions,
            span,
        } => {
            let mut merged = folded_outer;
            merged.append(&mut dimensions);
            DataType::IntegerVector {
                kind,
                signing,
                dimensions: merged,
                span,
            }
        }
        DataType::Implicit {
            signing,
            mut dimensions,
            span,
        } => {
            let mut merged = folded_outer;
            merged.append(&mut dimensions);
            DataType::Implicit {
                signing,
                dimensions: merged,
                span,
            }
        }
        DataType::IntegerAtom {
            kind,
            signing,
            span,
        } => {
            let (vec_kind, def_signed, atom_w) = match kind {
                IntegerAtomType::Byte => (IntegerVectorType::Bit, true, 8i64),
                IntegerAtomType::ShortInt => (IntegerVectorType::Bit, true, 16),
                IntegerAtomType::Int => (IntegerVectorType::Bit, true, 32),
                IntegerAtomType::LongInt => (IntegerVectorType::Bit, true, 64),
                IntegerAtomType::Integer => (IntegerVectorType::Logic, true, 32),
                IntegerAtomType::Time => (IntegerVectorType::Logic, false, 64),
            };
            let eff_signing = signing.or(Some(if def_signed {
                Signing::Signed
            } else {
                Signing::Unsigned
            }));
            let mut merged = folded_outer;
            merged.push(PackedDimension::Range {
                left: lit(atom_w - 1, span),
                right: lit(0, span),
                span,
            });
            DataType::IntegerVector {
                kind: vec_kind,
                signing: eff_signing,
                dimensions: merged,
                span,
            }
        }
        DataType::Struct(mut su) => {
            let mut merged = folded_outer;
            merged.append(&mut su.dimensions);
            su.dimensions = merged;
            DataType::Struct(su)
        }
        DataType::Enum(mut et) => {
            let mut merged = folded_outer;
            merged.append(&mut et.dimensions);
            et.dimensions = merged;
            DataType::Enum(et)
        }
        DataType::TypeReference {
            name,
            mut dimensions,
            type_args,
            span,
        } => {
            let mut merged = folded_outer;
            merged.append(&mut dimensions);
            DataType::TypeReference {
                name,
                dimensions: merged,
                type_args,
                span,
            }
        }
        other => other,
    }
}

fn find_class_entry<'a>(
    scopes: &[crate::ast::types::TypeScope],
    idx: usize,
    elab: &'a ElaboratedModule,
) -> Option<(String, &'a ElaboratedClass)> {
    if idx > 0 {
        let full = scopes[..=idx]
            .iter()
            .map(|s| s.name.name.as_str())
            .collect::<Vec<_>>()
            .join("::");
        if let Some(c) = elab.classes.get(&full) {
            return Some((full, c.as_ref()));
        }
        let two = format!("{}::{}", scopes[idx - 1].name.name, scopes[idx].name.name);
        if let Some(c) = elab.classes.get(&two) {
            return Some((two, c.as_ref()));
        }
    }
    let bare = &scopes[idx].name.name;
    elab.classes.get(bare).map(|c| (bare.clone(), c.as_ref()))
}

fn find_class_key_for_typename(
    tn: &crate::ast::types::TypeName,
    elab: &ElaboratedModule,
) -> Option<String> {
    if !tn.scopes.is_empty() {
        let mut cands = Vec::new();
        let full = tn
            .scopes
            .iter()
            .map(|s| s.name.name.as_str())
            .chain(std::iter::once(tn.name.name.as_str()))
            .collect::<Vec<_>>()
            .join("::");
        cands.push(full);
        if let Some(last) = tn.scopes.last() {
            cands.push(format!("{}::{}", last.name.name, tn.name.name));
        }
        for k in cands {
            if elab.classes.contains_key(&k) {
                return Some(k);
            }
        }
    }
    elab.classes
        .contains_key(&tn.name.name)
        .then(|| tn.name.name.clone())
}

fn resolve_type_arg_expr_at(
    arg: &Expression,
    caller_params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
    depth: u32,
) -> Option<(DataType, Vec<UnpackedDimension>)> {
    let inner = match &arg.kind {
        ExprKind::NamedArg(bx_named_arg) if bx_named_arg.expr.is_some() => { let Some(e) = bx_named_arg.expr.as_ref() else { unreachable!() }; e.as_ref() },
        ExprKind::NamedArg(bx_named_arg1) if bx_named_arg1.expr.is_none() => { return None },
        _ => arg,
    };
    match &inner.kind {
        ExprKind::TypeLiteral(dt) => {
            if let Some(res) =
                resolve_specialized_class_dt_depth(dt.as_ref(), caller_params, elab, depth + 1)
            {
                return Some((res.data_type, res.unpacked_dims));
            }
            if let DataType::TypeReference {
                name,
                dimensions,
                type_args,
                ..
            } = dt.as_ref()
                && name.scopes.is_empty()
                && type_args.is_empty()
                && let Some(base) = elab.typedef_types.get(&name.name.name)
                && !elab.classes.contains_key(&name.name.name)
            {
                let merged = apply_outer_packed_dims_dt(base.clone(), dimensions, caller_params);
                let folded =
                    fold_packed_dims_with(&merged, caller_params, &|_, _| true).unwrap_or(merged);
                let udims = elab
                    .typedef_unpacked_dims
                    .get(&name.name.name)
                    .cloned()
                    .unwrap_or_default();
                return Some((folded, udims));
            }
            let folded = fold_packed_dims_with(dt.as_ref(), caller_params, &|_, _| true)
                .unwrap_or_else(|| (**dt).clone());
            Some((folded, Vec::new()))
        }
        ExprKind::Ident(bx_ident) => { let h = &**bx_ident;
            if h.path.len() == 1 && h.path[0].selects.is_empty() {
                let n = h.path[0].name.name.as_str();
                if let Some(dt) = builtin_keyword_to_data_type(n, inner.span) {
                    return Some((dt, Vec::new()));
                }
                if let Some(dt) = elab.typedef_types.get(n)
                    && !elab.classes.contains_key(n)
                {
                    let udims = elab
                        .typedef_unpacked_dims
                        .get(n)
                        .cloned()
                        .unwrap_or_default();
                    return Some((dt.clone(), udims));
                }
            }
            let mut scopes = Vec::new();
            for link in &h.path[..h.path.len().saturating_sub(1)] {
                scopes.push(crate::ast::types::TypeScope {
                    name: link.name.clone(),
                    type_args: Vec::new(),
                });
            }
            let last = h.path.last()?;
            let tn = crate::ast::types::TypeName {
                scopes,
                name: last.name.clone(),
                bound: Default::default(),
                span: last.name.span,
            };
            if let Some(res) = specialized_class_scope_resolve_at(&tn, &[], caller_params, elab, depth + 1)
            {
                return Some((res.data_type, res.unpacked_dims));
            }
            Some((
                DataType::TypeReference {
                    name: Box::new(tn),
                    dimensions: Vec::new(),
                    type_args: Vec::new(),
                    span: inner.span,
                },
                Vec::new(),
            ))
        }
        _ => None,
    }
}

fn eval_text_arg_as_dt(
    txt: &str,
    type_binds: &HashMap<String, DataType>,
    type_udims: &HashMap<String, Vec<UnpackedDimension>>,
    elab: &ElaboratedModule,
    span: Span,
) -> Option<(DataType, Vec<UnpackedDimension>)> {
    let trimmed = txt.trim();
    if let Some(dt) = type_binds.get(trimmed) {
        return Some((
            dt.clone(),
            type_udims.get(trimmed).cloned().unwrap_or_default(),
        ));
    }
    if let Some(dt) = builtin_keyword_to_data_type(trimmed, span) {
        return Some((dt, Vec::new()));
    }
    if let Some(dt) = elab.typedef_types.get(trimmed) {
        return Some((
            dt.clone(),
            elab.typedef_unpacked_dims
                .get(trimmed)
                .cloned()
                .unwrap_or_default(),
        ));
    }
    None
}

fn eval_text_arg_as_val(
    txt: &str,
    val_params: &HashMap<String, Value>,
    caller_params: &HashMap<String, Value>,
) -> Option<Value> {
    let trimmed = txt.trim();
    if let Some(v) = val_params.get(trimmed) {
        return Some(v.clone());
    }
    if let Ok(n) = trimmed.parse::<i64>() {
        let mut v = Value::from_u64(n as u64, 32);
        v.is_signed = true;
        return Some(v);
    }
    let expr = crate::parse_override_value(trimmed)?;
    let env = ParamEnv::Overlay {
        base: caller_params,
        top: val_params,
    };
    Some(eval_const_expr_val_env(&expr, &env))
}

/// §8.25.1: whether `cls` or one of its bases declares `leaf` as a typedef
/// (by its bare or class-qualified key). A bare, argument-less reference
/// inside the class's own typedef resolution names the CLASS's typedef —
/// which the sibling arm of `subst_class_dt` resolves with the
/// specialization's parameter bindings — not a module-scope typedef of the
/// same name, so the scoped/specialized arm must not claim it first.
/// Without this, `typedef self_t self2_t;` inside `Cn #(type T = Leaf, int
/// N = 1)` resolved `Cn #(Leaf, 2)::self2_t` to the bare `self_t` instead
/// of substituting the qualifier's arguments through it.
fn class_chain_declares_typedef(
    cls: &ElaboratedClass,
    leaf: &str,
    elab: &ElaboratedModule,
) -> bool {
    let mut cur = Some(cls);
    for _ in 0..16 {
        let Some(c) = cur else {
            return false;
        };
        if c
            .typedef_targets
            .keys()
            .any(|k| k == leaf || k.rsplit_once("::").is_some_and(|(_, l)| l == leaf))
        {
            return true;
        }
        cur = c
            .extends
            .as_deref()
            .and_then(|e| elab.classes.get(e))
            .map(std::sync::Arc::as_ref);
    }
    false
}

fn subst_class_dt(
    dt: &DataType,
    cur_cls: &ElaboratedClass,
    val_params: &HashMap<String, Value>,
    type_binds: &HashMap<String, DataType>,
    type_udims: &HashMap<String, Vec<UnpackedDimension>>,
    caller_params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
    visiting: &mut HashSet<String>,
    depth: u32,
) -> (DataType, Vec<UnpackedDimension>) {
    if depth >= 16 {
        return (dt.clone(), Vec::new());
    }
    match dt {
        DataType::TypeReference {
            name,
            type_args,
            ..
        } if name.has_scope()
            || (!type_args.is_empty() && elab.classes.contains_key(&name.name.name))
            || (typedef_specialization(&name.name.name, elab).is_some()
                && !class_chain_declares_typedef(cur_cls, &name.name.name, elab)) =>
        {
            let mut merged_params = caller_params.clone();
            for (k, v) in val_params {
                merged_params.insert(k.clone(), v.clone());
            }
            let rewritten_dt = subst_type_args_in_tr(dt, type_binds, &merged_params, elab);
            if let DataType::TypeReference {
                name: rname,
                dimensions: router,
                ..
            } = &rewritten_dt
                && let Some(res) = specialized_class_scope_resolve_at(
                    rname,
                    router,
                    &merged_params,
                    elab,
                    depth + 1,
                )
            {
                return (res.data_type, res.unpacked_dims);
            }
            let folded = fold_packed_dims_with(&rewritten_dt, val_params, &|_, _| true)
                .unwrap_or(rewritten_dt);
            (folded, Vec::new())
        }
        DataType::TypeReference {
            name,
            dimensions: outer_packed,
            type_args,
            ..
        } if name.scopes.is_empty() && type_args.is_empty() => {
            let sym = &name.name.name;
            if let Some(bound) = type_binds.get(sym) {
                let expanded = apply_outer_packed_dims_dt(bound.clone(), outer_packed, val_params);
                let folded = fold_packed_dims_with(&expanded, val_params, &|_, _| true)
                    .unwrap_or(expanded);
                let udims = type_udims.get(sym).cloned().unwrap_or_default();
                return (folded, udims);
            }
            if !visiting.contains(sym)
                && let Some(sib) = resolve_member_in_class_or_base(
                    cur_cls,
                    sym,
                    outer_packed,
                    val_params,
                    type_binds,
                    type_udims,
                    caller_params,
                    elab,
                    visiting,
                    depth + 1,
                )
            {
                return (sib.data_type, sib.unpacked_dims);
            }
            if !outer_packed.is_empty()
                && let Some(base) = elab.typedef_types.get(sym)
                && !elab.classes.contains_key(sym)
                && !matches!(base, DataType::Enum(_))
            {
                let expanded = apply_outer_packed_dims_dt(base.clone(), outer_packed, val_params);
                let folded = fold_packed_dims_with(&expanded, val_params, &|_, _| true)
                    .unwrap_or(expanded);
                let udims = elab
                    .typedef_unpacked_dims
                    .get(sym)
                    .cloned()
                    .unwrap_or_default();
                return (folded, udims);
            }
            let folded = fold_packed_dims_with(dt, val_params, &|_, _| true)
                .unwrap_or_else(|| dt.clone());
            (folded, Vec::new())
        }
        DataType::Struct(su) => {
            let mut s = su.clone();
            for m in &mut s.members {
                let (mdt, mudims) = subst_class_dt(
                    &m.data_type,
                    cur_cls,
                    val_params,
                    type_binds,
                    type_udims,
                    caller_params,
                    elab,
                    visiting,
                    depth + 1,
                );
                m.data_type = mdt;
                for decl in &mut m.declarators {
                    let mut d = fold_unpacked_dims(&decl.dimensions, val_params, &elab.typedef_types);
                    d.extend(mudims.clone());
                    decl.dimensions = d;
                }
            }
            let wrapped = DataType::Struct(s);
            let sized =
                size_struct_member_dims(&wrapped, val_params, &elab.typedef_types, true)
                    .unwrap_or(wrapped);
            let folded = fold_packed_dims_with(&sized, val_params, &|_, _| true).unwrap_or(sized);
            (folded, Vec::new())
        }
        DataType::Enum(et) => {
            let mut e = et.clone();
            if let Some(bt) = &e.base_type {
                let (bdt, _) = subst_class_dt(
                    bt,
                    cur_cls,
                    val_params,
                    type_binds,
                    type_udims,
                    caller_params,
                    elab,
                    visiting,
                    depth + 1,
                );
                e.base_type = Some(Box::new(bdt));
            }
            let wrapped = DataType::Enum(e);
            let folded =
                fold_packed_dims_with(&wrapped, val_params, &|_, _| true).unwrap_or(wrapped);
            (folded, Vec::new())
        }
        _ => {
            let folded =
                fold_packed_dims_with(dt, val_params, &|_, _| true).unwrap_or_else(|| dt.clone());
            (folded, Vec::new())
        }
    }
}

fn subst_type_args_in_tr(
    dt: &DataType,
    type_binds: &HashMap<String, DataType>,
    val_params: &HashMap<String, Value>,
    _elab: &ElaboratedModule,
) -> DataType {
    let DataType::TypeReference {
        name,
        dimensions,
        type_args,
        span,
    } = dt
    else {
        return dt.clone();
    };
    // §6.20.2 / §8.25: substitute one `#(...)` argument. A NAMED argument
    // (`C #(.T(T), .N(N))`) carries the binding inside its expression, so
    // rewrite that; leaving it unsubstituted dropped the whole named
    // argument list and the specialization fell back to its declared
    // defaults.
    fn rewrite_one(
        a: &Expression,
        type_binds: &HashMap<String, DataType>,
        val_params: &HashMap<String, Value>,
    ) -> Expression {
        match &a.kind {
            ExprKind::NamedArg(bx_named_arg) => {
                let Some(inner) = bx_named_arg.expr.as_deref() else {
                    return a.clone();
                };
                let rewritten = rewrite_one(inner, type_binds, val_params);
                Expression::new(
                    ExprKind::NamedArg(Box::new(NamedArgData {
                        name: bx_named_arg.name.clone(),
                        expr: Some(Box::new(rewritten)),
                    })),
                    a.span,
                )
            }
            ExprKind::Ident(bx_ident1) if (&**bx_ident1).path.len() == 1 && (&**bx_ident1).path[0].selects.is_empty() => { let h = &**bx_ident1;
                let s = &h.path[0].name.name;
                if let Some(bound_dt) = type_binds.get(s) {
                    Expression::new(ExprKind::TypeLiteral(Box::new(bound_dt.clone())), a.span)
                } else if val_params.contains_key(s) {
                    let v = eval_const_expr_val(a, val_params);
                    if !v.has_xz() && !v.is_real && let Some(n) = v.to_i64() {
                        return int_literal(n, a.span);
                    }
                    a.clone()
                } else {
                    a.clone()
                }
            }
            ExprKind::TypeLiteral(inner_dt) => {
                if let DataType::TypeReference {
                    name: tn,
                    dimensions: dims,
                    type_args: ta,
                    ..
                } = inner_dt.as_ref()
                    && tn.scopes.is_empty()
                    && ta.is_empty()
                    && let Some(bound_dt) = type_binds.get(&tn.name.name)
                {
                    let merged =
                        apply_outer_packed_dims_dt(bound_dt.clone(), dims, val_params);
                    Expression::new(ExprKind::TypeLiteral(Box::new(merged)), a.span)
                } else {
                    a.clone()
                }
            }
            _ => {
                if const_eval_i64_with_params(a, None).is_none()
                    && let Some(n) = const_eval_i64_with_params(a, Some(val_params))
                {
                    int_literal(n, a.span)
                } else {
                    a.clone()
                }
            }
        }
    }
    let rewrite_args = |args: &[Expression]| -> Vec<Expression> {
        args.iter()
            .map(|a| rewrite_one(a, type_binds, val_params))
            .collect()
    };
    let mut new_name = name.clone();
    for s in &mut new_name.scopes {
        if !s.type_args.is_empty() {
            s.type_args = rewrite_args(&s.type_args);
        }
    }
    DataType::TypeReference {
        name: new_name,
        dimensions: dimensions.clone(),
        type_args: rewrite_args(type_args),
        span: *span,
    }
}

fn fill_class_type_param_defaults(
    cls: &ElaboratedClass,
    type_binds: &mut HashMap<String, DataType>,
    val_params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
) {
    for (tpn, default_dt) in cls.type_param_default_types.iter() {
        if !type_binds.contains_key(tpn) {
            let mut substituted = match default_dt {
                DataType::TypeReference {
                    name,
                    dimensions,
                    type_args,
                    ..
                } if name.scopes.is_empty() && type_args.is_empty() => {
                    if let Some(prev) = type_binds.get(&name.name.name) {
                        apply_outer_packed_dims_dt(prev.clone(), dimensions, val_params)
                    } else {
                        default_dt.clone()
                    }
                }
                other => other.clone(),
            };
            if let Some(folded) = fold_packed_dims_with(&substituted, val_params, &|_, _| true) {
                substituted = folded;
            }
            type_binds.insert(tpn.clone(), substituted);
        }
    }
    let _ = elab;
}

fn resolve_member_in_class_or_base(
    start_cls: &ElaboratedClass,
    leaf: &str,
    outer_packed: &[PackedDimension],
    val_params: &HashMap<String, Value>,
    type_binds: &HashMap<String, DataType>,
    type_udims: &HashMap<String, Vec<UnpackedDimension>>,
    caller_params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
    visiting: &mut HashSet<String>,
    depth: u32,
) -> Option<ResolvedClassTypedef> {
    if depth >= 16 {
        return None;
    }
    let cur_cls = start_cls;
    let cur_vals = val_params;
    let cur_tbinds = type_binds;
    let cur_tudims = type_udims;

    let target = cur_cls.typedef_targets.get(leaf).or_else(|| {
        let mut qualified = cur_cls
            .typedef_targets
            .iter()
            .filter(|(k, _)| k.rsplit_once("::").is_some_and(|(_, l)| l == leaf));
        let first = qualified.next()?;
        qualified.next().is_none().then_some(first.1)
    });
    if let Some(target) = target {
        let inserted = visiting.insert(leaf.to_string());
        let (mut resolved_dt, inner_udims) = subst_class_dt(
            target,
            cur_cls,
            cur_vals,
            cur_tbinds,
            cur_tudims,
            caller_params,
            elab,
            visiting,
            depth + 1,
        );
        if inserted {
            visiting.remove(leaf);
        }
        resolved_dt = apply_outer_packed_dims_dt(resolved_dt, outer_packed, caller_params);
        let td_udims = cur_cls
            .typedef_unpacked_dims
            .get(leaf)
            .map(|d| fold_unpacked_dims(d, cur_vals, &elab.typedef_types))
            .unwrap_or_default();
        let mut udims = td_udims;
        udims.extend(inner_udims);
        let caller_overlay = ParamEnv::Overlay {
            base: &elab.parameters,
            top: caller_params,
        };
        let width_env = ChainedParams {
            first: cur_vals,
            second: &caller_overlay,
        };
        let w =
            resolve_type_width_env(&resolved_dt, Some(&width_env), Some(&elab.typedefs)).max(1);
        let elem_w = packed_inner_elem_width(&resolved_dt, cur_vals, &elab.typedefs);
        let signed = is_type_signed_resolved(&resolved_dt, &elab.typedef_types);
        return Some(ResolvedClassTypedef {
            data_type: resolved_dt,
            width: w,
            elem_width: elem_w,
            unpacked_dims: udims,
            signed,
        });
    }
    if let Some(base_name) = cur_cls.extends.as_deref()
        && let Some(base_cls) = elab.classes.get(base_name)
    {
        let (next_val_overrides, mut next_tbinds, mut next_tudims) = eval_extends_bindings(
            cur_cls,
            base_cls,
            cur_vals,
            cur_tbinds,
            cur_tudims,
            caller_params,
            elab,
            visiting,
            depth,
        );
        let next_vals = class_val_params_with_extends(
            base_cls,
            &next_val_overrides,
            &mut next_tbinds,
            &mut next_tudims,
            caller_params,
            elab,
            visiting,
            depth + 1,
        );
        if let Some(res) = resolve_member_in_class_or_base(
            base_cls,
            leaf,
            outer_packed,
            &next_vals,
            &next_tbinds,
            &next_tudims,
            caller_params,
            elab,
            visiting,
            depth + 1,
        ) {
            return Some(res);
        }
    }
    // §8.26.5: an interface class inherits types and parameters from every
    // extended interface class beyond the first (stored in `implements` and
    // `implements_param_values`).
    if cur_cls.is_interface {
        for imp_name in cur_cls.implements.iter() {
            let Some(imp_cls) = elab.classes.get(imp_name.as_str()) else {
                continue;
            };
            let imp_pvs: &[crate::ast::decl::ParamValue] = cur_cls
                .implements_param_values
                .iter()
                .find(|(n, _)| n == imp_name)
                .map(|(_, pvs)| pvs.as_slice())
                .unwrap_or(&[]);
            let (next_val_overrides, mut next_tbinds, mut next_tudims) = eval_base_bindings(
                imp_pvs,
                &[],
                cur_cls,
                imp_cls,
                cur_vals,
                cur_tbinds,
                cur_tudims,
                caller_params,
                elab,
                visiting,
                depth,
            );
            let next_vals = class_val_params_with_extends(
                imp_cls,
                &next_val_overrides,
                &mut next_tbinds,
                &mut next_tudims,
                caller_params,
                elab,
                visiting,
                depth + 1,
            );
            if let Some(res) = resolve_member_in_class_or_base(
                imp_cls,
                leaf,
                outer_packed,
                &next_vals,
                &next_tbinds,
                &next_tudims,
                caller_params,
                elab,
                visiting,
                depth + 1,
            ) {
                return Some(res);
            }
        }
    }
    None
}

fn bind_extends_expr(
    pn: &str,
    expr: &Expression,
    base_cls: &ElaboratedClass,
    env: &ParamEnv<'_>,
    cur_cls: &ElaboratedClass,
    cur_vals: &HashMap<String, Value>,
    cur_tbinds: &HashMap<String, DataType>,
    cur_tudims: &HashMap<String, Vec<UnpackedDimension>>,
    caller_params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
    visiting: &mut HashSet<String>,
    depth: u32,
    next_val_overrides: &mut HashMap<String, Value>,
    next_tbinds: &mut HashMap<String, DataType>,
    next_tudims: &mut HashMap<String, Vec<UnpackedDimension>>,
) {
    if base_cls.type_param_names.iter().any(|t| t == pn) {
        match &expr.kind {
            ExprKind::Ident(bx_ident2) if (&**bx_ident2).path.len() == 1 && (&**bx_ident2).path[0].selects.is_empty() => { let h = &**bx_ident2;
                let sym = &h.path[0].name.name;
                if let Some(dt) = cur_tbinds.get(sym) {
                    next_tbinds.insert(pn.to_string(), dt.clone());
                    if let Some(ud) = cur_tudims.get(sym) {
                        next_tudims.insert(pn.to_string(), ud.clone());
                    }
                    return;
                }
            }
            ExprKind::TypeLiteral(dt) => {
                let (sdt, sud) = subst_class_dt(
                    dt.as_ref(),
                    cur_cls,
                    cur_vals,
                    cur_tbinds,
                    cur_tudims,
                    caller_params,
                    elab,
                    visiting,
                    depth + 1,
                );
                next_tbinds.insert(pn.to_string(), sdt);
                if !sud.is_empty() {
                    next_tudims.insert(pn.to_string(), sud);
                }
                return;
            }
            _ => {}
        }
        let mut merged = caller_params.clone();
        for (k, v) in cur_vals {
            merged.insert(k.clone(), v.clone());
        }
        if let Some((dt, ud)) = resolve_type_arg_expr_at(expr, &merged, elab, depth) {
            next_tbinds.insert(pn.to_string(), dt);
            if !ud.is_empty() {
                next_tudims.insert(pn.to_string(), ud);
            }
        }
    } else {
        let v = eval_const_expr_val_env(expr, env);
        next_val_overrides.insert(pn.to_string(), v);
    }
}

fn eval_extends_bindings(
    cur_cls: &ElaboratedClass,
    base_cls: &ElaboratedClass,
    cur_vals: &HashMap<String, Value>,
    cur_tbinds: &HashMap<String, DataType>,
    cur_tudims: &HashMap<String, Vec<UnpackedDimension>>,
    caller_params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
    visiting: &mut HashSet<String>,
    depth: u32,
) -> (
    HashMap<String, Value>,
    HashMap<String, DataType>,
    HashMap<String, Vec<UnpackedDimension>>,
) {
    eval_base_bindings(
        &cur_cls.extends_param_values,
        &cur_cls.extends_type_args,
        cur_cls,
        base_cls,
        cur_vals,
        cur_tbinds,
        cur_tudims,
        caller_params,
        elab,
        visiting,
        depth,
    )
}

fn eval_base_bindings(
    param_values: &[crate::ast::decl::ParamValue],
    type_args_text: &[String],
    cur_cls: &ElaboratedClass,
    base_cls: &ElaboratedClass,
    cur_vals: &HashMap<String, Value>,
    cur_tbinds: &HashMap<String, DataType>,
    cur_tudims: &HashMap<String, Vec<UnpackedDimension>>,
    caller_params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
    visiting: &mut HashSet<String>,
    depth: u32,
) -> (
    HashMap<String, Value>,
    HashMap<String, DataType>,
    HashMap<String, Vec<UnpackedDimension>>,
) {
    use crate::ast::decl::ParamValue;
    let mut next_val_overrides: HashMap<String, Value> = HashMap::default();
    let mut next_tbinds: HashMap<String, DataType> = HashMap::default();
    let mut next_tudims: HashMap<String, Vec<UnpackedDimension>> = HashMap::default();
    if !param_values.is_empty() {
        let env = ParamEnv::Overlay {
            base: caller_params,
            top: cur_vals,
        };
        for (idx, pv) in param_values.iter().enumerate() {
            match pv {
                ParamValue::Expr(e) => match &e.kind {
                    ExprKind::NamedArg(bx_named_arg2) if bx_named_arg2.expr.is_some() => { let Some(inner) = bx_named_arg2.expr.as_ref() else { unreachable!() }; let pn = &bx_named_arg2.name; bind_extends_expr(
                        &pn.name,
                        inner,
                        base_cls,
                        &env,
                        cur_cls,
                        cur_vals,
                        cur_tbinds,
                        cur_tudims,
                        caller_params,
                        elab,
                        visiting,
                        depth,
                        &mut next_val_overrides,
                        &mut next_tbinds,
                        &mut next_tudims,
                    ) },
                    ExprKind::NamedArg(bx_named_arg3) if bx_named_arg3.expr.is_none() => {}
                    _ => {
                        if let Some(pn) = base_cls.param_order.get(idx) {
                            bind_extends_expr(
                                pn,
                                e,
                                base_cls,
                                &env,
                                cur_cls,
                                cur_vals,
                                cur_tbinds,
                                cur_tudims,
                                caller_params,
                                elab,
                                visiting,
                                depth,
                                &mut next_val_overrides,
                                &mut next_tbinds,
                                &mut next_tudims,
                            );
                        }
                    }
                },
                ParamValue::Type(dt) => {
                    if let Some(pn) = base_cls.param_order.get(idx)
                        && base_cls.type_param_names.iter().any(|t| t == pn)
                    {
                        let (sdt, sud) = subst_class_dt(
                            dt,
                            cur_cls,
                            cur_vals,
                            cur_tbinds,
                            cur_tudims,
                            caller_params,
                            elab,
                            visiting,
                            depth + 1,
                        );
                        next_tbinds.insert(pn.clone(), sdt);
                        if !sud.is_empty() {
                            next_tudims.insert(pn.clone(), sud);
                        }
                    }
                }
            }
        }
        return (next_val_overrides, next_tbinds, next_tudims);
    }

    for (idx, arg_txt) in type_args_text.iter().enumerate() {
        let Some(pn) = base_cls.param_order.get(idx) else {
            continue;
        };
        if base_cls.type_param_names.iter().any(|t| t == pn) {
            if let Some((dt, ud)) =
                eval_text_arg_as_dt(arg_txt, cur_tbinds, cur_tudims, elab, Span::dummy())
            {
                next_tbinds.insert(pn.clone(), dt);
                if !ud.is_empty() {
                    next_tudims.insert(pn.clone(), ud);
                }
            }
        } else if let Some(v) = eval_text_arg_as_val(arg_txt, cur_vals, caller_params) {
            next_val_overrides.insert(pn.clone(), v);
        }
    }
    (next_val_overrides, next_tbinds, next_tudims)
}

fn class_val_params_with_extends(
    cls: &ElaboratedClass,
    bound: &HashMap<String, Value>,
    type_binds: &mut HashMap<String, DataType>,
    type_udims: &mut HashMap<String, Vec<UnpackedDimension>>,
    caller_params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
    visiting: &mut HashSet<String>,
    depth: u32,
) -> HashMap<String, Value> {
    if depth >= 16 {
        fill_class_type_param_defaults(cls, type_binds, bound, elab);
        return class_default_values(cls, bound, caller_params);
    }
    let is_header_val = |pn: &String| {
        cls.param_order.iter().any(|p| p == pn)
            && !cls.type_param_names.iter().any(|t| t == pn)
    };
    let mut params: HashMap<String, Value> = bound.clone();
    for (pn, init) in cls.param_defaults.iter() {
        if !is_header_val(pn) || params.contains_key(pn) {
            continue;
        }
        if let Some(init) = init {
            let v = eval_const_expr_val_env(
                init,
                &ParamEnv::Overlay {
                    base: caller_params,
                    top: &params,
                },
            );
            params.insert(pn.clone(), v);
        }
    }
    fill_class_type_param_defaults(cls, type_binds, &params, elab);
    if let Some(base_name) = cls.extends.as_deref()
        && let Some(base_cls) = elab.classes.get(base_name)
    {
        let (base_ov, mut base_tb, mut base_tu) = eval_extends_bindings(
            cls,
            base_cls,
            &params,
            type_binds,
            type_udims,
            caller_params,
            elab,
            visiting,
            depth,
        );
        let base_vals = class_val_params_with_extends(
            base_cls,
            &base_ov,
            &mut base_tb,
            &mut base_tu,
            caller_params,
            elab,
            visiting,
            depth + 1,
        );
        for (k, v) in base_vals {
            params.entry(k).or_insert(v);
        }
    }
    for (pn, init) in cls.param_defaults.iter() {
        if is_header_val(pn) || bound.contains_key(pn) {
            continue;
        }
        if let Some(init) = init {
            let v = eval_const_expr_val_env(
                init,
                &ParamEnv::Overlay {
                    base: caller_params,
                    top: &params,
                },
            );
            params.insert(pn.clone(), v);
        }
    }
    params
}

/// §8.25.1: the width of a `Cls#(args)::td` (or `pkg::Cls#(args)::td`)
/// reference — a PARAMETERIZED class used as a scope prefix. The
/// string-keyed tables hold only the DEFAULT specialization, so the class
/// is walked from `elab.classes`, the `#(...)` args are bound to its
/// `param_order`, and the typedef's target is sized under those bindings
/// (`VecGen#(6)::vec_t` with `typedef logic [W-1:0] vec_t` → 6).
/// §8.25, §8.25.1, §6.20.3 (#1771): parse a textual class-scoped type
/// reference such as `box#(5)::item_t`, `box#(.W(5))::item_t`, or
/// `pkg::box#(5)::item_t` and compute its width against `elab`.
pub fn specialized_class_scope_width_of_text(text: &str, elab: &ElaboratedModule) -> Option<u32> {
    let trimmed = text.trim();
    if !trimmed.contains("::") {
        return None;
    }
    let wrapped = format!("module __xz_type_probe; {trimmed} __v; endmodule");
    let parsed = crate::sv_parser::parse(&wrapped);
    if !parsed.errors.is_empty() {
        return None;
    }
    let crate::ast::Description::Module(m) = parsed.source.descriptions.first()? else {
        return None;
    };
    let crate::ast::decl::ModuleItem::DataDeclaration(dd) = m.items.first()? else {
        return None;
    };
    let DataType::TypeReference {
        name, dimensions, ..
    } = &dd.data_type
    else {
        return None;
    };
    let mut w = specialized_class_scope_width(name, elab)?;
    for d in dimensions {
        let crate::ast::types::PackedDimension::Range { left, right, .. } = d else {
            return None;
        };
        let l = const_eval_i64_with_params(left, Some(&elab.parameters))?;
        let r = const_eval_i64_with_params(right, Some(&elab.parameters))?;
        w = w.checked_mul(u32::try_from(l.abs_diff(r) + 1).ok()?)?;
    }
    Some(w)
}

/// §8.25, §8.25.1 (aionhw/xezim#1844): the type a textual class-scoped
/// type reference such as `box#(5)::item_t` stands for (see
/// [`specialized_class_scope_type`]), packed dimensions written after it
/// included; the arguments and bounds are read in the design's constants.
pub fn specialized_class_scope_type_of_text(
    text: &str,
    elab: &ElaboratedModule,
) -> Option<DataType> {
    let trimmed = text.trim();
    if !trimmed.contains("::") || !trimmed.contains('#') {
        return None;
    }
    let wrapped = format!("module __xz_type_probe; {trimmed} __v; endmodule");
    let parsed = crate::sv_parser::parse(&wrapped);
    if !parsed.errors.is_empty() {
        return None;
    }
    let crate::ast::Description::Module(m) = parsed.source.descriptions.first()? else {
        return None;
    };
    let crate::ast::decl::ModuleItem::DataDeclaration(dd) = m.items.first()? else {
        return None;
    };
    specialized_decl_type(&dd.data_type, elab)
}

/// The prefix may also be a typedef of a specialization (`typedef
/// VecGen#(6) g_t;` ... `g_t::vec_t`, §6.18): it is followed to the
/// specialization it names.
///
/// The arguments are read in the class's own names first, then in the
/// design's: the order of a reference written in a class method, whose
/// naming scope is the executing class.
pub fn specialized_class_scope_width(
    name: &crate::ast::types::TypeName,
    elab: &ElaboratedModule,
) -> Option<u32> {
    specialized_class_scope_resolve_at(name, &[], &elab.parameters, elab, 0)
        .map(|r| r.width)
        .or_else(|| specialized_class_scope_width_at(name, elab, None, 0))
}

/// §8.25, §6.20.2, §23.10: [`specialized_class_scope_width`] for a
/// reference written in the scope whose constants `scope` holds (a module,
/// an instance with its own parameters, a package). The `#(...)` arguments
/// are constant expressions of that scope, so its names are read first: an
/// instance's `box#(Q)` reads that instance's `Q`, and a module constant
/// named like a class parameter (`box#(W)` with a module `W`) is the
/// module's, not the class's default.
pub fn specialized_class_scope_width_in(
    name: &crate::ast::types::TypeName,
    elab: &ElaboratedModule,
    scope: &dyn ParamLookup,
) -> Option<u32> {
    specialized_class_scope_width_at(name, elab, Some(scope), 0)
}

/// [`specialized_class_scope_width_in`] for a reference written in the
/// design's own scope (the top module, a package, `$unit`), whose
/// constants are the design's parameter table.
pub fn specialized_class_scope_width_in_design(
    name: &crate::ast::types::TypeName,
    elab: &ElaboratedModule,
) -> Option<u32> {
    specialized_class_scope_width_in(name, elab, &elab.parameters)
}

/// Two lookups asked in turn, neither copied: `first` answers for every
/// name it holds, `second` for the rest.
struct ChainedParams<'a> {
    first: &'a dyn ParamLookup,
    second: &'a dyn ParamLookup,
}

impl ParamLookup for ChainedParams<'_> {
    fn get(&self, key: &str) -> Option<&Value> {
        self.first.get(key).or_else(|| self.second.get(key))
    }
    fn contains_key(&self, key: &str) -> bool {
        self.first.contains_key(key) || self.second.contains_key(key)
    }
    fn keys(&self) -> crate::hasher::HashSet<&str> {
        let mut set = self.second.keys();
        set.extend(self.first.keys());
        set
    }
    fn rows(&self) -> Vec<(&str, &Value)> {
        let mut out = self.first.rows();
        let seen: crate::hasher::HashSet<&str> = out.iter().map(|(k, _)| *k).collect();
        out.extend(
            self.second
                .rows()
                .into_iter()
                .filter(|(k, _)| !seen.contains(k)),
        );
        out
    }
}

impl super::type_props::ConstEnv for ChainedParams<'_> {}

/// `specialized_class_scope_width` after `depth` rewrites of the name, with
/// the arguments read in `scope` first when one is given.
fn specialized_class_scope_width_at(
    name: &crate::ast::types::TypeName,
    elab: &ElaboratedModule,
    scope: Option<&dyn ParamLookup>,
    depth: u32,
) -> Option<u32> {
    if depth < 8
        && let Some(alt) = class_scope_types::specialized(name).or_else(|| {
            (!elab.typedefs.contains_key(&name.qualified()))
                .then(|| class_scope_types::through_alias(name))
                .flatten()
        })
        && let Some(w) = specialized_class_scope_width_at(&alt, elab, scope, depth + 1)
            .or_else(|| lookup_scoped_type(&alt, &elab.typedefs).copied())
    {
        return Some(w);
    }
    let (cls_name, type_args, nested, overrides) = specialization_binding(name, elab, scope)?;
    let cls = elab.classes.get(&cls_name)?;
    // §8.25: a typedef of one of the class's TYPE parameters
    // (`typedef T elem_t;`) takes the type that argument binds.
    if nested.is_empty()
        && let Some(target) = cls.typedef_targets.get(&name.name.name)
        && let DataType::TypeReference {
            name: tn,
            dimensions,
            type_args: targs,
            ..
        } = target
        && tn.scopes.is_empty()
        && dimensions.is_empty()
        && targs.is_empty()
        && cls.type_param_names.iter().any(|t| t == &tn.name.name)
        && let Some(arg) = cls
            .param_order
            .iter()
            .position(|p| p == &tn.name.name)
            .and_then(|i| type_args.get(i))
    {
        let params = class_default_values(cls, &overrides, &elab.parameters);
        let env = ParamEnv::Overlay {
            base: &elab.parameters,
            top: &params,
        };
        let w = match &arg.kind {
            ExprKind::TypeLiteral(dt) => {
                Some(resolve_type_width_env(dt, Some(&env), Some(&elab.typedefs)))
            }
            ExprKind::Ident(bx_ident3) if (&**bx_ident3).path.len() == 1 && (&**bx_ident3).path[0].selects.is_empty() => { let h = &**bx_ident3;
                let n = h.path[0].name.name.as_str();
                atom_keyword_width(n).or_else(|| elab.typedefs.get(n).copied())
            }
            _ => None,
        };
        if let Some(w) = w.filter(|w| *w > 0) {
            return Some(w);
        }
    }
    class_scope_typedef_width(&cls_name, &overrides, &nested, &name.name.name, elab)
}

/// The specialized class a scoped type name names, its `#(...)` arguments,
/// the classes nested in that specialization the name goes on to name, and
/// the value parameters the arguments bind (with `scope` read first when
/// one is given, then the class's own names and the design's).
#[allow(clippy::type_complexity)]
fn specialization_binding<'a>(
    name: &'a crate::ast::types::TypeName,
    elab: &'a ElaboratedModule,
    scope: Option<&dyn ParamLookup>,
) -> Option<(
    String,
    Vec<Expression>,
    Vec<&'a str>,
    HashMap<String, Value>,
)> {
    // The scope link carrying `#(...)` args names the specialized class;
    // without one, a link may be a typedef naming a specialization. The
    // links after it (and the classes the typedef nests into) name classes
    // nested in that specialization (§8.23).
    let (cls_key, cls, type_args, nested): (String, &ElaboratedClass, Vec<Expression>, Vec<&str>) =
        match name
            .scopes
            .iter()
            .enumerate()
            .rposition(|(i, s)| !s.type_args.is_empty() || name.bound.has_explicit_empty_spec(i))
        {
            Some(i) => {
                let (key, cls) = find_class_entry(&name.scopes, i, elab)?;
                let nested = name.scopes[i + 1..]
                    .iter()
                    .map(|s| s.name.name.as_str())
                    .collect();
                (key, cls, name.scopes[i].type_args.clone(), nested)
            }
            None => name
                .scopes
                .iter()
                .enumerate()
                .rev()
                .find_map(|(i, s)| {
                    let (c, a, mut n) = typedef_specialization(&s.name.name, elab)?;
                    let cls = elab.classes.get(&c)?.as_ref();
                    n.extend(name.scopes[i + 1..].iter().map(|s| s.name.name.as_str()));
                    Some((c, cls, a.to_vec(), n))
                })
                .or_else(|| {
                    (0..name.scopes.len()).find_map(|i| {
                        let (c, cls) = find_class_entry(&name.scopes, i, elab)?;
                        let n = name.scopes[i + 1..]
                            .iter()
                            .map(|s| s.name.name.as_str())
                            .collect();
                        Some((c, cls, Vec::new(), n))
                    })
                })?,
        };
    let overrides = bind_spec_args(cls, &type_args, elab, scope);
    Some((cls_key, type_args, nested, overrides))
}

/// The value parameters the `#(...)` arguments `type_args` bind in `cls`.
fn bind_spec_args(
    cls: &ElaboratedClass,
    type_args: &[Expression],
    elab: &ElaboratedModule,
    scope: Option<&dyn ParamLookup>,
) -> HashMap<String, Value> {
    // Bind the `#(...)` args: positional ones in `param_order` (type and
    // value params interleaved, §6.20.2), named ones by name (§8.25).
    // §6.20.2: an argument is a constant expression, which may name a
    // constant of the design (a localparam, a header parameter, a package
    // or `$unit` constant). Those are read from the design's own parameter
    // table, under the class's names: a process that loaded the design
    // from the cache or an artifact never filled the evaluator's fallback
    // table, and a module-body declaration is sized before it is filled.
    let defaults = class_default_values(cls, &HashMap::default(), &elab.parameters);
    let class_first = ParamEnv::Overlay {
        base: &elab.parameters,
        top: &defaults,
    };
    let chained;
    let arg_env: &dyn ParamLookup = match scope {
        Some(first) => {
            chained = ChainedParams {
                first,
                second: &class_first,
            };
            &chained
        }
        None => &class_first,
    };
    let mut overrides: HashMap<String, Value> = HashMap::default();
    for (i, arg) in type_args.iter().enumerate() {
        match &arg.kind {
            ExprKind::NamedArg(bx_named_arg4) => {let (pn, expr) = (&bx_named_arg4.name, &bx_named_arg4.expr);
                if let Some(e) = expr
                    && !cls.type_param_names.iter().any(|t| t == &pn.name)
                {
                    overrides.insert(pn.name.clone(), eval_const_expr_val_env(e, &arg_env));
                }
            }
            _ => {
                if let Some(pn) = cls.param_order.get(i)
                    && !cls.type_param_names.iter().any(|t| t == pn)
                {
                    overrides.insert(pn.clone(), eval_const_expr_val_env(arg, &arg_env));
                }
            }
        }
    }
    overrides
}

/// §8.25, §23.10: [`specialized_decl_type_in`] for a reference to `cls`, a
/// class the naming module declares itself (`box#(Q)::item_t m;` in a module
/// that declares `box`). An instance's own classes are registered after its
/// data declarations, and a same-named class elsewhere must not answer for
/// it. `class_name` is the name the reference spells the class with.
pub fn specialized_decl_type_of_class(
    dt: &DataType,
    class_name: &str,
    cls: &ElaboratedClass,
    elab: &ElaboratedModule,
    scope: &dyn ParamLookup,
) -> Option<DataType> {
    let DataType::TypeReference {
        name,
        dimensions,
        type_args,
        ..
    } = dt
    else {
        return None;
    };
    let [link] = name.scopes.as_slice() else {
        return None;
    };
    if !type_args.is_empty() || link.type_args.is_empty() || link.name.name != class_name {
        return None;
    }
    let overrides = bind_spec_args(cls, &link.type_args, elab, Some(scope));
    let params = class_default_values(cls, &overrides, &elab.parameters);
    let env = ParamEnv::Overlay {
        base: &elab.parameters,
        top: &params,
    };
    let inner = specialize_class_typedef(cls, &name.name.name, &env)?;
    let dims = fold_dims_env(dimensions, scope)?;
    with_outer_packed_dims(inner, dims)
}

/// Resolve `C#(args)::T` (with optional `outer_packed` dimensions) using the
/// active caller parameter environment (`caller_params`) into a full
/// [`ResolvedClassTypedef`].
pub fn specialized_class_scope_resolve(
    name: &crate::ast::types::TypeName,
    outer_packed: &[PackedDimension],
    caller_params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
) -> Option<ResolvedClassTypedef> {
    specialized_class_scope_resolve_at(name, outer_packed, caller_params, elab, 0)
}

/// Resolve any `DataType` that references a specialized class typedef (either
/// directly at top level or inside a packed/unpacked struct or enum base).
pub fn resolve_specialized_class_data_type(
    dt: &DataType,
    caller_params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
) -> Option<ResolvedClassTypedef> {
    resolve_specialized_class_dt_depth(dt, caller_params, elab, 0)
}

fn resolve_specialized_class_dt_depth(
    dt: &DataType,
    caller_params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
    depth: u32,
) -> Option<ResolvedClassTypedef> {
    if depth >= 8 {
        return None;
    }
    match dt {
        DataType::TypeReference {
            name, dimensions, ..
        } if name.has_scope() => {
            if declared_user_nettype(elab, dt).is_some() {
                return None;
            }
            specialized_class_scope_resolve_at(name, dimensions, caller_params, elab, depth)
        }
        DataType::Struct(su) => {
            let mut changed = false;
            let mut out = su.clone();
            for (mi, m) in su.members.iter().enumerate() {
                if let Some(sub) =
                    resolve_specialized_class_dt_depth(&m.data_type, caller_params, elab, depth + 1)
                {
                    changed = true;
                    out.members[mi].data_type = sub.data_type;
                    if !sub.unpacked_dims.is_empty() {
                        for decl in &mut out.members[mi].declarators {
                            decl.dimensions.extend(sub.unpacked_dims.clone());
                        }
                    }
                }
            }
            if !changed {
                return None;
            }
            let wrapped = DataType::Struct(out);
            let sized =
                size_struct_member_dims(&wrapped, caller_params, &elab.typedef_types, false)
                    .unwrap_or(wrapped);
            let folded =
                fold_packed_dims_with(&sized, caller_params, &|_, _| true).unwrap_or(sized);
            let w = resolve_type_width(&folded, Some(caller_params), Some(&elab.typedefs));
            let elem_w = packed_inner_elem_width(&folded, caller_params, &elab.typedefs);
            let signed = is_type_signed_resolved(&folded, &elab.typedef_types);
            Some(ResolvedClassTypedef {
                data_type: folded,
                width: w,
                elem_width: elem_w,
                unpacked_dims: Vec::new(),
                signed,
            })
        }
        DataType::Enum(et) => {
            let bt = et.base_type.as_ref()?;
            let sub = resolve_specialized_class_dt_depth(bt, caller_params, elab, depth + 1)?;
            let mut out = et.clone();
            out.base_type = Some(Box::new(sub.data_type));
            let wrapped = DataType::Enum(out);
            let folded =
                fold_packed_dims_with(&wrapped, caller_params, &|_, _| true).unwrap_or(wrapped);
            let w = resolve_type_width(&folded, Some(caller_params), Some(&elab.typedefs));
            let elem_w = packed_inner_elem_width(&folded, caller_params, &elab.typedefs);
            let signed = is_type_signed_resolved(&folded, &elab.typedef_types);
            Some(ResolvedClassTypedef {
                data_type: folded,
                width: w,
                elem_width: elem_w,
                unpacked_dims: Vec::new(),
                signed,
            })
        }
        _ => None,
    }
}

/// `specialized_class_scope_resolve` after `depth` rewrites of the name.
fn specialized_class_scope_resolve_at(
    name: &crate::ast::types::TypeName,
    outer_packed: &[PackedDimension],
    caller_params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
    depth: u32,
) -> Option<ResolvedClassTypedef> {
    if depth < 8
        && let Some(alt) = class_scope_types::specialized(name).or_else(|| {
            (!elab.typedefs.contains_key(&name.qualified()))
                .then(|| class_scope_types::through_alias(name))
                .flatten()
        })
        && let Some(res) = specialized_class_scope_resolve_at(
            &alt,
            outer_packed,
            caller_params,
            elab,
            depth + 1,
        )
        .or_else(|| {
            let alt_is_param_class = alt.scopes.iter().enumerate().any(|(i, s)| {
                s.type_args.is_empty()
                    && !alt.bound.has_explicit_empty_spec(i)
                    && find_class_entry(&alt.scopes, i, elab)
                        .is_some_and(|(_, c)| !c.param_order.is_empty())
            });
            if alt_is_param_class {
                return None;
            }
            lookup_scoped_type(&alt, &elab.typedefs).copied().map(|w| {
                let dt = lookup_scoped_type(&alt, &elab.typedef_types)
                    .cloned()
                    .unwrap_or(DataType::TypeReference {
                        name: Box::new(alt.clone()),
                        dimensions: Vec::new(),
                        type_args: Vec::new(),
                        span: alt.name.span,
                    });
                let dt = apply_outer_packed_dims_dt(dt, outer_packed, caller_params);
                let final_w = if outer_packed.is_empty() {
                    w
                } else {
                    resolve_type_width(&dt, Some(caller_params), Some(&elab.typedefs)).max(w)
                };
                let elem_w = packed_inner_elem_width(&dt, caller_params, &elab.typedefs);
                let signed = is_type_signed_resolved(&dt, &elab.typedef_types);
                let udims = lookup_scoped_type(&alt, &elab.typedef_unpacked_dims)
                    .cloned()
                    .unwrap_or_default();
                ResolvedClassTypedef {
                    data_type: dt,
                    width: final_w,
                    elem_width: elem_w,
                    unpacked_dims: udims,
                    signed,
                }
            })
        })
    {
        return Some(res);
    }

    let (cls_key, cls, type_args, nested): (String, &ElaboratedClass, Vec<Expression>, Vec<&str>) =
        match name
            .scopes
            .iter()
            .enumerate()
            .rposition(|(i, s)| !s.type_args.is_empty() || name.bound.has_explicit_empty_spec(i))
        {
            Some(i) => {
                let (key, cls) = find_class_entry(&name.scopes, i, elab)?;
                let nested = name.scopes[i + 1..]
                    .iter()
                    .map(|s| s.name.name.as_str())
                    .collect();
                (key, cls, name.scopes[i].type_args.clone(), nested)
            }
            None => name
                .scopes
                .iter()
                .enumerate()
                .rev()
                .find_map(|(i, s)| {
                    let (c, a, mut n) = typedef_specialization(&s.name.name, elab)?;
                    let cls = elab.classes.get(&c)?.as_ref();
                    n.extend(name.scopes[i + 1..].iter().map(|s| s.name.name.as_str()));
                    Some((c, cls, a.to_vec(), n))
                })
                .or_else(|| {
                    (0..name.scopes.len()).find_map(|i| {
                        let (c, cls) = find_class_entry(&name.scopes, i, elab)?;
                        let n = name.scopes[i + 1..]
                            .iter()
                            .map(|s| s.name.name.as_str())
                            .collect();
                        Some((c, cls, Vec::new(), n))
                    })
                })?,
        };
    let mut val_overrides: HashMap<String, Value> = HashMap::default();
    let mut type_binds: HashMap<String, DataType> = HashMap::default();
    let mut type_udims: HashMap<String, Vec<UnpackedDimension>> = HashMap::default();
    for (i, arg) in type_args.iter().enumerate() {
        match &arg.kind {
            ExprKind::NamedArg(bx_named_arg5) => {let (pn, expr) = (&bx_named_arg5.name, &bx_named_arg5.expr);
                if let Some(e) = expr {
                    if cls.type_param_names.iter().any(|t| t == &pn.name) {
                        if let Some((dt, ud)) =
                            resolve_type_arg_expr_at(e, caller_params, elab, depth)
                        {
                            type_binds.insert(pn.name.clone(), dt);
                            if !ud.is_empty() {
                                type_udims.insert(pn.name.clone(), ud);
                            }
                        }
                    } else {
                        val_overrides.insert(pn.name.clone(), eval_const_expr_val(e, caller_params));
                    }
                }
            }
            _ => {
                if let Some(pn) = cls.param_order.get(i) {
                    if cls.type_param_names.iter().any(|t| t == pn) {
                        if let Some((dt, ud)) =
                            resolve_type_arg_expr_at(arg, caller_params, elab, depth)
                        {
                            type_binds.insert(pn.clone(), dt);
                            if !ud.is_empty() {
                                type_udims.insert(pn.clone(), ud);
                            }
                        }
                    } else {
                        val_overrides.insert(pn.clone(), eval_const_expr_val(arg, caller_params));
                    }
                }
            }
        }
    }

    let mut cur_cls = cls;
    let mut cur_key = cls_key;
    let mut type_binds = type_binds;
    let mut type_udims = type_udims;
    let mut visiting = HashSet::default();
    let mut val_params = class_val_params_with_extends(
        cur_cls,
        &val_overrides,
        &mut type_binds,
        &mut type_udims,
        caller_params,
        elab,
        &mut visiting,
        depth,
    );
    for n in &nested {
        let qualified = format!("{cur_key}::{n}");
        let (key, sub) = [qualified.as_str(), *n].into_iter().find_map(|k| {
            let c = elab.classes.get(k)?.as_ref();
            (k.contains("::") || c.enclosing.as_deref().is_none_or(|e| e == cur_key))
                .then_some((k.to_string(), c))
        })?;
        val_params = class_val_params_with_extends(
            sub,
            &val_params,
            &mut type_binds,
            &mut type_udims,
            caller_params,
            elab,
            &mut visiting,
            depth,
        );
        cur_cls = sub;
        cur_key = key;
    }

    resolve_member_in_class_or_base(
        cur_cls,
        &name.name.name,
        outer_packed,
        &val_params,
        &type_binds,
        &type_udims,
        caller_params,
        elab,
        &mut visiting,
        depth,
    )
}

/// The value parameters and body constants of `cls` in declaration order:
/// an entry of `bound` as given, any other from its default evaluated
/// under the ones before it (so a body `localparam N = W * 2` follows a
/// bound `W`), falling back to `base_params` for enclosing/package constants
/// (a default `W = PX + 2` that names a module localparam, §6.20.2).
fn class_default_values(
    cls: &ElaboratedClass,
    bound: &HashMap<String, Value>,
    base_params: &HashMap<String, Value>,
) -> HashMap<String, Value> {
    let mut params: HashMap<String, Value> = bound.clone();
    for (pn, init) in cls.param_defaults.iter() {
        if bound.contains_key(pn) {
            continue;
        }
        if let Some(init) = init {
            let v = eval_const_expr_val_env(
                init,
                &ParamEnv::Overlay {
                    base: base_params,
                    top: &params,
                },
            );
            params.insert(pn.clone(), v);
        }
    }
    params
}

/// §8.23, §8.25.1: the width of typedef `leaf` of class `cls_name` — or of
/// the class reached from it through the nested-class names `nested`
/// (`Outer#(6)::Inner::td`) — with the value parameters in `bound` taking
/// the place of their defaults. A nested class sees its enclosing classes'
/// parameters. None when a link names no such class or typedef.
pub fn class_scope_typedef_width(
    cls_name: &str,
    bound: &HashMap<String, Value>,
    nested: &[&str],
    leaf: &str,
    elab: &ElaboratedModule,
) -> Option<u32> {
    let mut cls = elab.classes.get(cls_name)?;
    let mut cur = cls_name.to_string();
    let mut type_binds: HashMap<String, DataType> = HashMap::default();
    let mut type_udims: HashMap<String, Vec<UnpackedDimension>> = HashMap::default();
    let mut visiting = HashSet::default();
    let mut params = class_val_params_with_extends(
        cls,
        bound,
        &mut type_binds,
        &mut type_udims,
        &elab.parameters,
        elab,
        &mut visiting,
        0,
    );
    for n in nested {
        let qualified = format!("{cur}::{n}");
        let (key, sub) = [qualified.as_str(), n].into_iter().find_map(|k| {
            let c = elab.classes.get(k)?;
            (k.contains("::") || c.enclosing.as_deref().is_none_or(|e| e == cur))
                .then_some((k.to_string(), c))
        })?;
        params = class_val_params_with_extends(
            sub,
            &params,
            &mut type_binds,
            &mut type_udims,
            &elab.parameters,
            elab,
            &mut visiting,
            0,
        );
        cls = sub;
        cur = key;
    }
    if let Some(res) = resolve_member_in_class_or_base(
        cls,
        leaf,
        &[],
        &params,
        &type_binds,
        &type_udims,
        &elab.parameters,
        elab,
        &mut visiting,
        0,
    ) {
        return Some(res.width);
    }
    // A typedef name several classes declare goes by its class-qualified
    // spelling (`Inner::td`), as a nested class name does.
    let target = cls.typedef_targets.get(leaf).or_else(|| {
        let mut qualified = cls
            .typedef_targets
            .iter()
            .filter(|(k, _)| k.rsplit_once("::").is_some_and(|(_, l)| l == leaf));
        let first = qualified.next()?;
        qualified.next().is_none().then_some(first.1)
    })?;
    // A dimension may name a design constant too (`[W+PX-1:0]`).
    let env = ParamEnv::Overlay {
        base: &elab.parameters,
        top: &params,
    };
    Some(class_typedef_target_width(cls, target, &env, elab).max(1))
}

/// §6.18, §7.2.1, §8.25: the type a `Cls#(args)::td` reference stands for,
/// written out with the specialization's values: every packed dimension
/// that names a parameter is folded to literals, and a reference to another
/// typedef of the class (`typedef item_t [1:0] pair_t;`) is replaced by that
/// typedef's type. The tables hold the default specialization's type, whose
/// struct member ranges still name the class's parameters, so a member
/// select or a packed-array element of a specialization laid its members
/// out at the wrong offsets. The arguments are read as for
/// [`specialized_class_scope_width`] (the class's names first). None when
/// the reference names no class typedef, when the type names a type
/// parameter or a specialization of its own, or when a bound does not fold.
pub fn specialized_class_scope_type(
    name: &crate::ast::types::TypeName,
    elab: &ElaboratedModule,
) -> Option<DataType> {
    specialized_class_scope_type_at(name, elab, None, 0)
}

/// [`specialized_class_scope_type`] for a reference written in the scope
/// whose constants `scope` holds (read first, as in
/// [`specialized_class_scope_width_in`]).
pub fn specialized_class_scope_type_in(
    name: &crate::ast::types::TypeName,
    elab: &ElaboratedModule,
    scope: &dyn ParamLookup,
) -> Option<DataType> {
    specialized_class_scope_type_at(name, elab, Some(scope), 0)
}

/// §6.18, §8.25: a declared type `dt` written through a specialization
/// (`box#(PX)::item_t [1:0]`), with the arguments and the packed dimensions
/// written on the reference read in `scope`, as the type it stands for (see
/// [`specialized_class_scope_type`]). None for any other type.
pub fn specialized_decl_type_in(
    dt: &DataType,
    elab: &ElaboratedModule,
    scope: &dyn ParamLookup,
) -> Option<DataType> {
    specialized_decl_type_at(dt, elab, Some(scope))
}

/// [`specialized_decl_type_in`] for a declaration in a method or a process,
/// with the arguments read as for [`specialized_class_scope_width`] and the
/// dimensions on the reference in the design's constants.
pub fn specialized_decl_type(dt: &DataType, elab: &ElaboratedModule) -> Option<DataType> {
    specialized_decl_type_at(dt, elab, None)
}

fn specialized_decl_type_at(
    dt: &DataType,
    elab: &ElaboratedModule,
    scope: Option<&dyn ParamLookup>,
) -> Option<DataType> {
    let DataType::TypeReference {
        name,
        dimensions,
        type_args,
        ..
    } = dt
    else {
        return None;
    };
    if !type_args.is_empty() || !name.scopes.iter().any(|s| !s.type_args.is_empty()) {
        return None;
    }
    let inner = specialized_class_scope_type_at(name, elab, scope, 0)?;
    let dims = fold_dims_env(dimensions, scope.unwrap_or(&elab.parameters))?;
    with_outer_packed_dims(inner, dims)
}

/// [`specialized_decl_type_in`] for a declaration of the design's own scope
/// (the top module, a package, `$unit`).
pub fn specialized_decl_type_in_design(dt: &DataType, elab: &ElaboratedModule) -> Option<DataType> {
    specialized_decl_type_in(dt, elab, &elab.parameters)
}

fn specialized_class_scope_type_at(
    name: &crate::ast::types::TypeName,
    elab: &ElaboratedModule,
    scope: Option<&dyn ParamLookup>,
    depth: u32,
) -> Option<DataType> {
    if depth < 8
        && let Some(alt) = class_scope_types::specialized(name).or_else(|| {
            (!elab.typedefs.contains_key(&name.qualified()))
                .then(|| class_scope_types::through_alias(name))
                .flatten()
        })
        && let Some(t) = specialized_class_scope_type_at(&alt, elab, scope, depth + 1)
    {
        return Some(t);
    }
    let (cls_name, _, nested, overrides) = specialization_binding(name, elab, scope)?;
    let mut cls = elab.classes.get(&cls_name)?;
    let mut cur = cls_name;
    let mut params = class_default_values(cls, &overrides, &elab.parameters);
    for n in &nested {
        let qualified = format!("{cur}::{n}");
        let (key, sub) = [qualified.as_str(), n].into_iter().find_map(|k| {
            let c = elab.classes.get(k)?;
            (k.contains("::") || c.enclosing.as_deref().is_none_or(|e| e == cur))
                .then_some((k.to_string(), c))
        })?;
        params = class_default_values(sub, &params, &elab.parameters);
        cls = sub;
        cur = key;
    }
    let env = ParamEnv::Overlay {
        base: &elab.parameters,
        top: &params,
    };
    specialize_class_typedef(&**cls, &name.name.name, &env)
}

/// The typedef `leaf` of `cls` written out under `env` (see
/// [`specialize_class_type`]). None for a typedef with unpacked dimensions
/// (`typedef item_t alias_u [2];`), which is an array, not the type
/// written out here.
pub(super) fn specialize_class_typedef(
    cls: &dyn ClassTypedefScope,
    leaf: &str,
    env: &dyn ParamLookup,
) -> Option<DataType> {
    let (key, target) = class_typedef_target(cls, leaf)?;
    if cls.typedef_has_unpacked(key) || cls.typedef_has_unpacked(leaf) {
        return None;
    }
    specialize_class_type(cls, target, env, 0)
}

/// The typedefs a class declares, as [`specialize_class_type`] reads them:
/// from an elaborated class, or from the declarations a constant
/// expression outside the class can reach (`$bits(box#(PX)::item_t)`).
pub(super) trait ClassTypedefScope {
    /// The typedef registered under exactly `key`.
    fn typedef_exact(&self, key: &str) -> Option<(&str, &DataType)>;
    /// Every typedef, for a lookup by leaf name.
    fn typedef_entries(&self) -> Vec<(&str, &DataType)>;
    /// Whether the typedef `key` has unpacked dimensions.
    fn typedef_has_unpacked(&self, key: &str) -> bool;
    /// Whether `name` is a type parameter of the class.
    fn is_type_param(&self, name: &str) -> bool;
}

impl ClassTypedefScope for ElaboratedClass {
    fn typedef_exact(&self, key: &str) -> Option<(&str, &DataType)> {
        self.typedef_targets
            .get_key_value(key)
            .map(|(k, t)| (k.as_str(), t))
    }
    fn typedef_entries(&self) -> Vec<(&str, &DataType)> {
        self.typedef_targets
            .iter()
            .map(|(k, t)| (k.as_str(), t))
            .collect()
    }
    fn typedef_has_unpacked(&self, key: &str) -> bool {
        self.typedef_unpacked_dims.contains_key(key)
    }
    fn is_type_param(&self, name: &str) -> bool {
        self.type_param_names.iter().any(|t| t == name)
    }
}

/// The key and type of the typedef `leaf` of `cls`. A typedef name several
/// classes declare goes by its class-qualified spelling (`box::item_t`),
/// as in [`class_scope_typedef_width`].
pub(super) fn class_typedef_target<'a>(
    cls: &'a dyn ClassTypedefScope,
    leaf: &str,
) -> Option<(&'a str, &'a DataType)> {
    if let Some(found) = cls.typedef_exact(leaf) {
        return Some(found);
    }
    let entries = cls.typedef_entries();
    let mut qualified = entries
        .into_iter()
        .filter(|(k, _)| k.rsplit_once("::").is_some_and(|(_, l)| l == leaf));
    let first = qualified.next()?;
    qualified.next().is_none().then_some(first)
}

/// `dt`, written in class `cls`, with its packed dimensions folded under
/// `env` and its references to the class's own typedefs replaced by their
/// types (see [`specialized_class_scope_type`]).
pub(super) fn specialize_class_type(
    cls: &dyn ClassTypedefScope,
    dt: &DataType,
    env: &dyn ParamLookup,
    depth: u32,
) -> Option<DataType> {
    if depth > 16 {
        return None;
    }
    match dt {
        DataType::IntegerVector {
            kind,
            signing,
            dimensions,
            span,
        } => Some(DataType::IntegerVector {
            kind: *kind,
            signing: *signing,
            dimensions: fold_dims_env(dimensions, env)?,
            span: *span,
        }),
        DataType::Implicit {
            signing,
            dimensions,
            span,
        } => Some(DataType::Implicit {
            signing: *signing,
            dimensions: fold_dims_env(dimensions, env)?,
            span: *span,
        }),
        DataType::IntegerAtom { .. } | DataType::Real { .. } | DataType::Simple { .. } => {
            Some(dt.clone())
        }
        DataType::Struct(su) => {
            let mut out = su.clone();
            out.dimensions = fold_dims_env(&su.dimensions, env)?;
            for m in &mut out.members {
                m.data_type = specialize_class_type(cls, &m.data_type, env, depth + 1)?;
                for d in &m.declarators {
                    // An unpacked member dimension naming a parameter is
                    // not folded here; such a type keeps its table entry.
                    if d.dimensions.iter().any(|u| {
                        !matches!(u, UnpackedDimension::Expression { expr, .. }
                            if const_eval_i64_with_params(expr, None).is_some())
                            && !matches!(u, UnpackedDimension::Range { left, right, .. }
                            if const_eval_i64_with_params(left, None).is_some()
                                && const_eval_i64_with_params(right, None).is_some())
                    }) {
                        return None;
                    }
                }
            }
            Some(DataType::Struct(out))
        }
        DataType::Enum(et) => {
            let mut out = et.clone();
            out.dimensions = fold_dims_env(&et.dimensions, env)?;
            if let Some(base) = &et.base_type {
                out.base_type = Some(Box::new(specialize_class_type(cls, base, env, depth + 1)?));
            }
            Some(DataType::Enum(out))
        }
        DataType::TypeReference {
            name,
            dimensions,
            type_args,
            ..
        } => {
            if !type_args.is_empty() || name.scopes.iter().any(|s| !s.type_args.is_empty()) {
                return None;
            }
            let leaf = name.name.name.as_str();
            if cls.is_type_param(leaf) {
                return None;
            }
            let dims = fold_dims_env(dimensions, env)?;
            // A reference to a typedef of the class itself, by its own name
            // or by the class-qualified spelling it was given.
            let own = if name.scopes.is_empty() {
                class_typedef_target(cls, leaf)
            } else {
                cls.typedef_exact(&name.qualified())
            };
            if let Some((key, next)) = own {
                if cls.typedef_has_unpacked(key) || cls.typedef_has_unpacked(leaf) {
                    return None;
                }
                // An enum keeps its name (§6.19: each enum is its own type)
                // unless its base type names a parameter.
                if let DataType::Enum(et) = next
                    && et.dimensions.is_empty()
                    && et.base_type.as_deref().is_none_or(|b| {
                        specialize_class_type(cls, b, env, depth + 1)
                            .is_some_and(|f| same_packed_dims(b, &f))
                    })
                {
                    let mut out = dt.clone();
                    if let DataType::TypeReference { dimensions, .. } = &mut out {
                        *dimensions = dims;
                    }
                    return Some(out);
                }
                let inner = specialize_class_type(cls, next, env, depth + 1)?;
                return with_outer_packed_dims(inner, dims);
            }
            // A typedef of the design (or of a package) does not depend on
            // the class's parameters.
            let mut out = dt.clone();
            if let DataType::TypeReference { dimensions, .. } = &mut out {
                *dimensions = dims;
            }
            Some(out)
        }
        _ => None,
    }
}

/// Whether `a` and `b` (the same type, `b` folded) were written with
/// literal bounds already, so folding changed nothing.
fn same_packed_dims(a: &DataType, b: &DataType) -> bool {
    let dims = |t: &DataType| -> Vec<(Option<i64>, Option<i64>)> {
        let ds: &[PackedDimension] = match t {
            DataType::IntegerVector { dimensions, .. }
            | DataType::Implicit { dimensions, .. }
            | DataType::TypeReference { dimensions, .. } => dimensions,
            _ => &[],
        };
        ds.iter()
            .map(|d| match d {
                PackedDimension::Range { left, right, .. } => (
                    const_eval_i64_with_params(left, None),
                    const_eval_i64_with_params(right, None),
                ),
                _ => (None, None),
            })
            .collect()
    };
    dims(a) == dims(b)
}

/// Whether a type written out by [`specialized_decl_type_in`] stands in
/// for the declared reference: a packed struct or union, the shape whose
/// member layout follows the specialization, or a vector (§7.4.1: packed
/// dimensions written on the declaration, `box#(PX)::vec_t [3:0] v;`, make
/// it an array of the specialization's vector). Any other type keeps its
/// declared reference.
pub fn packed_specialized_type(dt: &DataType) -> bool {
    matches!(dt, DataType::Struct(su) if su.packed && !su.tagged)
        || matches!(dt, DataType::IntegerVector { .. })
}

/// Packed dimensions `dims` folded to literal bounds under `env`; None when
/// one does not fold or is not a range.
fn fold_dims_env(dims: &[PackedDimension], env: &dyn ParamLookup) -> Option<Vec<PackedDimension>> {
    dims.iter()
        .map(|d| {
            let PackedDimension::Range { left, right, span } = d else {
                return None;
            };
            let l = const_eval_i64_with_params_env(left, Some(&env))?;
            let r = const_eval_i64_with_params_env(right, Some(&env))?;
            Some(PackedDimension::Range {
                left: Box::new(int_literal(l, left.span)),
                right: Box::new(int_literal(r, right.span)),
                span: *span,
            })
        })
        .collect()
}

/// §7.4.1: type `inner` with packed dimensions `outer` written before its
/// own (`item_t [1:0]` of a struct type is `struct packed {..} [1:0]`).
fn with_outer_packed_dims(inner: DataType, outer: Vec<PackedDimension>) -> Option<DataType> {
    if outer.is_empty() {
        return Some(inner);
    }
    let prepend = |own: &mut Vec<PackedDimension>| {
        let mut dims = outer.clone();
        dims.append(own);
        *own = dims;
    };
    let mut out = inner;
    match &mut out {
        DataType::Struct(su) if su.packed => prepend(&mut su.dimensions),
        DataType::Enum(et) => prepend(&mut et.dimensions),
        DataType::IntegerVector { dimensions, .. }
        | DataType::Implicit { dimensions, .. }
        | DataType::TypeReference { dimensions, .. } => prepend(dimensions),
        _ => return None,
    }
    Some(out)
}

/// §6.18, §8.25: the width of a class typedef's `target` under `env`. A
/// target that names another typedef of the same class (`typedef item_t
/// alias_t;`, `typedef item_t [1:0] pair_t;`) stands for that typedef
/// under the same parameter values, so the reference is followed through
/// the class's own typedefs, its packed dimensions multiplied in. The
/// design-wide table holds one width per bare name, sized with no class
/// parameter in scope, so it cannot answer for a specialization.
fn class_typedef_target_width<P: ParamLookup>(
    cls: &ElaboratedClass,
    target: &DataType,
    env: &P,
    elab: &ElaboratedModule,
) -> u32 {
    let mut cur = target;
    let mut mul: u64 = 1;
    for _ in 0..8 {
        let DataType::TypeReference {
            name,
            dimensions,
            type_args,
            ..
        } = cur
        else {
            break;
        };
        let leaf = name.name.name.as_str();
        // A type parameter, a typedef with unpacked dimensions or a name
        // the class does not declare keeps the resolver's answer.
        let Some(next) = (name.scopes.is_empty()
            && type_args.is_empty()
            && !cls.type_param_names.iter().any(|t| t == leaf)
            && !cls.typedef_unpacked_dims.contains_key(leaf))
        .then(|| cls.typedef_targets.get(leaf))
        .flatten() else {
            break;
        };
        let Some(dims) = packed_dims_width(dimensions, env) else {
            break;
        };
        mul = mul.saturating_mul(dims);
        cur = next;
    }
    let w = u64::from(resolve_type_width_env(cur, Some(env), Some(&elab.typedefs)));
    u32::try_from(w.saturating_mul(mul)).unwrap_or(u32::MAX)
}

/// The number of elements of packed dimensions `dims` (1 for none); None
/// when a bound is not a constant.
fn packed_dims_width<P: ParamLookup>(dims: &[PackedDimension], env: &P) -> Option<u64> {
    let mut total: u64 = 1;
    for d in dims {
        let PackedDimension::Range { left, right, .. } = d else {
            return None;
        };
        let l = const_eval_i64_with_params_env(left, Some(env))?;
        let r = const_eval_i64_with_params_env(right, Some(env))?;
        total = total.saturating_mul(l.abs_diff(r).saturating_add(1));
    }
    Some(total)
}

/// §6.18/§8.25.1: the class and `#(...)` args a typedef names when it
/// aliases a class specialization (`typedef holder #(byte, 6) h_t;`),
/// following plain alias hops, and the classes nested in that
/// specialization the alias goes on to name (`typedef box #(6)::pay
/// p_t;`, §8.23); None for any other typedef.
fn typedef_specialization<'a>(
    name: &str,
    elab: &'a ElaboratedModule,
) -> Option<(String, &'a [Expression], Vec<&'a str>)> {
    let mut cur = elab.typedef_types.get(name)?;
    for _ in 0..16 {
        let DataType::TypeReference {
            name: tn,
            type_args,
            dimensions,
            ..
        } = cur
        else {
            return None;
        };
        if !dimensions.is_empty() {
            return None;
        }
        if !type_args.is_empty() {
            let key = find_class_key_for_typename(tn, elab)?;
            return Some((key, type_args.as_slice(), Vec::new()));
        }
        if !tn.scopes.is_empty()
            && let Some(i) = tn
                .scopes
                .iter()
                .enumerate()
                .rposition(|(idx, s)| !s.type_args.is_empty() || tn.bound.has_explicit_empty_spec(idx))
        {
            let (key, _) = find_class_entry(&tn.scopes, i, elab)?;
            let mut nested: Vec<&str> = tn.scopes[i + 1..]
                .iter()
                .map(|s| s.name.name.as_str())
                .collect();
            nested.push(tn.name.name.as_str());
            return Some((key, tn.scopes[i].type_args.as_slice(), nested));
        }
        // `typedef C#() c0_t;` / `typedef pkg::PC#() p0_t;` (no `#()` on scope links):
        // resolve to the class itself with empty overrides (defaults apply).
        if let Some(key) = find_class_key_for_typename(tn, elab) {
            return Some((key, &[], Vec::new()));
        }
        cur = elab.typedef_types.get(&tn.name.name)?;
    }
    None
}
