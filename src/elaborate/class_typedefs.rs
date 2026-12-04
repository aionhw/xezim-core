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
    if c.items
        .iter()
        .any(|i| matches!(i, ClassItem::Typedef(_) | ClassItem::Class(_)))
    {
        let params = class_const_scope(c, Some(&elab.parameters));
        walk_class_typedefs(c, &prefixes, &params, elab);
    }
    type_trace_tls_refresh("class_scope_alias", &elab.typedefs);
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

/// Recursive worker for [`register_class_scoped_typedef_aliases`]: a
/// class's own typedefs under every prefix, then its NESTED classes under
/// the extended chain (§8.23 `pkg::Outer::Inner::td`).
fn walk_class_typedefs(
    c: &ClassDeclaration,
    prefixes: &[String],
    params: &HashMap<String, Value>,
    elab: &mut ElaboratedModule,
) {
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
                for pfx in prefixes {
                    let key = format!("{}::{}", pfx, td.name.name);
                    let w =
                        class_alias_width(c, item, dt, pfx, params, elab).unwrap_or_else(|| {
                            resolve_type_width(dt, Some(params), Some(&elab.typedefs))
                        });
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
    specialized_class_scope_width_at(name, elab, None, 0)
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

/// `specialized_class_scope_width` after `depth` rewrites of the name, with
/// the arguments read in `scope` first when one is given.
fn specialized_class_scope_width_at(
    name: &crate::ast::types::TypeName,
    elab: &ElaboratedModule,
    scope: Option<&dyn ParamLookup>,
    depth: u32,
) -> Option<u32> {
    // §8.25.1, §6.20.3: a typedef naming a member of a type parameter
    // (`typedef T::m t;`), or a scope that names a class through a type
    // parameter or typedef (`C::t`, `e_t::t`), is sized as the name it
    // stands for, which may be a specialization itself (`Cfg#(8)::m`).
    // The alias applies only where the scoped key is missing, as in
    // `lookup_scoped_type`.
    // When the rewritten name does not size, the forms below still apply.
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
    let cls = elab.classes.get(cls_name)?;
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
            ExprKind::Ident(h) if h.path.len() == 1 && h.path[0].selects.is_empty() => {
                let n = h.path[0].name.name.as_str();
                atom_keyword_width(n).or_else(|| elab.typedefs.get(n).copied())
            }
            _ => None,
        };
        if let Some(w) = w.filter(|w| *w > 0) {
            return Some(w);
        }
    }
    class_scope_typedef_width(cls_name, &overrides, &nested, &name.name.name, elab)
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
    &'a str,
    &'a [Expression],
    Vec<&'a str>,
    HashMap<String, Value>,
)> {
    // The scope link carrying `#(...)` args names the specialized class;
    // without one, a link may be a typedef naming a specialization. The
    // links after it (and the classes the typedef nests into) name classes
    // nested in that specialization (§8.23).
    let (cls_name, type_args, nested): (&str, &[Expression], Vec<&str>) =
        match name.scopes.iter().rposition(|s| !s.type_args.is_empty()) {
            Some(i) => (
                &name.scopes[i].name.name,
                &name.scopes[i].type_args,
                name.scopes[i + 1..]
                    .iter()
                    .map(|s| s.name.name.as_str())
                    .collect(),
            ),
            None => name.scopes.iter().enumerate().rev().find_map(|(i, s)| {
                let (c, a, mut n) = typedef_specialization(&s.name.name, elab)?;
                n.extend(name.scopes[i + 1..].iter().map(|s| s.name.name.as_str()));
                Some((c, a, n))
            })?,
        };
    let cls = elab.classes.get(cls_name)?;
    let overrides = bind_spec_args(cls, type_args, elab, scope);
    Some((cls_name, type_args, nested, overrides))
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
            ExprKind::NamedArg { name: pn, expr } => {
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

/// The value parameters and body constants of `cls` in declaration order:
/// an entry of `bound` as given, any other from its default evaluated
/// under the ones before it (so a body `localparam N = W * 2` follows a
/// bound `W`) and then the design's constants in `design` (a default
/// `W = PX + 2` that names a module localparam, §6.20.2).
fn class_default_values(
    cls: &ElaboratedClass,
    bound: &HashMap<String, Value>,
    design: &HashMap<String, Value>,
) -> HashMap<String, Value> {
    let mut params: HashMap<String, Value> = bound.clone();
    for (pn, init) in &cls.param_defaults {
        if bound.contains_key(pn) {
            continue;
        }
        if let Some(init) = init {
            let v = eval_const_expr_val_env(
                init,
                &ParamEnv::Overlay {
                    base: design,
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
    let mut params = class_default_values(cls, bound, &elab.parameters);
    for n in nested {
        // A nested class another class also nests goes by its qualified
        // spelling; a reference may already carry it.
        let qualified = format!("{cur}::{n}");
        let (key, sub) = [qualified.as_str(), n]
            .into_iter()
            .find_map(|k| {
                let c = elab.classes.get(k)?;
                // `enclosing` is linked late in elaboration; before that a
                // class of this name with no enclosing class recorded is it.
                (k.contains("::") || c.enclosing.as_deref().is_none_or(|e| e == cur))
                    .then_some((k.to_string(), c))
            })?;
        params = class_default_values(sub, &params, &elab.parameters);
        cls = sub;
        cur = key;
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
    let mut cls = elab.classes.get(cls_name)?;
    let mut cur = cls_name.to_string();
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
) -> Option<(&'a str, &'a [Expression], Vec<&'a str>)> {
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
        if !tn.scopes.is_empty() {
            // `C#(args)::Inner`: the link with the args names the class.
            if !type_args.is_empty() {
                return None;
            }
            let i = tn.scopes.iter().rposition(|s| !s.type_args.is_empty())?;
            let link = &tn.scopes[i];
            if !elab.classes.contains_key(&link.name.name) {
                return None;
            }
            let mut nested: Vec<&str> = tn.scopes[i + 1..]
                .iter()
                .map(|s| s.name.name.as_str())
                .collect();
            nested.push(tn.name.name.as_str());
            return Some((link.name.name.as_str(), link.type_args.as_slice(), nested));
        }
        if !type_args.is_empty() {
            return elab
                .classes
                .contains_key(&tn.name.name)
                .then_some((tn.name.name.as_str(), type_args.as_slice(), Vec::new()));
        }
        cur = elab.typedef_types.get(&tn.name.name)?;
    }
    None
}
