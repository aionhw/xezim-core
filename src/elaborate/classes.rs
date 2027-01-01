use super::*;

/// Run `f` with the current thread-local typedef table, if one has been
/// installed. `elaborate_class` takes no typedef parameter and has eight
/// call sites; this reads the snapshot the typedef registration already
/// maintains rather than threading a table through all of them.
pub(super) fn typedefs_snapshot<R>(f: impl FnOnce(Option<&HashMap<String, u32>>) -> R) -> R {
    TYPEDEFS_TLS.with(|cell| f(cell.borrow().as_ref()))
}

/// §18.5.1: fill an `extern constraint name;` prototype with the body parsed
/// from an out-of-class `constraint Class::name { ... }` definition. Without
/// this the prototype stays empty and its constraints never reach the solver.
pub(super) fn install_ooc_constraint_body(
    elab: &mut ElaboratedModule,
    class_name: &str,
    constraint_name: &str,
    items: &[crate::ast::decl::ConstraintItem],
) {
    if items.is_empty() {
        return;
    }
    if let Some(cd) = elab
        .classes
        .get_mut(class_name)
        .map(std::sync::Arc::make_mut)
    {
        if let Some(existing) = std::sync::Arc::make_mut(&mut cd.constraints).get_mut(constraint_name) {
            let existing = std::sync::Arc::make_mut(existing);
            existing.items = items.to_vec();
            existing.has_body = true;
        }
    }
}

pub fn elaborate_class(c: &ClassDeclaration) -> ElaboratedClass {
    elaborate_class_with_params(c, None)
}

/// §8.23 / §8.25.1: a class's constant declarations — header value
/// parameters, then body `localparam`/`parameter`s, in declaration order —
/// kept so a `C#(args)::N` reference outside the class can evaluate `N` for
/// that specialization.
pub(super) struct ClassConstDecl {
    /// Header parameter names (type and value) in order, for positional
    /// `#(...)` arguments.
    header_order: Vec<String>,
    /// Every value constant with its default initializer.
    values: Vec<(String, Option<Expression>)>,
    /// §6.12: the constants declared with a real type, and which one.
    real_kinds: HashMap<String, RealType>,
    /// The base class (§8.13): its constants are visible through this
    /// class's scope too.
    extends: Option<String>,
    /// §8.25: the arguments the `extends Base#(...)` clause passes to the
    /// base, positional, evaluated in THIS class's parameter environment
    /// (`extends Base#(Q + 1)` reads the derived `Q`).
    extends_args: Vec<(Option<String>, Option<Expression>)>,
    /// §6.18, §20.6.2: the class's typedefs as written, so
    /// `$bits(C#(args)::td)` in a constant expression can size `td` under
    /// that specialization's constants.
    typedefs: HashMap<String, DataType>,
    /// The typedefs declared with unpacked dimensions.
    typedef_unpacked: HashSet<String>,
    /// The type parameters (a typedef naming one is not sized here).
    type_params: Vec<String>,
}

impl ClassTypedefScope for ClassConstDecl {
    fn typedef_exact(&self, key: &str) -> Option<(&str, &DataType)> {
        self.typedefs.get_key_value(key).map(|(k, t)| (k.as_str(), t))
    }
    fn typedef_entries(&self) -> Vec<(&str, &DataType)> {
        self.typedefs.iter().map(|(k, t)| (k.as_str(), t)).collect()
    }
    fn typedef_has_unpacked(&self, key: &str) -> bool {
        self.typedef_unpacked.contains(key)
    }
    fn is_type_param(&self, name: &str) -> bool {
        self.type_params.iter().any(|t| t == name)
    }
}

fn class_const_decl(c: &ClassDeclaration) -> ClassConstDecl {
    let mut header_order = Vec::new();
    let mut values = Vec::new();
    let mut real_kinds = HashMap::default();
    let mut typedefs = HashMap::default();
    let mut typedef_unpacked = HashSet::default();
    let mut type_params = Vec::new();
    for p in &c.params {
        match &p.kind {
            ParameterKind::Data {
                data_type,
                assignments,
            } => {
                for a in assignments {
                    header_order.push(a.name.name.clone());
                    values.push((a.name.name.clone(), a.init.clone()));
                    if let Some(kind) = class_const_real_kind(data_type, &a.dimensions) {
                        real_kinds.insert(a.name.name.clone(), kind);
                    }
                }
            }
            ParameterKind::Type { assignments } => {
                header_order.extend(assignments.iter().map(|a| a.name.name.clone()));
                type_params.extend(assignments.iter().map(|a| a.name.name.clone()));
            }
        }
    }
    for item in &c.items {
        if let ClassItem::Typedef(td) = item
            && !forward_nested_class_typedef(c, td)
        {
            typedefs.insert(td.name.name.clone(), td.data_type.clone());
            if !td.dimensions.is_empty() {
                typedef_unpacked.insert(td.name.name.clone());
            }
        }
    }
    for item in &c.items {
        if let ClassItem::Parameter(pd) = item {
            if let ParameterKind::Data {
                data_type,
                assignments,
            } = &pd.kind
            {
                for a in assignments {
                    values.push((a.name.name.clone(), a.init.clone()));
                    if let Some(kind) = class_const_real_kind(data_type, &a.dimensions) {
                        real_kinds.insert(a.name.name.clone(), kind);
                    }
                }
            }
        }
    }
    ClassConstDecl {
        header_order,
        values,
        real_kinds,
        extends: c.extends.as_ref().map(|e| e.name.name.clone()),
        extends_args: c
            .extends
            .as_ref()
            .map(|e| {
                e.args
                    .iter()
                    .map(|a| match a {
                        ParamValue::Expr(x) => (None, Some(x.clone())),
                        ParamValue::Type(_) => (None, None),
                    })
                    .collect()
            })
            .unwrap_or_default(),
        typedefs,
        typedef_unpacked,
        type_params,
    }
}

/// §20.6.2, §8.25: `$bits(C#(args)::td)` in a constant expression: the
/// typedef `td` of class `C` sized under the constants of that
/// specialization (the arguments read in `params`). The evaluator's typedef
/// table holds the default specialization's `C::td` only. None when `base`
/// is no specialization of a registered class or the typedef cannot be
/// written out.
pub(super) fn class_spec_typedef_bits<P: ParamLookup>(
    base: &Expression,
    leaf: &str,
    params: Option<&P>,
) -> Option<i64> {
    let ExprKind::Specialization(bx_specialization) = &base.kind
    else {
        return None;
    };let (inner, type_args_text) = (&bx_specialization.base, &bx_specialization.type_args_text);
    let cls = match &inner.kind {
        ExprKind::Ident(bx_ident) if (&**bx_ident).path.iter().all(|s| s.selects.is_empty()) => { let h = &**bx_ident;
            h.path.last()?.name.name.as_str()
        }
        ExprKind::MemberAccess(bx_member_access) => { let member = &bx_member_access.member; member.name.as_str() },
        _ => return None,
    };
    let decl = CLASS_CONST_DECLS_TLS.with(|m| m.borrow().get(cls).cloned())?;
    let args = parse_spec_args(type_args_text);
    let mut env: HashMap<String, Value> = params
        .map(|p| p.to_hashmap().into_owned())
        .unwrap_or_default();
    let mut consts = Vec::new();
    class_spec_consts(cls, &args, &env, 0, &mut consts)?;
    env.extend(consts);
    let dt = match specialize_class_typedef(&*decl, leaf, &env) {
        Some(d) => d,
        None => class_typedef_target(&*decl, leaf).map(|(_, t)| t.clone())?,
    };
    let dt = if let DataType::TypeReference {
        name,
        dimensions,
        ..
    } = &dt
        && !name.has_scope()
        && decl.is_type_param(&name.name.name)
    {
        let raw_pieces = split_spec_arg_texts(type_args_text);
        let bound_text = raw_pieces
            .iter()
            .enumerate()
            .find_map(|(idx, piece)| {
                let t = piece.trim();
                if let Some(rest) = t.strip_prefix('.') {
                    let rest = rest.trim_start();
                    let (pn, body) = rest.find('(').map(|i| (rest[..i].trim(), rest[i + 1..].trim_end()))?;
                    (pn == name.name.name).then(|| body.strip_suffix(')').unwrap_or(body).trim())
                } else {
                    decl.header_order
                        .get(idx)
                        .is_some_and(|p| p == &name.name.name)
                        .then_some(t)
                }
            })
            .unwrap_or("");
        if let Some(mut bound_dt) = (!bound_text.is_empty())
            .then(|| crate::parse_override_type(bound_text))
            .flatten()
        {
            if !dimensions.is_empty() {
                match &mut bound_dt {
                    DataType::IntegerVector { dimensions: d, .. }
                    | DataType::Implicit { dimensions: d, .. }
                    | DataType::TypeReference { dimensions: d, .. } => {
                        d.extend(dimensions.iter().cloned());
                    }
                    _ => {}
                }
            }
            bound_dt
        } else {
            dt
        }
    } else {
        dt
    };
    let w = typedefs_snapshot(|td| resolve_type_width_env(&dt, Some(&env), td));
    (w > 0).then_some(i64::from(w))
}

/// §6.12, §6.20.2: the real type a scalar class constant is declared with.
/// Only a type spelled without a typedef counts: a class constant is
/// evaluated wherever it is referenced, so a typedef name would resolve in
/// that scope rather than the class's.
fn class_const_real_kind(dt: &DataType, dims: &[UnpackedDimension]) -> Option<RealType> {
    match dt {
        DataType::Real { kind, .. } if dims.is_empty() => Some(*kind),
        _ => None,
    }
}

/// §8.13 / §8.23: the constants a class inherits — each ancestor's
/// registered `anc::N` value, nearest ancestor first, for the names the
/// class does not declare itself.
fn inherited_class_consts(
    c: &ClassDeclaration,
    params: &HashMap<String, Value>,
) -> Vec<(String, Value)> {
    let own: HashSet<String> = class_const_decl(c)
        .values
        .into_iter()
        .map(|v| v.0)
        .collect();
    let mut out: Vec<(String, Value)> = Vec::new();
    let mut cur = c.extends.as_ref().map(|e| e.name.name.clone());
    let mut guard = 0;
    while let Some(anc) = cur {
        guard += 1;
        if guard > 64 {
            break;
        }
        let Some(decl) = CLASS_CONST_DECLS_TLS.with(|m| m.borrow().get(&anc).cloned()) else {
            break;
        };
        for (n, _) in &decl.values {
            if own.contains(n) || out.iter().any(|(o, _)| o == n) {
                continue;
            }
            if let Some(v) = params
                .get(&format!("{}::{}", anc, n))
                .cloned()
                .or_else(|| param_fallback_get(&format!("{}::{}", anc, n)))
            {
                out.push((n.clone(), v));
            }
        }
        cur = decl.extends.clone();
    }
    // §8.26.5: an interface class inherits the constants of every interface
    // class it extends BEYOND the first (the extra ones folded into
    // `implements`), as well as any it implements directly.
    let mut extra: Vec<(String, Vec<(Option<String>, Option<Expression>)>)> = c
        .implements
        .iter()
        .map(|i| {
            let args = c
                .implements_args
                .iter()
                .find(|(n, _)| n == &i.name)
                .map(|(_, pvs)| {
                    pvs.iter()
                        .map(|a| match a {
                            ParamValue::Expr(x) => (None, Some(x.clone())),
                            ParamValue::Type(_) => (None, None),
                        })
                        .collect()
                })
                .unwrap_or_default();
            (i.name.clone(), args)
        })
        .collect();
    let mut eguard = 0;
    while let Some((iname, imp_args)) = extra.pop() {
        eguard += 1;
        if eguard > 64 {
            break;
        }
        let Some(decl) = CLASS_CONST_DECLS_TLS.with(|m| m.borrow().get(&iname).cloned()) else {
            continue;
        };
        if !imp_args.is_empty() {
            let mut spec_consts = Vec::new();
            let env_ref = &params;
            if class_spec_consts(&iname, &imp_args, env_ref, 0, &mut spec_consts).is_some() {
                for (n, v) in spec_consts {
                    if !own.contains(&n) && !out.iter().any(|(o, _)| o == &n) {
                        out.push((n, v));
                    }
                }
            }
        } else {
            for (n, _) in &decl.values {
                if own.contains(n) || out.iter().any(|(o, _)| o == n) {
                    continue;
                }
                if let Some(v) = params
                    .get(&format!("{}::{}", iname, n))
                    .cloned()
                    .or_else(|| param_fallback_get(&format!("{}::{}", iname, n)))
                {
                    out.push((n.clone(), v));
                }
            }
        }
        // Follow the extra interface's own single-base extends chain too
        // (its multi-`extends` extra bases are folded into its `implements`,
        // which the ClassConstDecl does not carry, so transitively-rest them
        // here — the direct single-extends path is what consts need).
        if let Some(e) = &decl.extends {
            extra.push((e.clone(), decl.extends_args.clone()));
        }
    }
    out
}

/// §8.23: register a class's constants so a dimension or parameter outside
/// the class can name them through the class scope (`cls::N`,
/// `pkg::cls::N`, `Outer::Inner::N`). Each is stored in `elab.parameters`
/// under every scoped spelling; const-eval resolves a `::` chain against
/// those keys. A class with value parameters registers only its
/// declarations: its constants depend on the specialization, so
/// `C#(args)::N` evaluates them on demand (`class_spec_const`). Without
/// this, `rand logic [7:0] a[2 * model_c::BEATS]` elaborated to ZERO
/// elements (#316).
pub(super) fn register_class_consts(
    c: &ClassDeclaration,
    prefixes: &[String],
    elab: &mut ElaboratedModule,
) {
    for item in &c.items {
        if let ClassItem::Class(sub) = item {
            let mut nested: Vec<String> = prefixes
                .iter()
                .map(|p| format!("{}::{}", p, sub.name.name))
                .collect();
            nested.push(sub.name.name.clone());
            register_class_consts(sub, &nested, elab);
        }
    }
    let decl = class_const_decl(c);
    // §6.20.1 / §11.9 (issue #2029 #1): a class value localparam/parameter
    // initialized with a tagged-union value is not a legal constant; the
    // reference rejects it instead of folding the constructor to 0.
    if let Some(name) = class_const_init_tagged(c) {
        record_class_const_error(&format!(
            "Parameter value must be constant: class localparam '{}' is initialized with a tagged union value, which cannot be a parameter (IEEE 1800-2023 §6.20)",
            name
        ));
    }
    // §8.13: a base class's constants are reachable through the derived
    // class's scope (`der_c::B`); §8.26.5: so are every extended/implemented
    // interface class's.
    let has_ancestors = c.extends.is_some() || !c.implements.is_empty();
    if has_ancestors {
        for (n, v) in inherited_class_consts(c, &elab.parameters) {
            for pfx in prefixes {
                elab.set_param(line!(), format!("{}::{}", pfx, n), v.clone());
            }
        }
    }
    if !class_binds_values(c) {
        if has_ancestors || !decl.typedefs.is_empty() || !decl.type_params.is_empty() {
            CLASS_CONST_DECLS_TLS.with(|m| {
                m.borrow_mut().insert(c.name.name.clone(), Rc::new(decl));
            });
        }
        return;
    }
    if !class_has_value_params(c) {
        let consts = class_const_scope(c, Some(&elab.parameters));
        for (name, _) in &decl.values {
            let Some(v) = consts.get(name) else {
                continue;
            };
            for pfx in prefixes {
                elab.set_param(line!(), format!("{}::{}", pfx, name), v.clone());
            }
        }
        // #2852: a class-scope packed parameter read through the class scope
        // (`C::CP[1]`, `C::CLP[1].f`) resolves to the qualified key `C::CP`,
        // where the declared-packed read path looks up the element geometry,
        // the declared type, and the element field layout — the same three a
        // package parameter gets under `pkg::name`. Registered only as a
        // constant value, the whole-vector read (`C::CP`) was already right
        // while an element select degraded to a bit-select and a member
        // select read 0. A value-parameterized class is skipped: its
        // constants belong to the specialization (`class_spec_const`).
        for item in &c.items {
            if let ClassItem::Parameter(pd) = item
                && let ParameterKind::Data {
                    data_type,
                    assignments,
                } = &pd.kind
            {
                for a in assignments {
                    for pfx in prefixes {
                        register_scope_packed_elem(elab, pfx, &a.name.name, data_type);
                    }
                }
            }
        }
    }
    CLASS_CONST_DECLS_TLS.with(|m| {
        m.borrow_mut().insert(c.name.name.clone(), Rc::new(decl));
    });
}

/// Register the constants of every `$unit` and package class before any
/// declaration is sized. Two passes: one class's constant may be defined
/// through another's (`localparam N = other_c::M`), and `defs` iterates in
/// hash order.
pub(super) fn hoist_class_consts(defs: &HashMap<String, Definition>, elab: &mut ElaboratedModule) {
    for _pass in 0..2 {
        for def in defs.values() {
            match def {
                Definition::Class(c) => {
                    register_class_consts(c, &[c.name.name.clone()], elab);
                }
                Definition::Package(p) => {
                    let has_class = p.items.iter().any(|i| {
                        matches!(i, PackageItem::Class(c) if class_binds_values(c)
                            || c.extends.is_some()
                            || c.items.iter().any(|ci| matches!(ci, ClassItem::Class(_))))
                    });
                    if !has_class {
                        continue;
                    }
                    let ov = overlay_pkg_params(p, elab);
                    for item in &p.items {
                        if let PackageItem::Class(c) = item {
                            let prefixes = [
                                format!("{}::{}", p.name.name, c.name.name),
                                c.name.name.clone(),
                            ];
                            register_class_consts(c, &prefixes, elab);
                        }
                    }
                    restore_overlay(elab, ov);
                }
                _ => {}
            }
        }
    }
}

/// §8.25.1: split a specialization's `#(...)` text (tokens joined by
/// spaces) into its arguments: `(Some(name), expr)` for `.name(expr)`,
/// `(None, expr)` for a positional one. A type argument does not parse as an
/// expression and yields `None` (its position still counts).
pub(super) fn split_spec_arg_texts(text: &str) -> Vec<String> {
    let mut pieces: Vec<String> = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for ch in text.chars() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                pieces.push(std::mem::take(&mut cur));
                continue;
            }
            _ => {}
        }
        cur.push(ch);
    }
    if !cur.trim().is_empty() || !pieces.is_empty() {
        pieces.push(cur);
    }
    pieces
}

pub(super) fn parse_spec_args(text: &str) -> Vec<(Option<String>, Option<Expression>)> {
    let pieces = split_spec_arg_texts(text);
    pieces
        .into_iter()
        .map(|piece| {
            let t = piece.trim();
            if let Some(rest) = t.strip_prefix('.') {
                let rest = rest.trim_start();
                let (name, body) = match rest.find('(') {
                    Some(i) => (rest[..i].trim(), rest[i + 1..].trim_end()),
                    None => (rest.trim(), ""),
                };
                let body = body.strip_suffix(')').unwrap_or(body).trim();
                let e = (!body.is_empty())
                    .then(|| crate::parse_override_value(body))
                    .flatten();
                (Some(name.to_string()), e)
            } else {
                (None, crate::parse_override_value(t))
            }
        })
        .collect()
}

/// §8.25.1: constant `member` of the specialization `cls#(text)`: the header
/// parameters take the arguments (evaluated in the referencing scope), the
/// rest their defaults, and the body constants follow from them.
fn class_spec_const<P: ParamLookup>(
    cls: &str,
    args: &[(Option<String>, Option<Expression>)],
    member: &str,
    params: &P,
) -> Option<Value> {
    let mut consts = Vec::new();
    class_spec_consts(cls, args, params, 0, &mut consts)?;
    consts
        .into_iter()
        .rev()
        .find(|(n, _)| n == member)
        .map(|(_, v)| v)
}

/// §8.25 / §8.13: every constant of the specialization `cls#(args)`, the
/// base chain's first (nearest ancestor last), each evaluated in its own
/// class's environment. The derived class's header parameters are bound
/// from `args`; the base's from the `extends Base#(...)` arguments, which
/// read the derived environment (`extends A#(Q + 1)`). A body constant
/// that names an inherited one (`LPB = Q + LPA`) sees the base's value for
/// THIS specialization, not the base's default.
///
/// Returns `None`, with `out` unchanged, when no class `cls` is registered, or
/// past 64 levels of `extends`. A base that answers `None` only adds nothing:
/// the derived class's own constants are still returned. The constants are laid
/// over `params`, which is never copied: it can hold every parameter of a
/// design, and `Cfg.XLEN` of a structure parameter is tried here as a class
/// constant too.
pub(super) fn class_spec_consts(
    cls: &str,
    args: &[(Option<String>, Option<Expression>)],
    params: &dyn ParamLookup,
    depth: usize,
    out: &mut Vec<(String, Value)>,
) -> Option<()> {
    if depth > 64 {
        return None;
    }
    let decl = CLASS_CONST_DECLS_TLS.with(|m| m.borrow().get(cls).cloned())?;
    let mut overrides: HashMap<String, Value> = HashMap::default();
    for (i, (name, e)) in args.iter().enumerate() {
        let Some(e) = e else {
            continue;
        };
        let pname = match name {
            Some(n) => n.clone(),
            None => match decl.header_order.get(i) {
                Some(n) => n.clone(),
                None => continue,
            },
        };
        overrides.insert(pname, eval_const_expr_val_env(e, &params));
    }
    // Header parameters first: the base's arguments may read them.
    let mut bound: HashMap<String, Value> = HashMap::default();
    let mut own: Vec<(String, Value)> = Vec::new();
    let header_count = decl
        .values
        .iter()
        .take_while(|(n, _)| decl.header_order.contains(n))
        .count();
    let conform = |n: &str, v: Value| match decl.real_kinds.get(n) {
        Some(&kind) => conform_to_real_kind(&v, kind),
        None => v,
    };
    for (n, init) in &decl.values[..header_count] {
        let v = match (overrides.remove(n), init) {
            (Some(v), _) => v,
            (None, Some(init)) => eval_const_expr_val_env(
                init,
                &StackedParamEnv {
                    base: params,
                    top: &bound,
                },
            ),
            (None, None) => continue,
        };
        let v = conform(n, v);
        bound.insert(n.clone(), v.clone());
        own.push((n.clone(), v));
    }
    if let Some(base) = &decl.extends {
        let mut inherited = Vec::new();
        let derived = StackedParamEnv {
            base: params,
            top: &bound,
        };
        if class_spec_consts(
            base,
            &decl.extends_args,
            &derived,
            depth + 1,
            &mut inherited,
        )
        .is_some()
        {
            bound.extend(inherited.iter().cloned());
            out.extend(inherited);
        }
    }
    for (n, init) in &decl.values[header_count..] {
        let v = match (overrides.remove(n), init) {
            (Some(v), _) => v,
            (None, Some(init)) => eval_const_expr_val_env(
                init,
                &StackedParamEnv {
                    base: params,
                    top: &bound,
                },
            ),
            (None, None) => continue,
        };
        let v = conform(n, v);
        bound.insert(n.clone(), v.clone());
        own.push((n.clone(), v));
    }
    out.extend(own);
    Some(())
}

/// §8.23 / §8.25.1: the value of a class-scoped constant reference
/// `base::member` — `C::N`, `pkg::C::N`, `Outer::Inner::N` or `C#(args)::N`
/// — or `None` when `base` names no registered class scope.
pub(super) fn class_scoped_const<P: ParamLookup>(
    base: &Expression,
    member: &str,
    params: &P,
) -> Option<Value> {
    fn walk<'a>(e: &'a Expression, segs: &mut Vec<&'a str>) -> bool {
        match &e.kind {
            ExprKind::Ident(bx_ident1) if (&**bx_ident1).path.iter().all(|s| s.selects.is_empty()) => { let h = &**bx_ident1;
                segs.extend(h.path.iter().map(|s| s.name.name.as_str()));
                true
            }
            ExprKind::MemberAccess(bx_member_access1) => {let (expr, member) = (&bx_member_access1.expr, &bx_member_access1.member);
                walk(expr, segs) && {
                    segs.push(member.name.as_str());
                    true
                }
            }
            _ => false,
        }
    }
    let mut segs: Vec<&str> = Vec::new();
    if let ExprKind::Specialization(bx_specialization1) = &base.kind
    {let (inner, type_args_text) = (&bx_specialization1.base, &bx_specialization1.type_args_text);
        if !walk(inner, &mut segs) {
            return None;
        }
        let args = parse_spec_args(type_args_text);
        return class_spec_const(segs.last()?, &args, member, params);
    }
    if !walk(base, &mut segs) || segs.is_empty() {
        return None;
    }
    let lookup = |k: &str| params.get(k).cloned().or_else(|| param_fallback_get(k));
    lookup(&format!("{}::{}", segs.join("::"), member))
        .or_else(|| {
            (segs.len() >= 2)
                .then(|| lookup(&format!("{}::{}", segs[segs.len() - 1], member)))
                .flatten()
        })
        .or_else(|| class_spec_const(segs.last()?, &[], member, params))
}

/// §8.23: `[cls::N]` — like `[N]` — parses as an associative dimension
/// keyed by a "type" named `cls::N` (the parser cannot tell a type from a
/// constant). The constant's value when the scoped name is a registered
/// class-scoped (or package) constant rather than a typedef.
fn scoped_type_name_const(name: &TypeName, params: &dyn ParamLookup) -> Option<Value> {
    if name.scopes.is_empty() {
        return None;
    }
    let mut chain: Vec<&str> = name.scopes.iter().map(|s| s.name.name.as_str()).collect();
    chain.push(name.name.name.as_str());
    let joined = chain.join("::");
    let leaf2 = chain[chain.len() - 2..].join("::");
    if typedefs_snapshot(|td| td.is_some_and(|t| t.contains_key(&joined) || t.contains_key(&leaf2)))
    {
        return None;
    }
    let last = name.scopes.last()?;
    if !last.type_args.is_empty() || name.scopes.iter().any(|s| !s.type_args.is_empty()) {
        let args: Vec<(Option<String>, Option<Expression>)> = last
            .type_args
            .iter()
            .map(|e| match &e.kind {
                ExprKind::NamedArg(bx_named_arg) => {let (name, expr) = (&bx_named_arg.name, &bx_named_arg.expr);
                    (Some(name.name.clone()), expr.as_deref().cloned())
                }
                _ => (None, Some(e.clone())),
            })
            .collect();
        return class_spec_const(&last.name.name, &args, &name.name.name, &params);
    }
    let lookup = |k: &str| params.get(k).cloned().or_else(|| param_fallback_get(k));
    lookup(&joined)
        .or_else(|| lookup(&leaf2))
        // `C#()::N` keeps no args on its scope link: the default
        // specialization of a class with value parameters.
        .or_else(|| class_spec_const(&last.name.name, &[], &name.name.name, &params))
}

/// Rewrite an associative-looking `[cls::N]` dimension (see
/// [`scoped_type_name_const`]) to the fixed size it names; `None` when the
/// dimension has another shape or the name is no such constant.
pub(super) fn scoped_const_dim(
    d: &UnpackedDimension,
    params: &dyn ParamLookup,
) -> Option<UnpackedDimension> {
    let UnpackedDimension::Associative {
        data_type: Some(dt),
        span,
    } = d
    else {
        return None;
    };
    let DataType::TypeReference {
        name, dimensions, ..
    } = dt.as_ref()
    else {
        return None;
    };
    if !dimensions.is_empty() {
        return None;
    }
    let n = scoped_type_name_const(name, params)?.to_i64()?;
    Some(UnpackedDimension::Expression {
        expr: Box::new(int_literal(n, *span)),
        span: *span,
    })
}

/// A decimal integer literal expression for a folded constant.
pub(super) fn int_literal(n: i64, span: Span) -> Expression {
    Expression::new(
        ExprKind::Number(Box::new(NumberLiteral::Integer {
            size: None,
            signed: true,
            base: NumberBase::Decimal,
            value: n.to_string(),
            cached_val: Default::default(),
        })),
        span,
    )
}

/// Fold `PackedDimension::Range` bounds to integer literals where `pred`
/// accepts the range and the bounds require `params` to evaluate (so ranges
/// that are already plain literals are untouched). Used for package typedefs
/// (whose imported parameters are not in the importer's bare parameter map)
/// and for class properties/typedefs sized by enclosing or localparam constants
/// rather than overridable class header parameters.
pub(super) fn fold_packed_dims_with(
    dt: &DataType,
    params: &HashMap<String, Value>,
    pred: &dyn Fn(&Expression, &Expression) -> bool,
) -> Option<DataType> {
    let lit = |n: i64, span: Span| Box::new(int_literal(n, span));
    let fold_dims = |dims: &[PackedDimension]| -> Option<Vec<PackedDimension>> {
        let mut out: Option<Vec<PackedDimension>> = None;
        for (i, d) in dims.iter().enumerate() {
            if let PackedDimension::Range { left, right, span } = d
                && pred(left, right)
                // §23.10. Evaluation without a table can see a parent's
                // snapshot. Only literal bounds are independent of scope.
                && !(matches!(left.kind, ExprKind::Number(_))
                    && matches!(right.kind, ExprKind::Number(_)))
                && let (Some(l), Some(r)) = (
                    const_eval_i64_with_params(left, Some(params)),
                    const_eval_i64_with_params(right, Some(params)),
                )
            {
                out.get_or_insert_with(|| dims.to_vec())[i] = PackedDimension::Range {
                    left: lit(l, left.span),
                    right: lit(r, right.span),
                    span: *span,
                };
            }
        }
        out
    };
    match dt {
        DataType::IntegerVector {
            kind,
            signing,
            dimensions,
            span,
        } => fold_dims(dimensions).map(|dimensions| DataType::IntegerVector {
            kind: *kind,
            signing: *signing,
            dimensions,
            span: *span,
        }),
        DataType::Implicit {
            signing,
            dimensions,
            span,
        } => fold_dims(dimensions).map(|dimensions| DataType::Implicit {
            signing: *signing,
            dimensions,
            span: *span,
        }),
        DataType::TypeReference { dimensions, .. } => fold_dims(dimensions).map(|dims| {
            let mut copy = dt.clone();
            if let DataType::TypeReference { dimensions, .. } = &mut copy {
                *dimensions = dims;
            }
            copy
        }),
        DataType::Struct(su) => {
            let mut out = fold_dims(&su.dimensions).map(|dims| {
                let mut s = su.clone();
                s.dimensions = dims;
                s
            });
            for (mi, m) in su.members.iter().enumerate() {
                if let Some(inner) = fold_packed_dims_with(&m.data_type, params, pred) {
                    out.get_or_insert_with(|| su.clone()).members[mi].data_type = inner;
                }
            }
            out.map(DataType::Struct)
        }
        DataType::Enum(et) => {
            let mut out = fold_dims(&et.dimensions).map(|dims| {
                let mut e = et.clone();
                e.dimensions = dims;
                e
            });
            if let Some(base) = &et.base_type
                && let Some(inner) = fold_packed_dims_with(base, params, pred)
            {
                out.get_or_insert_with(|| et.clone()).base_type = Some(Box::new(inner));
            }
            out.map(DataType::Enum)
        }
        _ => None,
    }
}

pub(super) fn fold_unpacked_dims(
    dims: &[UnpackedDimension],
    params: &HashMap<String, Value>,
    typedef_types: &HashMap<String, DataType>,
) -> Vec<UnpackedDimension> {
    let lit = |n: i64, span: Span| Box::new(int_literal(n, span));
    normalize_unpacked_dims(dims, params, typedef_types)
        .into_iter()
        .map(|d| match d {
            UnpackedDimension::Expression { expr, span }
                if const_eval_i64_with_params(&expr, None).is_none() =>
            {
                match const_eval_i64_with_params(&expr, Some(params)) {
                    Some(n) => UnpackedDimension::Expression {
                        expr: lit(n, expr.span),
                        span,
                    },
                    None => UnpackedDimension::Expression { expr, span },
                }
            }
            UnpackedDimension::Range { left, right, span }
                if const_eval_i64_with_params(&left, None).is_none()
                    || const_eval_i64_with_params(&right, None).is_none() =>
            {
                match (
                    const_eval_i64_with_params(&left, Some(params)),
                    const_eval_i64_with_params(&right, Some(params)),
                ) {
                    (Some(l), Some(r)) => UnpackedDimension::Range {
                        left: lit(l, left.span),
                        right: lit(r, right.span),
                        span,
                    },
                    _ => UnpackedDimension::Range { left, right, span },
                }
            }
            other => other,
        })
        .collect()
}

/// §7.4.2 / §8.23: an unpacked STRUCT member `m[N]` / `m[cls::N]` parses
/// with an associative dimension keyed by a "type" `N` (see
/// `normalize_unpacked_dims`); a struct type records it so, and every later
/// reader took the member for an associative array — `$size` read 0 and the
/// width came out one element. Size such dimensions where the typedef is
/// recorded. `None` when nothing changes.
pub(super) fn size_struct_member_dims(
    dt: &DataType,
    params: &HashMap<String, Value>,
    typedef_types: &HashMap<String, DataType>,
    class_scope: bool,
) -> Option<DataType> {
    let DataType::Struct(su) = dt else {
        return None;
    };
    let lit = |n: i64, span: Span| Box::new(int_literal(n, span));
    // One dimension folded to literals when it needs `params` to size.
    let fold = |d: &UnpackedDimension| -> Option<UnpackedDimension> {
        match d {
            // Outside a class only a SCOPED name (`cls::N`, `pkg::N`) is
            // folded: it is one constant design-wide, while a bare module
            // parameter may differ per instance and is sized where used.
            UnpackedDimension::Associative {
                data_type: Some(dt),
                ..
            } if class_scope
                || matches!(dt.as_ref(), DataType::TypeReference { name, .. }
                    if !name.scopes.is_empty()) =>
            {
                match normalize_unpacked_dims(std::slice::from_ref(d), params, typedef_types)
                    .pop()?
                {
                    UnpackedDimension::Expression { expr, span } => {
                        let n = const_eval_i64_with_params(&expr, Some(params))?;
                        Some(UnpackedDimension::Expression {
                            expr: lit(n, expr.span),
                            span,
                        })
                    }
                    _ => None,
                }
            }
            UnpackedDimension::Expression { expr, span }
                if class_scope && const_eval_i64_with_params(expr, None).is_none() =>
            {
                let n = const_eval_i64_with_params(expr, Some(params))?;
                Some(UnpackedDimension::Expression {
                    expr: lit(n, expr.span),
                    span: *span,
                })
            }
            UnpackedDimension::Range { left, right, span }
                if class_scope
                    && (const_eval_i64_with_params(left, None).is_none()
                        || const_eval_i64_with_params(right, None).is_none()) =>
            {
                let l = const_eval_i64_with_params(left, Some(params))?;
                let r = const_eval_i64_with_params(right, Some(params))?;
                Some(UnpackedDimension::Range {
                    left: lit(l, left.span),
                    right: lit(r, right.span),
                    span: *span,
                })
            }
            _ => None,
        }
    };
    let mut out: Option<StructUnionType> = None;
    for (mi, m) in su.members.iter().enumerate() {
        if let Some(inner) =
            size_struct_member_dims(&m.data_type, params, typedef_types, class_scope)
        {
            out.get_or_insert_with(|| su.clone()).members[mi].data_type = inner;
        }
        for (di, d) in m.declarators.iter().enumerate() {
            for (k, dim) in d.dimensions.iter().enumerate() {
                if let Some(f) = fold(dim) {
                    out.get_or_insert_with(|| su.clone()).members[mi].declarators[di].dimensions
                        [k] = f;
                }
            }
        }
    }
    out.map(DataType::Struct)
}

/// Collect the constant bindings visible to a class's own declarations:
/// the enclosing scope's parameters (module / package / `$unit`) overlaid
/// with the class's own value parameters and body `localparam`s, each
/// evaluated in declaration order so a later default may reference an
/// earlier one (§6.20.2).
///
/// Without this, `class box #(parameter int W = 8); bit [W-1:0] data;` sized
/// `data` with NO parameters in scope: `const_eval_i64_with_params` returned
/// `None` for `W-1`, `resolve_type_width` silently skipped the dimension, and
/// the property came out **1 bit** — truncating every store through
/// `fit_class_prop` and reporting `$bits() == 1`. The same held for any
/// module/package/`$unit` parameter used in a class property's packed range.
/// Keep only directly mentioned outer bindings when all dimensions/defaults
/// are self-contained. §6.20/§8.13: inheritance, calls and named types can
/// read hidden declarations and deliberately retain the complete environment.
pub(super) fn class_enclosing_scope(
    c: &ClassDeclaration,
    scope_params: Option<&HashMap<String, Value>>,
) -> HashMap<String, Value> {
    let Some(scope) = scope_params else { return HashMap::default() };
    let reads = c.extends.is_none()
        .then(|| crate::unit_subroutine_usage::direct_parameter_reads(c))
        .flatten();
    let Some(reads) = reads else { return scope.clone() };
    scope.iter().filter(|(name, _)| {
        reads.contains(name.as_str())
            || name.split(['.', ':', '[', ']']).any(|part| reads.contains(part))
    }).map(|(name, value)| (name.clone(), value.clone())).collect()
}

thread_local! {
    /// §6.20.1 (issue #2029 #1): the first class-constant legality error
    /// (e.g. a tagged-union initializer) encountered while registering class
    /// constants. Filled speculatively by the hoist/typedef-alias passes;
    /// `elaborate_module_with_defs` rejects after the hoists settle. Mirrors
    /// the `PACKED_WIDTH_ERROR` first-error slot.
    static CLASS_CONST_ERROR: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

pub(super) fn record_class_const_error(msg: &str) {
    CLASS_CONST_ERROR.with(|slot| {
        let mut e = slot.borrow_mut();
        if e.is_none() {
            *e = Some(msg.to_string());
        }
    });
}

pub(super) fn clear_class_const_error() {
    CLASS_CONST_ERROR.with(|slot| slot.take());
}

pub(crate) fn check_class_const_error() -> Result<(), String> {
    CLASS_CONST_ERROR.with(|slot| match slot.take() {
        Some(e) => Err(e),
        None => Ok(()),
    })
}

/// §6.20.1 / §11.9 (issue #2029 #1): return the name of the first class value
/// parameter or body `localparam`/`parameter` whose initializer is a
/// tagged-union value, if any. Such a constant is not legal — a tagged value
/// is materialized only when its type comes from a runtime context — and the
/// reference rejects it with "Parameter value must be constant." instead of
/// folding the constructor to 0.
fn class_const_init_tagged(c: &ClassDeclaration) -> Option<String> {
    let check = |assigns: &[ParamAssignment]| {
        assigns.iter().find_map(|a| {
            a.init
                .as_ref()
                .filter(|init| param_init_is_tagged_value(init))
                .map(|_| a.name.name.clone())
        })
    };
    if let Some(n) = c
        .params
        .iter()
        .filter_map(|p| match &p.kind {
            ParameterKind::Data { assignments, .. } => check(assignments),
            _ => None,
        })
        .next()
    {
        return Some(n);
    }
    c.items.iter().find_map(|item| {
        if let ClassItem::Parameter(pd) = item
            && let ParameterKind::Data { assignments, .. } = &pd.kind
        {
            check(assignments)
        } else {
            None
        }
    })
}

pub(super) fn class_const_scope(
    c: &ClassDeclaration,
    scope_params: Option<&HashMap<String, Value>>,
) -> HashMap<String, Value> {
    let mut params = class_enclosing_scope(c, scope_params);
    // §8.13: inherited constants, overridden below by the class's own.
    // §8.26.5: an interface class also inherits from its extra extended /
    // implemented interface classes.
    if c.extends.is_some() || !c.implements.is_empty() {
        for (n, v) in inherited_class_consts(c, &params) {
            params.insert(n, v);
        }
    }
    // §6.19: members enter the class scope before the initializer
    // of a parameter declared with the enum type or a later localparam.
    fn bind_members(dt: &DataType, params: &mut HashMap<String, Value>) {
        let mut enum_types = Vec::new();
        enums::enums_of_type(dt, &mut enum_types);
        for dt in enum_types {
            let DataType::Enum(et) = dt else { continue };
            let width = et
                .base_type
                .as_ref()
                .map(|base| typedefs_snapshot(|td| resolve_type_width(base, Some(params), td)))
                .unwrap_or(32);
            let members = enums::enum_members_values(et, width, is_type_signed(dt), params);
            params.extend(members.into_iter().map(|(name, _, value)| (name, value)));
        }
    }

    fn bind_param(p: &ParameterDeclaration, params: &mut HashMap<String, Value>) {
        let ParameterKind::Data { data_type, assignments } = &p.kind else { return };
        bind_members(data_type, params);
        for a in assignments {
            // An omitted default leaves the parameter unbound.
            if let Some(init) = &a.init {
                let mut value = eval_const_expr_val(init, params);
                if let Some(real) = class_const_real_kind(data_type, &a.dimensions) {
                    value = conform_to_real_kind(&value, real);
                }
                params.insert(a.name.name.clone(), value);
            }
        }
    }

    for p in &c.params {
        bind_param(p, &mut params);
    }
    for item in &c.items {
        match item {
            ClassItem::Parameter(p) => bind_param(p, &mut params),
            ClassItem::Property(p) => bind_members(&p.data_type, &mut params),
            ClassItem::Typedef(t) => bind_members(&t.data_type, &mut params),
            _ => {}
        }
    }
    params
}

/// Elaborate a class, sizing its declarations against `scope_params` (the
/// enclosing module/package parameter map) in addition to the class's own
/// parameters. Callers without a parameter map in scope use
/// [`elaborate_class`].
pub fn elaborate_class_with_params(
    c: &ClassDeclaration,
    scope_params: Option<&HashMap<String, Value>>,
) -> ElaboratedClass {
    // §8.25: the generic declaration is its default specialization, so a type
    // parameter stands for its DEFAULT type — `$bits(T)` in a class constant
    // (`localparam M = {$bits(T) - 1{1'b1}};`) reads that type's width.
    // Unbound it read 0, and `0 - 1` replicated ~4 G bits.
    let type_defaults: Vec<(String, u32)> = typedefs_snapshot(|td| {
        let mut v = Vec::new();
        for p in &c.params {
            if let crate::ast::decl::ParameterKind::Type { assignments } = &p.kind {
                for a in assignments {
                    if let Some(dt) = &a.init {
                        v.push((
                            a.name.name.clone(),
                            resolve_type_width(dt, scope_params, td),
                        ));
                    }
                }
            }
        }
        v
    });
    if type_defaults.is_empty() {
        return elaborate_class_in_scope(c, scope_params);
    }
    let mut table = typedefs_snapshot(|td| td.cloned()).unwrap_or_default();
    table.extend(type_defaults);
    with_typedefs_owned(table, || elaborate_class_in_scope(c, scope_params))
}

/// Whether a class header declares a VALUE parameter (`class C #(int W)`):
/// its constants then depend on the specialization.
pub(super) fn class_has_value_params(c: &ClassDeclaration) -> bool {
    c.params
        .iter()
        .any(|p| matches!(p.kind, ParameterKind::Data { .. }))
}

/// Whether a class binds any VALUE parameter or body `localparam` of its own
/// — otherwise its constant scope is exactly the enclosing one.
pub(super) fn class_binds_values(c: &ClassDeclaration) -> bool {
    c.params
        .iter()
        .any(|p| matches!(p.kind, crate::ast::decl::ParameterKind::Data { .. }))
        || c.items.iter().any(|item| {
            matches!(item, ClassItem::Parameter(pd)
                if matches!(pd.kind, crate::ast::decl::ParameterKind::Data { .. }))
        })
}

/// The target of the class-local typedef chain `t` names (`mem_addr_t` in
/// `logic [7:0] m[mem_addr_t]`), at most `n` aliases deep, so its width follows
/// this class's parameters (§6.18, §8.25); `t` itself for any other type.
fn class_local_typedef_target<'a>(c: &'a ClassDeclaration, t: &'a DataType, n: u8) -> &'a DataType {
    if let DataType::TypeReference {
        name,
        dimensions,
        type_args,
        ..
    } = t
        && n > 0
        && dimensions.is_empty()
        && type_args.is_empty()
        && !name.has_scope()
    {
        for item in &c.items {
            if let ClassItem::Typedef(td) = item
                && td.name.name == name.name.name
                && td.dimensions.is_empty()
            {
                return class_local_typedef_target(c, &td.data_type, n - 1);
            }
        }
    }
    t
}

fn expr_names_any(e: &Expression, names: &HashSet<String>) -> bool {
    let mut hit = false;
    for_each_sub_expr(e, &mut |x| {
        hit |= matches!(&x.kind, ExprKind::Ident(h)
            if h.path.len() == 1 && names.contains(&h.path[0].name.name));
    });
    hit
}

/// Whether a range depends on a header parameter, also through a constant
/// function (`$clog2(N)`) or a class-body localparam (§8.25, §6.20.1).
pub(super) fn range_refs_class_header_param(
    c: &ClassDeclaration,
    l: &Expression,
    r: &Expression,
) -> bool {
    let mut params = HashSet::default();
    c.params.iter().for_each(|p| decl_param_names(p, &mut params));
    for item in &c.items {
        if let ClassItem::Parameter(pd) = item
            && let ParameterKind::Data { assignments, .. } = &pd.kind
        {
            for a in assignments {
                if a.init.as_ref().is_some_and(|e| expr_names_any(e, &params)) {
                    params.insert(a.name.name.clone());
                }
            }
        }
    }
    expr_names_any(l, &params) || expr_names_any(r, &params)
}

/// The unpacked dimensions a class property's element typedef adds after
/// the declarator's own (§7.4.5): the class's typedef of that name, else an
/// enclosing module, `$unit` or package typedef (`p::q_t qq[$];`, §26.3).
/// Empty for any other type.
fn typedef_row_dims(
    data_type: &DataType,
    local_typedef_dims: &HashMap<String, Vec<UnpackedDimension>>,
) -> Vec<UnpackedDimension> {
    let DataType::TypeReference {
        name, dimensions, ..
    } = data_type
    else {
        return Vec::new();
    };
    if !dimensions.is_empty() {
        return Vec::new();
    }
    name.scopes
        .is_empty()
        .then(|| local_typedef_dims.get(&name.name.name).cloned())
        .flatten()
        .or_else(|| TYPEDEF_SHAPES_TLS.with(|c| lookup_scoped_type(name, &c.borrow().1).cloned()))
        .unwrap_or_default()
}

fn elaborate_class_in_scope(
    c: &ClassDeclaration,
    scope_params: Option<&HashMap<String, Value>>,
) -> ElaboratedClass {
    // Both scopes below start from a copy of the enclosing parameters; a
    // class that binds nothing of its own (most of them) borrows those
    // parameters instead of copying the whole map twice.
    let empty_scope: HashMap<String, Value>;
    let enclosing: &HashMap<String, Value> = match scope_params {
        Some(p) => p,
        None => {
            empty_scope = HashMap::default();
            &empty_scope
        }
    };
    // §8.13: constants inherited from a base class size declarations too.
    // §8.26.5: an interface class also inherits from every extra extended /
    // implemented interface class's constants.
    let inherited = if c.extends.is_some() || !c.implements.is_empty() {
        inherited_class_consts(c, enclosing)
    } else {
        Vec::new()
    };
    let binds_values = class_binds_values(c) || !inherited.is_empty();
    let owned_const_scope: HashMap<String, Value>;
    let const_scope: &HashMap<String, Value> = if binds_values {
        owned_const_scope = class_const_scope(c, scope_params);
        &owned_const_scope
    } else {
        enclosing
    };
    let class_params = Some(const_scope);
    // Scope for sizing UNPACKED dimensions (`bit [7:0] mem [N];`): the
    // enclosing scope's parameters plus class-body localparams — both fixed
    // per class. Header VALUE parameters are deliberately EXCLUDED: they can
    // differ per specialization, and one ElaboratedClass records one array
    // shape, so sizing from the default would give an overridden
    // specialization a wrong FIXED size. Such properties stay queue-backed
    // (indexing works; `size()`/`foreach` see the pushed elements only).
    let owned_unpacked_scope: HashMap<String, Value>;
    let unpacked_scope: &HashMap<String, Value> = if !class_has_value_params(c) {
        // §8.25/§6.20: only header value parameters distinguish these scopes.
        // Localparam-only and inherited-constant classes can reuse the same
        // evaluated bindings rather than copy every enclosing parameter twice.
        const_scope
    } else {
        owned_unpacked_scope = {
            let mut m = class_enclosing_scope(c, scope_params);
            m.extend(inherited.iter().cloned());
            for item in &c.items {
                if let ClassItem::Parameter(pd) = item {
                    if let crate::ast::decl::ParameterKind::Data { assignments, .. } = &pd.kind {
                        for a in assignments {
                            if let Some(init) = &a.init {
                                let v = eval_const_expr_val(init, &m);
                                m.insert(a.name.name.clone(), v);
                            }
                        }
                    }
                }
            }
            m
        };
        &owned_unpacked_scope
    };
    let unpacked_params = Some(unpacked_scope);
    // Declared type of each property, retained so the runtime can re-size a
    // property whose packed range depends on a class parameter for a
    // specialization other than the default (`box#(16)` vs `box#(8)`).
    // `Signal::width` below holds the DEFAULT-specialization width.
    let mut property_types: HashMap<String, DataType> = HashMap::default();
    let mut properties = HashMap::default();
    let mut property_order: Vec<String> = Vec::new();
    let mut string_properties: HashSet<String> = HashSet::default();
    let mut methods = HashMap::default();
    let mut random_properties = HashSet::default();
    let mut randc_properties = HashSet::default();
    let mut protected_properties = HashSet::default();
    let mut local_properties = HashSet::default();
    let mut virtual_iface_properties: HashMap<String, (String, Option<String>)> =
        HashMap::default();
    let mut static_properties = HashSet::default();
    let mut static_methods = HashSet::default();
    let mut assoc_properties: HashMap<String, bool> = HashMap::default();
    let mut assoc_key_types: HashMap<String, String> = HashMap::default();
    let mut assoc_index_props: HashMap<String, (u32, bool)> = HashMap::default();
    let mut assoc_key_decl_types: HashMap<String, DataType> = HashMap::default();
    let mut queue_properties: HashMap<String, (u32, Option<u32>)> = HashMap::default();
    let mut queue_property_names = HashSet::default();
    let mut queue_property_bounds = HashMap::default();
    let mut array_properties: HashMap<String, (i64, i64, u32)> = HashMap::default();
    let mut param_sized_props: HashMap<String, Vec<UnpackedDimension>> = HashMap::default();
    let mut array_nd_properties: HashMap<String, (Vec<(i64, i64)>, u32)> = HashMap::default();
    let mut array_of_coll_properties: HashMap<String, (Vec<(i64, i64)>, u32, CollDimKind)> =
        HashMap::default();
    let mut dynamic_assoc_properties: HashMap<String, Vec<UnpackedDimension>> = HashMap::default();
    let mut dynamic_tail_properties: HashMap<String, Vec<UnpackedDimension>> = HashMap::default();
    let mut prop_coll_shapes: HashMap<String, CollShape> = HashMap::default();
    let mut array_prop_decl_dims: HashMap<String, Vec<(i64, i64)>> = HashMap::default();
    let mut property_type_args: HashMap<String, Vec<Expression>> = HashMap::default();
    let mut static_collections: Vec<(String, bool, u32)> = Vec::new();
    let mut static_assoc_key_types: HashMap<String, String> = HashMap::default();
    let mut static_assoc_index_props: HashMap<String, (u32, bool)> = HashMap::default();
    let mut wildcard_assoc_props: HashSet<String> = HashSet::default();
    let mut static_wildcard_assoc_props: HashSet<String> = HashSet::default();
    let mut assoc_key_struct_props: HashMap<String, DataType> = HashMap::default();
    let mut static_assoc_key_struct_props: HashMap<String, DataType> = HashMap::default();
    let mut static_fixed_arrays: Vec<(String, i64, i64, u32)> = Vec::new();
    let mut static_nd_arrays: HashMap<String, (Vec<(i64, i64)>, u32)> = HashMap::default();
    let mut property_inits: HashMap<String, crate::ast::expr::Expression> = HashMap::default();
    let mut constraints = HashMap::default();
    // Class-local typedefs carrying unpacked dimensions
    // (`typedef bit edges_t[uvm_phase];`). A property `edges_t m;` inherits
    // these so it's classified as an associative/queue/array member
    // (IEEE 1800-2017 §6.18). UVM's phase graph (`edges_t m_successors`,
    // `m_predecessors`) relies on this.
    let mut local_typedef_dims: HashMap<String, Vec<UnpackedDimension>> = HashMap::default();
    for item in &c.items {
        if let ClassItem::Typedef(td) = item {
            let mut dims = td.dimensions.clone();
            dims.extend(typedef_row_dims(&td.data_type, &local_typedef_dims));
            if !dims.is_empty() {
                local_typedef_dims.insert(td.name.name.clone(), dims);
            }
        }
    }
    for item in &c.items {
        match item {
            ClassItem::Property(p) => {
                // Resolve against the typedef table, not `None`. A property
                // declared with a typedef'd type (`u2_t v;`) hits
                // `resolve_type_width`'s TypeReference branch, which returns a
                // flat 32 when it has no table — so every such property was
                // recorded 32 bits wide however narrow its type.
                // §6.18, §8.25: a type the class itself declares is sized by
                // its declaration in the class's constant scope. The bare
                // typedef table was sized in the enclosing scope, which has
                // no class `localparam`, so `typedef logic [W-1:0] t;` read
                // one bit there.
                let width_dt = class_local_typedef_target(c, &p.data_type, u8::MAX);
                let width = typedefs_snapshot(|td| resolve_type_width(width_dt, class_params, td));
                // §6.20.3 / §6.18: a body type alias retains its signedness.
                let is_signed = TYPEDEF_SHAPES_TLS
                    .with(|types| is_type_signed_resolved(&p.data_type, &types.borrow().0));
                let is_rand = p.qualifiers.contains(&ClassQualifier::Rand)
                    || p.qualifiers.contains(&ClassQualifier::Randc);
                let is_randc = p.qualifiers.contains(&ClassQualifier::Randc);
                let is_static = p.qualifiers.contains(&ClassQualifier::Static);
                let _is_const = p.qualifiers.contains(&ClassQualifier::Const);
                let is_virtual_iface = p.qualifiers.contains(&ClassQualifier::Virtual);
                let virtual_iface_info: Option<(String, Option<String>)> = if is_virtual_iface {
                    // `virtual <iface_t> name;` parses as TypeReference;
                    // `virtual <iface_t>.<modport> name;` parses as
                    // DataType::Interface { name, modport }.
                    match &p.data_type {
                        DataType::Interface { name, modport, .. } => {
                            Some((name.name.clone(), modport.as_ref().map(|m| m.name.clone())))
                        }
                        _ => get_type_name(&p.data_type).map(|n| (n, None)),
                    }
                } else {
                    None
                };
                // §6.18: a property of a typedef'd real type is a real, whether
                // the class or an enclosing scope declares the alias. A name
                // the class header rebinds (a type parameter, §8.25) is
                // decided by the specialization at run time.
                let is_real = match width_dt {
                    DataType::TypeReference { name, .. } if !name.has_scope() && {
                        let mut header = HashSet::default();
                        c.params.iter().for_each(|p| decl_param_names(p, &mut header));
                        header.contains(&name.name.name)
                    } =>
                    {
                        false
                    }
                    _ => TYPEDEF_SHAPES_TLS
                        .with(|types| is_type_real_resolved(width_dt, &types.borrow().0)),
                };
                // Named types (class handles, enums, typedefs) default to
                // 0 — a class handle's default is `null`.
                let is_named_type = get_type_name(&p.data_type).is_some();
                for decl in &p.declarators {
                    // A property typed by an unpacked-dimension typedef
                    // (`edges_t m;`) inherits the typedef's dims when it
                    // declares none of its own.
                    let effective_dims: Vec<UnpackedDimension> = if decl.dimensions.is_empty() {
                        match &p.data_type {
                            DataType::TypeReference { name, .. } => local_typedef_dims
                                .get(&name.name.name)
                                .cloned()
                                .unwrap_or_default(),
                            _ => Vec::new(),
                        }
                    } else {
                        // §7.4.5: with dimensions of its own (`q_t qq[$];`)
                        // they come first, then the typedef's — from the
                        // class's typedefs, else the enclosing scope's — as
                        // at module scope. The typedef's were dropped, so the
                        // rows of `qq` held one scalar each.
                        let mut d = decl.dimensions.clone();
                        d.extend(typedef_row_dims(&p.data_type, &local_typedef_dims));
                        d
                    };
                    if matches!(
                        effective_dims.first(),
                        Some(UnpackedDimension::Queue { .. })
                    ) {
                        queue_property_names.insert(decl.name.name.clone());
                    }
                    if let Some(UnpackedDimension::Queue { max_size: Some(bound), .. }) =
                        effective_dims.first()
                    {
                        let bound = if range_refs_class_header_param(c, bound, bound) {
                            (**bound).clone()
                        } else {
                            const_eval_i64_with_params(bound, Some(const_scope))
                                .map(|value| make_i64_literal(value, bound.span))
                                .unwrap_or_else(|| (**bound).clone())
                        };
                        queue_property_bounds.insert(decl.name.name.clone(), bound);
                    }
                    // `mem[N]` parses as an ASSOCIATIVE dimension keyed by
                    // "type N" (a bare identifier before `]` reads as a type).
                    // When `N` is a known constant and NOT a typedef, rewrite
                    // it to a fixed dimension — the class-property twin of
                    // `normalize_unpacked_dims`. Without this the property was
                    // classified associative/queue-backed: indexing worked but
                    // `size()` lied and `foreach` iterated ZERO times.
                    let effective_dims: Vec<UnpackedDimension> = effective_dims
                        .into_iter()
                        .map(|d| match d {
                            UnpackedDimension::Associative {
                                data_type: Some(dt),
                                span,
                            } => {
                                // §8.23: `[cls::N]` names a class constant.
                                if let Some(fixed) = scoped_const_dim(
                                    &UnpackedDimension::Associative {
                                        data_type: Some(dt.clone()),
                                        span,
                                    },
                                    const_scope,
                                ) {
                                    return fixed;
                                }
                                if let DataType::TypeReference { name, .. } = dt.as_ref() {
                                    let n = name.name.name.clone();
                                    let is_type = typedefs_snapshot(|td| {
                                        td.is_some_and(|t| t.contains_key(&n))
                                    });
                                    // §8.25: a header VALUE parameter (`int
                                    // items[N]` in `class C #(int N)`) sizes a
                                    // fixed dimension too; see
                                    // `param_sized_props`.
                                    if !is_type && const_scope.contains_key(&n) {
                                        return UnpackedDimension::Expression {
                                            expr: Box::new(make_ident_expr(&n)),
                                            span,
                                        };
                                    }
                                }
                                UnpackedDimension::Associative {
                                    data_type: Some(dt),
                                    span,
                                }
                            }
                            other => other,
                        })
                        .collect();
                    // Track virtual-interface properties for L4 binding +
                    // late-dispatch. See the comment on
                    // `ElaboratedClass::virtual_iface_properties`.
                    if let Some(info) = &virtual_iface_info {
                        virtual_iface_properties.insert(decl.name.name.clone(), info.clone());
                    }
                    // Retained for per-specialization re-sizing; see
                    // `ElaboratedClass::property_types`. Fold any packed
                    // ranges that do not depend on a class header parameter
                    // so imported package constants (`bit [AW-1:0] p;`) do
                    // not remain raw identifiers at runtime.
                    let prop_dt = fold_packed_dims_with(
                        &p.data_type,
                        const_scope,
                        &|l, r| !range_refs_class_header_param(c, l, r),
                    )
                    .unwrap_or_else(|| p.data_type.clone());
                    property_types.insert(decl.name.name.clone(), prop_dt);
                    // §20.6.1: width and signing alone cannot distinguish
                    // an integral atom from a packed vector in $typename.
                    // §7.8.4 also needs the key's state domain for X/Z conversion.
                    if let Some(UnpackedDimension::Associative { data_type, .. }) = effective_dims.first()
                        && let Some(key @ (DataType::IntegerAtom { .. } | DataType::IntegerVector { .. })) = data_type.as_deref()
                    {
                        assoc_key_decl_types.insert(decl.name.name.clone(), key.clone());
                    }
                    // Static member collections share one global store; route
                    // them out of the per-instance maps.
                    if is_static {
                        // §8.25: a fixed static array is registered at the
                        // default shape, then its declaring specialization
                        // evaluates the original bounds for its own store.
                        let spec_fixed = binds_values
                            && match effective_dims.as_slice() {
                            [UnpackedDimension::Expression { expr, .. }] => {
                                const_eval_i64_with_params(expr, None).is_none()
                            }
                            [UnpackedDimension::Range { left, right, .. }] => {
                                const_eval_i64_with_params(left, None).is_none()
                                    || const_eval_i64_with_params(right, None).is_none()
                            }
                            // §7.4.5: a multi-dimensional static array with a
                            // bound that names a class parameter
                            // (`static int S[N][2]`).
                            dims if dims.len() >= 2 => dims.iter().any(|d| match d {
                                UnpackedDimension::Expression { expr, .. } => {
                                    const_eval_i64_with_params(expr, None).is_none()
                                }
                                UnpackedDimension::Range { left, right, .. } => {
                                    const_eval_i64_with_params(left, None).is_none()
                                        || const_eval_i64_with_params(right, None).is_none()
                                }
                                _ => false,
                            }),
                            _ => false,
                        };
                        let fixed_params = if spec_fixed { class_params } else { unpacked_params };
                        let count_before = static_fixed_arrays.len();
                        // Second field is `is_associative` (NOT key-is-string).
                        match effective_dims.first() {
                            Some(UnpackedDimension::Associative {
                                data_type: key_dt, ..
                            }) => {
                                static_collections.push((
                                    decl.name.name.clone(),
                                    true,
                                    width.max(1),
                                ));
                                // §7.8.2: record the static assoc member's KEY
                                // type in `static_assoc_key_types` (a plain
                                // `string` is recorded as the literal "string").
                                // This lets the runtime hash/store string keys
                                // as strings and iterate/foreach them correctly.
                                static_assoc_key_types.insert(
                                    decl.name.name.clone(),
                                    match key_dt.as_deref() {
                                        Some(DataType::TypeReference { name: kt, .. }) => {
                                            kt.name.name.clone()
                                        }
                                        Some(DataType::Simple {
                                            kind: SimpleType::String,
                                            ..
                                        }) => "string".to_string(),
                                        _ => "int".to_string(),
                                    },
                                );
                                // §7.8.2: record the static assoc member's
                                // INDEX width + signedness (skipping a plain
                                // string key — the full text key is handled
                                // by the string branch). Mirrors the per-
                                // instance `assoc_index_props` recording below
                                // but in the STATIC-specific map.
                                if let Some(kdt) = key_dt.as_ref() {
                                    if !matches!(
                                        kdt.as_ref(),
                                        DataType::Simple {
                                            kind: SimpleType::String,
                                            ..
                                        }
                                    ) {
                                        let kt = class_local_typedef_target(c, kdt, u8::MAX);
                                        let struct_kt = TYPEDEF_SHAPES_TLS.with(|td| {
                                            resolve_unpacked_struct_key_type(
                                                Some(kt),
                                                &td.borrow().0,
                                            )
                                        });
                                        if let Some(st) = struct_kt {
                                            static_assoc_key_struct_props
                                                .insert(decl.name.name.clone(), st);
                                        } else {
                                            let kw = typedefs_snapshot(|td| {
                                                resolve_type_width(kt, class_params, td)
                                            });
                                            if kw > 0 {
                                                static_assoc_index_props.insert(
                                                    decl.name.name.clone(),
                                                    (kw, is_type_signed(kt)),
                                                );
                                            }
                                        }
                                    }
                                } else {
                                    static_wildcard_assoc_props.insert(decl.name.name.clone());
                                }
                            }
                            Some(UnpackedDimension::Queue { .. })
                            | Some(UnpackedDimension::Unsized(_)) => {
                                static_collections.push((
                                    decl.name.name.clone(),
                                    false,
                                    width.max(1),
                                ));
                            }
                            // A FIXED-size static array (`static int S[3]`,
                            // `static bit m[2:0]`) used to fall through here
                            // registering nothing at all: the whole
                            // `array_properties` block below is gated to
                            // non-statics, so the member collapsed onto the
                            // scalar cell built further down. That made
                            // element reads return x, writes bit-selects into
                            // a 32-bit scalar, `$size` report the scalar's
                            // WIDTH (32, not 3), and `foreach` bind a single
                            // garbage element — and the cross-instance
                            // sharing §8.9 promises never happened. Record
                            // the constant bounds so startup can build one
                            // shared global store, the same way the
                            // queue/assoc statics above get one.
                            Some(UnpackedDimension::Expression { expr, .. }) => {
                                if let Some(n) = const_eval_i64_with_params(expr, fixed_params) {
                                    if n > 0 {
                                        static_fixed_arrays.push((
                                            decl.name.name.clone(),
                                            0,
                                            n - 1,
                                            width.max(1),
                                        ));
                                    }
                                }
                            }
                            Some(UnpackedDimension::Range { left, right, .. }) => {
                                if let (Some(l), Some(r)) = (
                                    const_eval_i64_with_params(left, fixed_params),
                                    const_eval_i64_with_params(right, fixed_params),
                                ) {
                                    static_fixed_arrays.push((
                                        decl.name.name.clone(),
                                        l.min(r),
                                        l.max(r),
                                        width.max(1),
                                    ));
                                    if l > r {
                                        array_prop_decl_dims
                                            .insert(decl.name.name.clone(), vec![(l, r)]);
                                    }
                                }
                            }
                            _ => {}
                        }
                        // §7.4.5: the match above sized the store from the
                        // first dimension only, so `static int S[2][2]` was
                        // two 32-bit cells and `S[1][0]` a bit select of one.
                        // Record the full constant shape of a multi-
                        // dimensional fixed array.
                        if static_fixed_arrays.len() != count_before && effective_dims.len() >= 2 {
                            let shape: Option<Vec<(i64, i64)>> = effective_dims
                                .iter()
                                .map(|dm| match dm {
                                    UnpackedDimension::Range { left, right, .. } => {
                                        match (
                                            const_eval_i64_with_params(left, fixed_params),
                                            const_eval_i64_with_params(right, fixed_params),
                                        ) {
                                            (Some(l), Some(r)) => Some((l.min(r), l.max(r))),
                                            _ => None,
                                        }
                                    }
                                    UnpackedDimension::Expression { expr, .. } => {
                                        match const_eval_i64_with_params(expr, fixed_params) {
                                            Some(n) if n > 0 => Some((0, n - 1)),
                                            _ => None,
                                        }
                                    }
                                    _ => None,
                                })
                                .collect();
                            if let Some(shape) = shape {
                                static_nd_arrays
                                    .insert(decl.name.name.clone(), (shape, width.max(1)));
                            }
                        }
                        if spec_fixed && static_fixed_arrays.len() != count_before {
                            param_sized_props
                                .insert(decl.name.name.clone(), effective_dims.clone());
                        }
                    }
                    // A typedef'd key (`k12_t`) resolves through the class's
                    // own typedefs and the installed typedef table.
                    if let Some(shape) = CollShape::of(&effective_dims, None, |kdt| {
                        let kt = kdt.map(|k| class_local_typedef_target(c, k, u8::MAX));
                        typedefs_snapshot(|td| coll_key_kind(kt, unpacked_params, td, None))
                    }) {
                        prop_coll_shapes.insert(decl.name.name.clone(), shape);
                    }
                    if !is_static {
                        if matches!(effective_dims.first(), Some(UnpackedDimension::Unsized(_)))
                            && effective_dims.len() > 1
                            && effective_dims[1..]
                                .iter()
                                .all(|d| matches!(d, UnpackedDimension::Associative { .. }))
                        {
                            dynamic_assoc_properties
                                .insert(decl.name.name.clone(), effective_dims[1..].to_vec());
                        }
                        if matches!(
                            effective_dims.first(),
                            Some(UnpackedDimension::Unsized(_) | UnpackedDimension::Queue { .. })
                        ) && effective_dims.len() > 1
                            && effective_dims[1..].iter().all(|d| {
                                matches!(
                                    d,
                                    UnpackedDimension::Range { .. }
                                        | UnpackedDimension::Expression { .. }
                                        | UnpackedDimension::Unsized(_)
                                        | UnpackedDimension::Queue { .. }
                                )
                            })
                        {
                            dynamic_tail_properties
                                .insert(decl.name.name.clone(), effective_dims[1..].to_vec());
                        }
                        // §8.25: a fixed array sized by a header VALUE
                        // parameter (`int items[N]`) is a fixed array in every
                        // specialization, just of a different size. Classify
                        // it at the default values and record its dimensions
                        // so each object is re-sized from its own bindings;
                        // it used to stay queue-backed (`'{}`, `$size` 1).
                        let dims_fixed = |p: Option<&HashMap<String, Value>>| {
                            !effective_dims.is_empty()
                                && effective_dims.iter().all(|d| match d {
                                    UnpackedDimension::Range { left, right, .. } => {
                                        const_eval_i64_with_params(left, p).is_some()
                                            && const_eval_i64_with_params(right, p).is_some()
                                    }
                                    UnpackedDimension::Expression { expr, .. } => {
                                        const_eval_i64_with_params(expr, p).is_some_and(|n| n > 0)
                                    }
                                    _ => false,
                                })
                        };
                        // A range bound always folds to SOME value (`[N-1:0]`
                        // reads a missing or same-named enclosing `N`), so the
                        // fold alone does not tell a header-parameter-sized
                        // dimension apart: also go by the names it uses.
                        let names_header_param = binds_values
                            && effective_dims.iter().any(|d| match d {
                                UnpackedDimension::Range { left, right, .. } => {
                                    range_refs_class_header_param(c, left, right)
                                }
                                UnpackedDimension::Expression { expr, .. } => {
                                    range_refs_class_header_param(c, expr, expr)
                                }
                                _ => false,
                            });
                        let unpacked_params = if binds_values
                            && (names_header_param || !dims_fixed(unpacked_params))
                            && dims_fixed(class_params)
                        {
                            param_sized_props
                                .insert(decl.name.name.clone(), effective_dims.clone());
                            class_params
                        } else {
                            unpacked_params
                        };
                        if let Some(UnpackedDimension::Associative {
                            data_type: key_dt, ..
                        }) = effective_dims.first()
                        {
                            let is_string_key = key_dt.as_ref().is_some_and(|dt| {
                                matches!(
                                    dt.as_ref(),
                                    DataType::Simple {
                                        kind: SimpleType::String,
                                        ..
                                    }
                                )
                            });
                            assoc_properties.insert(decl.name.name.clone(), is_string_key);
                            // §6.19.6: record a NAMED key type so `foreach` binds
                            // the index variable with it (enum `.name()` etc.).
                            if let Some(DataType::TypeReference { name: kt, .. }) =
                                key_dt.as_deref()
                            {
                                assoc_key_types
                                    .insert(decl.name.name.clone(), kt.name.name.clone());
                            }
                            // §7.8.2: record the declared key width + signedness
                            // so the runtime narrows a wider index expression.
                            if !is_string_key {
                                if let Some(kdt) = key_dt.as_ref() {
                                    let kt = class_local_typedef_target(c, kdt, u8::MAX);
                                    let struct_kt = TYPEDEF_SHAPES_TLS.with(|td| {
                                        resolve_unpacked_struct_key_type(Some(kt), &td.borrow().0)
                                    });
                                    if let Some(st) = struct_kt {
                                        assoc_key_struct_props
                                            .insert(decl.name.name.clone(), st);
                                    } else {
                                        let kw = typedefs_snapshot(|td| {
                                            resolve_type_width(kt, class_params, td)
                                        });
                                        if kw > 0 {
                                            let signed = TYPEDEF_SHAPES_TLS.with(|td| {
                                                is_type_signed_resolved(kt, &td.borrow().0)
                                            });
                                            assoc_index_props
                                                .insert(decl.name.name.clone(), (kw, signed));
                                        }
                                    }
                                    if let DataType::IntegerVector { dimensions, .. }
                                    | DataType::Implicit { dimensions, .. } = kt
                                        && dimensions.iter().any(|d| {
                                            matches!(d, PackedDimension::Range { left, right, .. }
                                                if range_refs_class_header_param(c, left, right))
                                        })
                                    {
                                        assoc_key_decl_types
                                            .insert(decl.name.name.clone(), kt.clone());
                                    }
                                } else {
                                    wildcard_assoc_props.insert(decl.name.name.clone());
                                }
                            }
                        }
                        // Queue (`m[$]`) / dynamic-array (`m[]`) member — track so
                        // it gets independent per-instance storage. Bounded queues
                        // (`m[$:N]`) record their cap.
                        // MULTI-dimensional fixed member (`test_t foo[0:3][0:7]`):
                        // record the FULL shape. The single-dim match below keeps
                        // only `effective_dims.first()`, silently dropping inner
                        // dimensions — `foo[i][j]` writes then miss and multi-var
                        // `foreach` never binds the inner index.
                        // §7.4.5: FIXED outer dimensions with a COLLECTION as the
                        // innermost one (`int q[3][$]`, `int d[3][]`,
                        // `int a[2][2][int]`). Neither branch below can express
                        // this: `nd_shape` needs constant bounds on every
                        // dimension and a queue dimension has none, so it bails
                        // and the fallback keeps only `effective_dims.first()` —
                        // the member becomes a fixed array of SCALARS and the
                        // element collections get no storage at all. Claim the
                        // shape here, before either.
                        let coll_split = coll_elem_split(&effective_dims);
                        let coll_elem_kind = match coll_split.map(|k| &effective_dims[k]) {
                            Some(UnpackedDimension::Queue { max_size, .. }) => {
                                Some(CollDimKind::Queue(
                                    max_size
                                        .as_ref()
                                        .and_then(|e| {
                                            const_eval_i64_with_params(e, unpacked_params)
                                        })
                                        .map(|n| (n + 1).max(1) as u32),
                                ))
                            }
                            Some(UnpackedDimension::Unsized(_)) => Some(CollDimKind::Dyn),
                            Some(UnpackedDimension::Associative { data_type: kdt, .. }) => {
                                Some(CollDimKind::Assoc {
                                    string_key: kdt.as_ref().is_some_and(|dt| {
                                        matches!(
                                            dt.as_ref(),
                                            DataType::Simple {
                                                kind: SimpleType::String,
                                                ..
                                            }
                                        )
                                    }),
                                })
                            }
                            _ => None,
                        };
                        // §8.25: outer dimensions over a header value
                        // parameter (`int q[N-1:0][$]`) take the default
                        // here and each object's own size at construction.
                        let outer_split = coll_split.unwrap_or(0);
                        let outer_params = if names_header_param {
                            class_params
                        } else {
                            unpacked_params
                        };
                        let outer_shape: Option<Vec<(i64, i64)>> =
                            coll_elem_kind.as_ref().and_then(|_| {
                                effective_dims[..outer_split]
                                    .iter()
                                    .map(|dm| match dm {
                                        UnpackedDimension::Range { left, right, .. } => match (
                                            const_eval_i64_with_params(left, outer_params),
                                            const_eval_i64_with_params(right, outer_params),
                                        ) {
                                            (Some(l), Some(r)) => Some((l, r)),
                                            _ => None,
                                        },
                                        UnpackedDimension::Expression { expr, .. } => {
                                            match const_eval_i64_with_params(expr, outer_params)
                                            {
                                                Some(n) if n > 0 => Some((0, n - 1)),
                                                _ => None,
                                            }
                                        }
                                        _ => None,
                                    })
                                    .collect()
                            });
                        if let (Some(kind), Some(shape)) = (coll_elem_kind, outer_shape) {
                            if names_header_param {
                                param_sized_props.insert(
                                    decl.name.name.clone(),
                                    effective_dims[..outer_split].to_vec(),
                                );
                            }
                            if shape.iter().any(|&(l, r)| l > r) {
                                array_prop_decl_dims.insert(decl.name.name.clone(), shape.clone());
                            }
                            let shape: Vec<_> =
                                shape.iter().map(|&(l, r)| (l.min(r), l.max(r))).collect();
                            // The OUTER shape still goes into the ordinary fixed-
                            // array maps: every existing consumer of a class
                            // property's shape ($size, foreach, %p, the randomizer)
                            // reads them, and the outer dimensions really are a
                            // fixed array. `array_of_coll_properties` is additive —
                            // it says what the ELEMENT is, which is the part that
                            // had nowhere to live.
                            if shape.len() == 1 {
                                array_properties.insert(
                                    decl.name.name.clone(),
                                    (shape[0].0, shape[0].1, width.max(1)),
                                );
                            } else {
                                array_nd_properties
                                    .insert(decl.name.name.clone(), (shape.clone(), width.max(1)));
                            }
                            // Element storage, mirroring the module-scope model
                            // (`int q[3][$]` at module scope registers the flat
                            // element keys `q[0]`..`q[2]`): every element gets its
                            // own queue/dyn/assoc property under the flat name the
                            // receiver resolver builds for `q[i][j].method()`, so
                            // `push_back`, `new[n]`, `[key] =` and reads find a
                            // store instead of silently doing nothing.
                            for suffix in index_tuples(&shape) {
                                let en = format!("{}{}", decl.name.name, suffix);
                                match &kind {
                                    CollDimKind::Assoc { string_key } => {
                                        if let UnpackedDimension::Associative {
                                            data_type, ..
                                        } = &effective_dims[coll_split.unwrap()]
                                        {
                                            if let Some(kdt) = data_type.as_deref() {
                                                if !string_key {
                                                    let kw = typedefs_snapshot(|td| {
                                                        resolve_type_width(kdt, class_params, td)
                                                    });
                                                    if kw > 0 {
                                                        assoc_index_props.insert(
                                                            en.clone(),
                                                            (kw, is_type_signed(kdt)),
                                                        );
                                                    }
                                                }
                                                if let DataType::TypeReference { name, .. } = kdt {
                                                    assoc_key_types
                                                        .insert(en.clone(), name.name.name.clone());
                                                }
                                            }
                                        }
                                        assoc_properties.insert(en, *string_key);
                                    }
                                    CollDimKind::Queue(cap) => {
                                        queue_properties.insert(en, (width.max(1), *cap));
                                    }
                                    CollDimKind::Dyn => {
                                        queue_properties.insert(en, (width.max(1), None));
                                    }
                                }
                            }
                            array_of_coll_properties
                                .insert(decl.name.name.clone(), (shape, width.max(1), kind));
                        } else {
                            let nd_shape: Option<Vec<(i64, i64)>> = if effective_dims.len() >= 2 {
                                effective_dims
                                    .iter()
                                    .map(|dm| match dm {
                                        UnpackedDimension::Range { left, right, .. } => {
                                            match (
                                                const_eval_i64_with_params(left, unpacked_params),
                                                const_eval_i64_with_params(right, unpacked_params),
                                            ) {
                                                (Some(l), Some(r)) => Some((l.min(r), l.max(r))),
                                                _ => None,
                                            }
                                        }
                                        UnpackedDimension::Expression { expr, .. } => {
                                            match const_eval_i64_with_params(expr, unpacked_params)
                                            {
                                                Some(n) if n > 0 => Some((0, n - 1)),
                                                _ => None,
                                            }
                                        }
                                        _ => None,
                                    })
                                    .collect()
                            } else {
                                None
                            };
                            // §7.4.2: keep the declared direction of a
                            // descending dimension (see `array_prop_decl_dims`).
                            let decl_dims: Option<Vec<(i64, i64)>> = effective_dims
                                .iter()
                                .map(|dm| match dm {
                                    UnpackedDimension::Range { left, right, .. } => {
                                        match (
                                            const_eval_i64_with_params(left, unpacked_params),
                                            const_eval_i64_with_params(right, unpacked_params),
                                        ) {
                                            (Some(l), Some(r)) => Some((l, r)),
                                            _ => None,
                                        }
                                    }
                                    UnpackedDimension::Expression { expr, .. } => {
                                        match const_eval_i64_with_params(expr, unpacked_params) {
                                            Some(n) if n > 0 => Some((0, n - 1)),
                                            _ => None,
                                        }
                                    }
                                    _ => None,
                                })
                                .collect();
                            if let Some(dd) = decl_dims.filter(|d| d.iter().any(|&(l, r)| l > r)) {
                                array_prop_decl_dims.insert(decl.name.name.clone(), dd);
                            }
                            if let Some(shape) = nd_shape {
                                array_nd_properties
                                    .insert(decl.name.name.clone(), (shape, width.max(1)));
                            } else {
                                match effective_dims.first() {
                                    Some(UnpackedDimension::Queue { max_size, .. }) => {
                                        let cap = max_size
                                            .as_ref()
                                            .and_then(|e| {
                                                const_eval_i64_with_params(e, unpacked_params)
                                            })
                                            .map(|n| (n + 1).max(1) as u32);
                                        queue_properties
                                            .insert(decl.name.name.clone(), (width.max(1), cap));
                                    }
                                    Some(UnpackedDimension::Unsized(_)) => {
                                        queue_properties
                                            .insert(decl.name.name.clone(), (width.max(1), None));
                                    }
                                    // A member array sized by an expression (e.g.
                                    // `seq m[NUM_HARTS]`) cannot be sized here — class
                                    // elaboration has no parameter table, so the dimension
                                    // would resolve to 0 and indexing would be out of
                                    // bounds. Give it independent per-instance storage like
                                    // a queue (indexed writes land in the 0..63 buffer).
                                    // A *constant*-sized `[N]` IS resolvable, so register it
                                    // as a real fixed array (so `gpr[0]` defaults to its
                                    // element value, not an empty-queue read of 0).
                                    Some(UnpackedDimension::Expression { expr, .. }) => {
                                        match const_eval_i64_with_params(expr, unpacked_params) {
                                            Some(n) if n > 0 => {
                                                array_properties.insert(
                                                    decl.name.name.clone(),
                                                    (0, n - 1, width.max(1)),
                                                );
                                            }
                                            _ => {
                                                queue_properties.insert(
                                                    decl.name.name.clone(),
                                                    (width.max(1), None),
                                                );
                                            }
                                        }
                                    }
                                    // `m[lo:hi]` fixed unpacked array with constant bounds.
                                    Some(UnpackedDimension::Range { left, right, .. }) => {
                                        if let (Some(l), Some(r)) = (
                                            const_eval_i64_with_params(left, unpacked_params),
                                            const_eval_i64_with_params(right, unpacked_params),
                                        ) {
                                            array_properties.insert(
                                                decl.name.name.clone(),
                                                (l.min(r), l.max(r), width.max(1)),
                                            );
                                        }
                                    }
                                    _ => {}
                                }
                            } // end `else` (single-dim)
                        } // end `else` (not an array-of-collections)
                    } // end `if !is_static`
                    // Remember scalar initializers so instantiation can re-eval
                    // them with the live parameter table (e.g. `= NUM_HARTS`).
                    if let Some(init) = &decl.init {
                        property_inits.insert(decl.name.name.clone(), init.as_ref().clone());
                    }
                    let is_string_prop = matches!(
                        &p.data_type,
                        DataType::Simple {
                            kind: SimpleType::String,
                            ..
                        }
                    );
                    let mut v = if let Some(init) = &decl.init {
                        let mut val = if is_string_prop {
                            eval_const_expr_val(init, &HashMap::default()).sv_string_strip_nul()
                        } else {
                            eval_init_for_target(init, &HashMap::default(), width, is_real)
                        };
                        if is_real {
                            val = Value::from_f64(val.to_f64());
                        }
                        val
                    } else if is_real {
                        Value::from_f64(0.0)
                    } else if is_string_prop {
                        Value::zero(0)
                    } else if is_named_type {
                        Value::zero(width)
                    } else {
                        default_value_for_type(&p.data_type, width)
                    };
                    // §11.8.1: the DECLARED type decides signedness, and an
                    // initializer's sign must not leak into it. This only ever
                    // SET the flag, so `bit [15:0] u = -1` kept the literal's
                    // signedness and `c.u > 0` compared as -1 instead of
                    // 65535 — the same shape as the parameter bug, one level
                    // in. A real keeps its own representation.
                    if !is_real {
                        v.is_signed = is_signed;
                    }
                    // Track source order for `%p` (§21.2.1.7).
                    if !property_order.contains(&decl.name.name) {
                        property_order.push(decl.name.name.clone());
                    }
                    if matches!(
                        &p.data_type,
                        DataType::Simple {
                            kind: SimpleType::String,
                            ..
                        }
                    ) {
                        string_properties.insert(decl.name.name.clone());
                    }
                    // Record a property's declared `#(...)` specialization
                    // args so a later `this.prop = new(...)` constructs the
                    // right specialization (binding value parameters).
                    if let DataType::TypeReference { type_args, .. } = &p.data_type {
                        if !type_args.is_empty() {
                            property_type_args.insert(decl.name.name.clone(), type_args.clone());
                        }
                    }
                    properties.insert(
                        decl.name.name.clone(),
                        Signal {
                            is_const: p.qualifiers.contains(&ClassQualifier::Const),
                            name: decl.name.name.clone().into(),
                            width,
                            is_signed,
                            is_real,
                            direction: None,
                            value: v.into(),
                            type_name: get_type_name(&p.data_type).map(SharedName::from),
                        },
                    );
                    if is_rand {
                        random_properties.insert(decl.name.name.clone());
                    }
                    if is_randc {
                        randc_properties.insert(decl.name.name.clone());
                    }
                    if is_static {
                        static_properties.insert(decl.name.name.clone());
                    }
                    // IEEE 1800 §8.2: capture `local`/`protected` visibility so
                    // the compile-time member-visibility pass can reject illegal
                    // out-of-class accesses.
                    if p.qualifiers.contains(&ClassQualifier::Protected) {
                        protected_properties.insert(decl.name.name.clone());
                    }
                    if p.qualifiers.contains(&ClassQualifier::Local) {
                        local_properties.insert(decl.name.name.clone());
                    }
                }
            }
            // §19.3: a covergroup declared in a class body implicitly declares
            // a variable of that covergroup type with the same name, which
            // the constructor's `cg = new` assigns. Without the property the
            // assignment had no target: the handle stayed x and every
            // `cg.sample()` was a silent no-op.
            ClassItem::Covergroup(cg) => {
                let cg_name = cg.name.name.clone();
                if !properties.contains_key(&cg_name) {
                    property_types.insert(
                        cg_name.clone(),
                        DataType::TypeReference {
                            name: Box::new(TypeName {
                                scopes: Vec::new(),
                                name: Identifier {
                                    name: cg_name.clone(),
                                    span: cg.name.span,
                                },
                                span: cg.name.span,
                                bound: Default::default(),
                            }),
                            dimensions: Vec::new(),
                            type_args: Vec::new(),
                            span: cg.name.span,
                        },
                    );
                    properties.insert(
                        cg_name.clone(),
                        Signal {
                            is_const: false,
                            name: cg_name.clone().into(),
                            width: 32,
                            is_signed: false,
                            is_real: false,
                            direction: None,
                            value: Value::new(32).into(),
                            type_name: Some(cg_name.as_str().into()),
                        },
                    );
                    property_order.push(cg_name);
                }
            }
            ClassItem::Method(m) => {
                // §8.24 (#842): a scoped body written here belongs to a
                // nested class, not to this class under the same bare name.
                // The extern linker attaches it after all classes exist.
                if matches!(&m.kind, ClassMethodKind::Function(f) if f.name.has_scope())
                    || matches!(&m.kind, ClassMethodKind::Task(t) if t.name.has_scope())
                {
                    continue;
                }
                let name = match &m.kind {
                    ClassMethodKind::Function(f) => f.name.name.name.clone(),
                    ClassMethodKind::Task(t) => t.name.name.name.clone(),
                    ClassMethodKind::PureVirtual(f) => f.name.name.name.clone(),
                    ClassMethodKind::Extern(f) => f.name.name.name.clone(),
                };
                if m.qualifiers.contains(&ClassQualifier::Static) {
                    static_methods.insert(name.clone());
                }
                methods.insert(name, m.as_ref().clone());
            }
            ClassItem::Constraint(con) => {
                constraints.insert(con.name.name.clone(), con.clone());
            }
            _ => {}
        }
    }
    // Collect class parameters (name + optional default expression).
    let mut param_defaults: Vec<(String, Option<crate::ast::expr::Expression>)> = Vec::new();
    // §6.19: declared type of every value parameter/localparam, so an
    // anonymous enum in that position keeps its members resolvable.
    let mut param_types: HashMap<String, DataType> = HashMap::default();
    for p in &c.params {
        if let crate::ast::decl::ParameterKind::Data {
            data_type,
            assignments,
            ..
        } = &p.kind
        {
            for a in assignments {
                param_defaults.push((a.name.name.clone(), a.init.clone()));
                param_types.insert(a.name.name.clone(), data_type.clone());
                // A value parameter is bound as an INSTANCE PROPERTY at
                // construction (§8.25), so record its declared type in the same
                // map — that is what lets an indexed read of a packed-array
                // parameter (`parameter bit [1:0][7:0] V;` … `obj.V[1]`) select
                // an element rather than a bit.
                property_types
                    .entry(a.name.name.clone())
                    .or_insert_with(|| data_type.clone());
                // §6.20.2/§8.25 (issue #423): a header VALUE parameter
                // declared with UNPACKED dimensions (`class C #(int unsigned
                // TBL [4] = '{1, 2, 3, 4})`) is a constant ARRAY whose
                // elements every specialization binds for itself — from its
                // own `#(...)` argument when given, else this initializer.
                // The scalar fold above stays (default lookups, instance
                // property seeding); register the declared shape and the
                // re-evaluable initializer exactly the way a class-body
                // localparam array registers (the ClassItem::Parameter loop
                // below), so the runtime can materialize the
                // per-specialization elements for `C#(..)::TBL[i]` and bare
                // `TBL[i]` reads inside static methods. No `properties`
                // entry: a value parameter is bound as an INSTANCE property
                // at construction (§8.25), and the class-scope read path
                // materializes its own per-spec storage.
                if !a.dimensions.is_empty() {
                    if let Some((lo, hi)) = const_unpacked_bounds(&a.dimensions, class_params) {
                        let ew = resolve_type_width(data_type, Some(const_scope), None).max(1);
                        array_properties.insert(a.name.name.clone(), (lo, hi, ew));
                        // §8.25: keep the declaration so both bounds and the
                        // element type can be resolved for each specialization.
                        property_types.insert(a.name.name.clone(), data_type.clone());
                        param_sized_props.insert(a.name.name.clone(), a.dimensions.clone());
                        if let Some((left, right)) =
                            const_unpacked_decl_bounds(&a.dimensions, class_params)
                            && left > right
                        {
                            array_prop_decl_dims.insert(a.name.name.clone(), vec![(left, right)]);
                        }
                        if let Some(init) = &a.init {
                            property_inits.insert(a.name.name.clone(), init.clone());
                        }
                    }
                }
            }
        }
    }
    // Also collect class-body `localparam` declarations (e.g. UVM 2020.3.1's
    // `localparam string prefix = "+uvm_set_verbosity="`). These are class
    // constants accessible as static members, so they need entries in both
    // `param_defaults` (for value lookup) and `static_properties` (for
    // name resolution) as well as `properties` (for initial value seeding).
    for item in &c.items {
        if let ClassItem::Parameter(pd) = item {
            if let crate::ast::decl::ParameterKind::Data {
                data_type,
                assignments,
                ..
            } = &pd.kind
            {
                for a in assignments {
                    param_types.insert(a.name.name.clone(), data_type.clone());
                    // §6.20.2: a class-scope `localparam`/`parameter` carrying an
                    // UNPACKED dimension is a constant ARRAY, not a scalar. The
                    // dimension used to be dropped here, collapsing the whole
                    // array into a single element-width scalar — so `Arr[i]` was
                    // a BIT select (reading 0), `$size` reported the bit width
                    // (32 for `int`, 96 for a 3-deep one), and `foreach` had no
                    // shape at all: the sync path ran one iteration, the async
                    // path ran none, both silently. Register it exactly the way a
                    // `const` array PROPERTY is registered — declared bounds plus
                    // a re-evaluable initializer — which every downstream consumer
                    // (element read, `$size`, both `foreach` paths) already
                    // handles correctly.
                    if !a.dimensions.is_empty() {
                        if let Some((lo, hi)) = const_unpacked_bounds(&a.dimensions, class_params) {
                            let ew = resolve_type_width(data_type, Some(const_scope), None).max(1);
                            array_properties.insert(a.name.name.clone(), (lo, hi, ew));
                            // §8.25: keep the declaration so both bounds and the
                            // element type can be resolved for each specialization.
                            property_types.insert(a.name.name.clone(), data_type.clone());
                            param_sized_props.insert(a.name.name.clone(), a.dimensions.clone());
                            if let Some((left, right)) =
                                const_unpacked_decl_bounds(&a.dimensions, class_params)
                                && left > right
                            {
                                array_prop_decl_dims
                                    .insert(a.name.name.clone(), vec![(left, right)]);
                            }
                            if let Some(init) = &a.init {
                                property_inits.insert(a.name.name.clone(), init.clone());
                            }

                            properties.insert(
                                a.name.name.clone(),
                                Signal {
                                    is_const: true,
                                    name: a.name.name.clone().into(),
                                    width: ew,
                                    is_signed: is_type_signed(data_type),
                                    is_real: false,
                                    direction: None,
                                    value: Value::zero(ew).into(),
                                    type_name: get_type_name(data_type).map(SharedName::from),
                                },
                            );
                            continue;
                        }
                    }
                    param_defaults.push((a.name.name.clone(), a.init.clone()));
                    static_properties.insert(a.name.name.clone());
                    // Evaluate the initial value for the property against the
                    // class's CONSTANT SCOPE (header parameter defaults plus
                    // earlier body localparams). An empty map was used, so
                    // `localparam int MYW = W;` in `class C #(parameter int
                    // W = 8)` baked in 0 for every specialization.
                    // §6.20.2: an UNTYPED parameter takes the type of its
                    // value — an unsized decimal is signed 32-bit. Sizing it
                    // with `resolve_type_width` gave an implicit-no-dims type
                    // ONE bit, so a class `parameter A = 1;` stored 1'b1 and
                    // read back -1 inside a method, while `localparam B = 2;`
                    // truncated to 0 (ivtest sv_class_localparam). Module- and
                    // package-scope parameters already use this rule.
                    let implicit_no_dims = matches!(
                        data_type,
                        DataType::Implicit { dimensions, .. } if dimensions.is_empty()
                    );
                    let width = if implicit_no_dims {
                        a.init
                            .as_ref()
                            .and_then(|i| untyped_param_width(i, const_scope))
                            .unwrap_or(32)
                    } else {
                        resolve_type_width(data_type, Some(const_scope), None)
                    };
                    let is_string = matches!(
                        data_type,
                        crate::ast::types::DataType::Simple {
                            kind: crate::ast::types::SimpleType::String,
                            ..
                        }
                    );
                    let v = if is_string {
                        // String localparams: evaluate using the const-eval path.
                        if let Some(init) = &a.init {
                            eval_const_expr_val(init, const_scope)
                        } else {
                            Value::from_string("")
                        }
                    } else if let Some(init) = &a.init {
                        eval_param_init(data_type, init, const_scope, &HashMap::default(), width)
                    } else {
                        Value::zero(width)
                    };
                    properties.insert(
                        a.name.name.clone(),
                        Signal {
                            is_const: true,
                            name: a.name.name.clone().into(),
                            width,
                            is_signed: implicit_no_dims || is_type_signed(data_type),
                            is_real: false,
                            direction: None,
                            value: v.into(),
                            type_name: get_type_name(data_type).map(SharedName::from),
                        },
                    );
                }
            }
        }
    }
    let has_pure_virtual = c.items.iter().any(|it|
        matches!(it, ClassItem::Method(m) if matches!(m.kind, ClassMethodKind::PureVirtual(_))));
    let mut type_param_names = Vec::new();
    let mut type_param_defaults: Vec<(String, String)> = Vec::new();
    let mut type_param_default_types: Vec<(String, crate::ast::types::DataType)> = Vec::new();
    let mut param_order: Vec<String> = Vec::new();
    for p in &c.params {
        match &p.kind {
            crate::ast::decl::ParameterKind::Type { assignments } => {
                for a in assignments {
                    type_param_names.push(a.name.name.clone());
                    param_order.push(a.name.name.clone());
                    // Capture the default type as a textual fragment, and
                    // the AST itself for per-specialization width resolution.
                    if let Some(dt) = &a.init {
                        // §23.9: `logic [W-1:0]` with `W` of the enclosing
                        // scope, which a specialization no longer sees.
                        let dt = match scope_params {
                            Some(outer) => fold_outer_dims(dt, outer, &|n| {
                                param_types.contains_key(n)
                            }),
                            None => dt.clone(),
                        };
                        if let Some(frag) = data_type_to_spec_fragment(&dt) {
                            type_param_defaults.push((a.name.name.clone(), frag));
                        }
                        type_param_default_types.push((a.name.name.clone(), dt));
                    }
                }
            }
            crate::ast::decl::ParameterKind::Data { assignments, .. } => {
                for a in assignments {
                    param_order.push(a.name.name.clone());
                }
            }
        }
    }
    // §8.13: a string argument of the base is folded in the scope of the class.
    let base_args: Vec<ParamValue> = c.extends.as_ref().map_or_else(Vec::new, |base| {
        base.args
            .iter()
            .map(|arg| match arg {
                ParamValue::Expr(e) => {
                    let own = |n: &str| param_types.contains_key(n);
                    let folded = scope_params.and_then(|outer| string_args::literal(e, outer, &own));
                    ParamValue::Expr(folded.unwrap_or_else(|| e.clone()))
                }
                ParamValue::Type(_) => arg.clone(),
            })
            .collect()
    });
    let ctor_args: Vec<Expression> = c.extends.as_ref().map_or_else(Vec::new, |base| {
        let src = if let Some(ca) = base.ctor_args.as_deref().filter(|v| !v.is_empty()) {
            ca.as_slice()
        } else if base.has_ctor_args {
            &base.args[..]
        } else {
            &[][..]
        };
        src.iter()
            .filter_map(|a| match a {
                ParamValue::Expr(ex) => Some(ex.clone()),
                ParamValue::Type(_) => None,
            })
            .collect()
    });
    ElaboratedClass {
        name: c.name.name.clone(),
        span: c.name.span,
        enclosing: None,
        declaring_module: None,
        extends: c.extends.as_ref().map(|e| e.name.name.clone()),
        extends_ctor_args: std::sync::Arc::new(ctor_args),
        extends_args: std::sync::Arc::new(
            base_args
                .iter()
                .filter_map(|a| match a {
                    ParamValue::Expr(ex) => Some(ex.clone()),
                    ParamValue::Type(_) => None,
                })
                .collect(),
        ),
        extends_type_args: std::sync::Arc::new(
            base_args.iter().map(param_value_to_arg_string).collect(),
        ),
        extends_param_values: std::sync::Arc::new(base_args),
        properties: std::sync::Arc::new(properties),
        property_types: std::sync::Arc::new(property_types),
        param_types: std::sync::Arc::new(param_types),
        property_order: std::sync::Arc::new(property_order),
        string_properties: std::sync::Arc::new(string_properties),
        methods: std::sync::Arc::new(methods),
        random_properties: std::sync::Arc::new(random_properties),
        protected_properties: std::sync::Arc::new(protected_properties),
        local_properties: std::sync::Arc::new(local_properties),
        virtual_iface_properties: std::sync::Arc::new(virtual_iface_properties),
        randc_properties: std::sync::Arc::new(randc_properties),
        constraints: std::sync::Arc::new(constraints),
        param_defaults: std::sync::Arc::new(param_defaults),
        is_interface: c.is_interface,
        is_virtual: c.virtual_kw,
        is_final: c.is_final,
        has_pure_virtual,
        implements: std::sync::Arc::new(c.implements.iter().map(|i| i.name.clone()).collect()),
        implements_param_values: std::sync::Arc::new(c.implements_args.clone()),
        type_param_names: std::sync::Arc::new(type_param_names),
        type_param_defaults: std::sync::Arc::new(type_param_defaults),
        type_param_default_types: std::sync::Arc::new(type_param_default_types),
        param_order: std::sync::Arc::new(param_order),
        property_type_args: std::sync::Arc::new(property_type_args),
        typedef_names: std::sync::Arc::new(
            c.items
                .iter()
                .filter_map(|it| match it {
                    ClassItem::Typedef(td) if !forward_nested_class_typedef(c, td) => {
                        Some(td.name.name.clone())
                    }
                    _ => None,
                })
                .collect(),
        ),
        typedef_targets: std::sync::Arc::new(
            c.items
                .iter()
                .filter_map(|it| match it {
                    // §8.23: a struct member sized by a constant (`m[Q]`).
                    ClassItem::Typedef(td) if !forward_nested_class_typedef(c, td) => {
                        let dt = size_struct_member_dims(
                            &td.data_type,
                            const_scope,
                            &HashMap::default(),
                            !class_has_value_params(c),
                        )
                        .unwrap_or_else(|| td.data_type.clone());
                        let dt = fold_packed_dims_with(
                            &dt,
                            const_scope,
                            &|l, r| !range_refs_class_header_param(c, l, r),
                        )
                        .unwrap_or(dt);
                        Some((td.name.name.clone(), dt))
                    }
                    _ => None,
                })
                .collect(),
        ),
        typedef_unpacked_dims: std::sync::Arc::new(
            c.items
                .iter()
                .filter_map(|it| match it {
                    ClassItem::Typedef(td) if !td.dimensions.is_empty() => {
                        Some((td.name.name.clone(), td.dimensions.clone()))
                    }
                    _ => None,
                })
                .collect(),
        ),
        static_properties: std::sync::Arc::new(static_properties),
        static_methods: std::sync::Arc::new(static_methods),
        assoc_properties: std::sync::Arc::new(assoc_properties),
        assoc_key_types: std::sync::Arc::new(assoc_key_types),
        assoc_index_props: std::sync::Arc::new(assoc_index_props),
        assoc_key_decl_types: std::sync::Arc::new(assoc_key_decl_types),
        queue_properties: std::sync::Arc::new(queue_properties),
        queue_property_names: std::sync::Arc::new(queue_property_names),
        queue_property_bounds: std::sync::Arc::new(queue_property_bounds),
        property_inits: std::sync::Arc::new(property_inits),
        static_collections: std::sync::Arc::new(static_collections),
        static_assoc_key_types: std::sync::Arc::new(static_assoc_key_types),
        static_assoc_index_props: std::sync::Arc::new(static_assoc_index_props),
        wildcard_assoc_props: std::sync::Arc::new(wildcard_assoc_props),
        static_wildcard_assoc_props: std::sync::Arc::new(static_wildcard_assoc_props),
        assoc_key_struct_props: std::sync::Arc::new(assoc_key_struct_props),
        static_assoc_key_struct_props: std::sync::Arc::new(static_assoc_key_struct_props),
        static_fixed_arrays: std::sync::Arc::new(static_fixed_arrays),
        static_nd_arrays: std::sync::Arc::new(static_nd_arrays),
        array_properties: std::sync::Arc::new(array_properties),
        param_sized_props: std::sync::Arc::new(param_sized_props),
        array_nd_properties: std::sync::Arc::new(array_nd_properties),
        array_of_coll_properties: std::sync::Arc::new(array_of_coll_properties),
        dynamic_assoc_properties: std::sync::Arc::new(dynamic_assoc_properties),
        dynamic_tail_properties: std::sync::Arc::new(dynamic_tail_properties),
        prop_coll_shapes: std::sync::Arc::new(prop_coll_shapes),
        array_prop_decl_dims: std::sync::Arc::new(array_prop_decl_dims),
    }
}

/// §6.18, §8.25, §8.25.1: a class property declared with a type named
/// through a specialization (`box#(PX)::item_t prop;`) is as wide as that
/// specialization's typedef. A class is elaborated as it is registered,
/// with no table of the classes around it, so such a property took the
/// table's `box::item_t` entry: the default specialization's width. Once
/// every class is registered, each class (shared copies once) has every such
/// property re-sized with the arguments read in the design's scope; a
/// changed class replaces every entry that shared it. A class with type
/// parameters, an associative, multi-dimensional or collection-of-collections
/// property, and a property whose arguments name a parameter of its own
/// class (its width depends on the object's specialization) keep their width.
pub fn size_specialized_scope_properties(elab: &mut ElaboratedModule) {
    let mut names: Vec<String> = elab.classes.keys().cloned().collect();
    names.sort_unstable();
    let mut done: HashMap<usize, Option<std::sync::Arc<ElaboratedClass>>> = HashMap::default();
    for name in names {
        let Some(cls) = elab.classes.get(&name).cloned() else {
            continue;
        };
        let key = std::sync::Arc::as_ptr(&cls) as usize;
        let resized = match done.get(&key) {
            Some(r) => r.clone(),
            None => {
                let r = resize_specialized_scope_properties(&cls, elab).map(std::sync::Arc::new);
                done.insert(key, r.clone());
                r
            }
        };
        if let Some(r) = resized {
            elab.classes.insert(name, r);
        }
    }
}

/// [`size_specialized_scope_properties`] for one class: the class with its
/// re-sized properties, or None when none changes.
fn resize_specialized_scope_properties(
    cls: &ElaboratedClass,
    elab: &ElaboratedModule,
) -> Option<ElaboratedClass> {
    if !cls.type_param_names.is_empty() {
        return None;
    }
    let own: HashSet<String> = cls.param_defaults.iter().map(|(p, _)| p.clone()).collect();
    let mut out: Option<ElaboratedClass> = None;
    for pname in cls.property_order.iter() {
        let Some(DataType::TypeReference {
            name,
            dimensions,
            type_args,
            ..
        }) = cls.property_types.get(pname)
        else {
            continue;
        };
        if !type_args.is_empty()
            || !name.scopes.iter().any(|s| !s.type_args.is_empty())
            || cls.assoc_properties.contains_key(pname)
            || cls.array_nd_properties.contains_key(pname)
            || cls.array_of_coll_properties.contains_key(pname)
            || cls.param_sized_props.contains_key(pname)
            || name
                .scopes
                .iter()
                .flat_map(|s| s.type_args.iter())
                .any(|a| expr_names_any(a, &own))
        {
            continue;
        }
        let Some(sig) = cls.properties.get(pname) else {
            continue;
        };
        let Some(w) = specialized_class_scope_width_in_design(name, elab).filter(|&w| w > 0) else {
            continue;
        };
        // Packed dimensions written on the declaration (`box#(PX)::item_t
        // [1:0] pair;`) multiply the element.
        let mut total = u64::from(w);
        let mut sized = true;
        for d in dimensions {
            let PackedDimension::Range { left, right, .. } = d else {
                sized = false;
                break;
            };
            let (Some(l), Some(r)) = (
                const_eval_i64_with_params_env(left, Some(&elab.parameters)),
                const_eval_i64_with_params_env(right, Some(&elab.parameters)),
            ) else {
                sized = false;
                break;
            };
            total = total.saturating_mul(l.abs_diff(r).saturating_add(1));
        }
        let Some(w) = sized.then(|| u32::try_from(total).ok()).flatten() else {
            continue;
        };
        // §7.2.1, §8.25: the declared type, written out with the
        // specialization's values, so a member select lays the members out
        // as the specialization does (the `box::item_t` entry is the default
        // specialization's struct, whose ranges name `W`).
        if let Some(dt) = cls.property_types.get(pname)
            && let Some(st) = specialized_decl_type_in_design(dt, elab)
            && packed_specialized_type(&st)
        {
            // Declared like an anonymous struct property: no type name
            // leads back to the default specialization's table entry.
            let c = out.get_or_insert_with(|| cls.clone());
            std::sync::Arc::make_mut(&mut c.property_types).insert(pname.clone(), st);
            if let Some(s) = std::sync::Arc::make_mut(&mut c.properties).get_mut(pname) {
                s.type_name = None;
            }
        }
        let array = cls.array_properties.get(pname).copied();
        let queue = cls.queue_properties.get(pname).copied();
        let elem = array.map(|a| a.2).or(queue.map(|q| q.0));
        let same = match elem {
            Some(ew) => ew == w,
            None => sig.width == w,
        };
        if same {
            continue;
        }
        let c = out.get_or_insert_with(|| cls.clone());
        if let Some((lo, hi, _)) = array {
            std::sync::Arc::make_mut(&mut c.array_properties).insert(pname.clone(), (lo, hi, w));
        }
        if let Some((_, cap)) = queue {
            std::sync::Arc::make_mut(&mut c.queue_properties).insert(pname.clone(), (w, cap));
        }
        // The scalar's own storage (an array's or queue's carrier keeps the
        // element width it was given, as at registration).
        if let Some(s) = std::sync::Arc::make_mut(&mut c.properties).get_mut(pname)
            && (elem.is_none() || s.width == elem.unwrap_or(0))
        {
            let mut v = if s.value.has_xz() {
                Value::new(w)
            } else {
                Value::zero(w)
            };
            v.is_signed = s.is_signed;
            s.width = w;
            s.value = v.into();
        }
    }
    out
}
