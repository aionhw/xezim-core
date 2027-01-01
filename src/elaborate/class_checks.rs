use super::*;

pub(super) fn method_is_final(m: &crate::ast::decl::ClassMethod) -> bool {
    method_specifier(m).is_some_and(|s| s.is_final())
}

fn method_specifier(
    m: &crate::ast::decl::ClassMethod,
) -> Option<crate::ast::decl::MethodSpecifier> {
    use crate::ast::decl::ClassMethodKind;
    match &m.kind {
        ClassMethodKind::Function(f) => f.specifier,
        ClassMethodKind::Task(t) => t.specifier,
        ClassMethodKind::PureVirtual(f) => f.specifier,
        ClassMethodKind::Extern(f) => f.specifier,
    }
}

fn method_is_virtual(m: &crate::ast::decl::ClassMethod) -> bool {
    m.qualifiers.contains(&ClassQualifier::Virtual)
        || matches!(m.kind, ClassMethodKind::PureVirtual(_))
}

/// IEEE 1800-2023 §8.20.5 enforcement for the `:extends` and `:initial`
/// method-override markers (the `:final` rule lives in
/// `validate_final_method_overrides` above).
///
/// - `:extends foo` — `foo` MUST be defined as a virtual method in some ancestor.
/// - `:initial foo` — `foo` must not already be a VIRTUAL method in an ancestor.
///   The §8.20 NOTE makes `:initial` legal on a method that overrides a
///   NON-virtual ancestor method; `:initial` never makes a method virtual.
///
/// These markers exist precisely to catch refactor-induced silent shadowing
/// or accidental redeclaration; without enforcement they are visual noise.
pub(super) fn validate_method_override_markers(elab: &ElaboratedModule) -> Result<(), String> {
    for (cname, cdef) in &elab.classes {
        for (mname, m) in cdef.methods.iter() {
            let Some(spec) = method_specifier(m) else {
                continue;
            };
            if !spec.is_extends() && !spec.is_initial() {
                continue;
            }
            // Walk strict ancestors looking for a same-named method and whether any is virtual.
            let mut found_in_ancestor = false;
            let mut found_virtual_in_ancestor = false;
            let mut visited: HashSet<String> = HashSet::default();
            visited.insert(cname.clone());
            let mut cur = cdef.extends.clone();
            while let Some(parent_name) = cur {
                if !visited.insert(parent_name.clone()) {
                    return Err(span_error(
                        elab,
                        cdef.span,
                        &format!(
                            "Circular class inheritance involving '{}' (IEEE 1800-2023 §8.13)",
                            cname
                        ),
                    ));
                }
                let Some(parent) = elab.classes.get(&parent_name) else {
                    break;
                };
                if let Some(anc_m) = parent.methods.get(mname) {
                    found_in_ancestor = true;
                    if method_is_virtual(anc_m) {
                        found_virtual_in_ancestor = true;
                    }
                }
                cur = parent.extends.clone();
            }
            if spec.is_extends() {
                if !found_in_ancestor {
                    return Err(span_error(
                        elab,
                        m.span,
                        &format!(
                            "Class '{}' method '{}' is marked `:extends` but no ancestor declares it (IEEE 1800-2023 §8.20.5)",
                            cname, mname
                        ),
                    ));
                }
                if !found_virtual_in_ancestor {
                    return Err(span_error(
                        elab,
                        m.span,
                        &format!(
                            "Class '{}' method '{}' is marked `:extends` but ancestor method is not virtual (IEEE 1800-2023 §8.20, §8.20.5)",
                            cname, mname
                        ),
                    ));
                }
            } else if spec.is_initial() && found_virtual_in_ancestor {
                return Err(span_error(
                    elab,
                    m.span,
                    &format!(
                        "Class '{}' method '{}' is marked `:initial` but overrides a virtual \
                         ancestor method (IEEE 1800-2023 §8.20)",
                        cname, mname
                    ),
                ));
            }
        }
    }
    Ok(())
}

fn expr_is_new(expr: &Expression) -> bool {
    match &expr.kind {
        ExprKind::Ident(bx_ident) => { let hier = &**bx_ident; hier.path.len() == 1 && hier.path[0].name.name == "new" },
        ExprKind::Call(bx_call) => {let func = &bx_call.func;
            if let ExprKind::Ident(bx_ident1) = &func.kind { let hier = &**bx_ident1;
                return hier.path.len() == 1 && hier.path[0].name.name == "new";
            }
            false
        }
        _ => false,
    }
}

fn expr_explicit_new_class(expr: &Expression) -> Option<String> {
    match &expr.kind {
        ExprKind::MemberAccess(access) if access.member.name == "new" => {
            let base = &access.expr;
            // The scope chain before `::new`, kept qualified (`pkg::Abs`,
            // `Outer::Inner`) so a same-named class in another scope is
            // never mistaken for it.
            fn chain(e: &Expression) -> Option<String> {
                match &e.kind {
                    ExprKind::Specialization(spec) => chain(&spec.base),
                    ExprKind::Paren(base) => chain(base),
                    ExprKind::Ident(h) => Some(
                        h.path
                            .iter()
                            .map(|seg| seg.name.name.as_str())
                            .collect::<Vec<_>>()
                            .join("::"),
                    ),
                    ExprKind::MemberAccess(access) => {
                        Some(format!("{}::{}", chain(&access.expr)?, access.member.name))
                    }
                    _ => None,
                }
            }
            chain(base).filter(|c| !c.is_empty())
        }
        ExprKind::Ident(h) if h.path.len() >= 2 && h.path.last().is_some_and(|s| s.name.name == "new") => {
            Some(
                h.path[..h.path.len() - 1]
                    .iter()
                    .map(|seg| seg.name.name.as_str())
                    .collect::<Vec<_>>()
                    .join("::"),
            )
        }
        ExprKind::Call(bx_call1) => { let func = &bx_call1.func; expr_explicit_new_class(func) },
        _ => None,
    }
}

/// The qualified name a declared type spells (`pkg::Abs`, `Outer::Inner`),
/// unlike `get_type_name`, which drops every scope link.
fn qualified_type_name(dt: &DataType) -> Option<String> {
    match dt {
        DataType::TypeReference { name, .. } => Some(name.qualified()),
        DataType::Interface { name, .. } => Some(name.name.clone()),
        _ => None,
    }
}

/// Where a `new` is being checked: the class whose body contains it (by
/// its `elab.classes` KEY, so `p1::Base` and `p2::Base` stay distinct),
/// and whether the enclosing method may defer the abstract-instantiation
/// judgement to run time.
#[derive(Clone, Copy)]
struct NewCheckCtx<'a> {
    class_key: Option<&'a str>,
    /// §8.21: an abstract class's own factory `create()` — the shape the
    /// UVM object-utils macros expand to inside the class itself
    /// (`T tmp; tmp = new(name); return tmp;` with `T` the class) — is not
    /// an instantiation of the abstract class at elaboration time: `create`
    /// is virtual and overridden in concrete derived classes, and
    /// registering the abstract class with a factory is legal. Only
    /// actually executing such a `new` creates an abstract object, and
    /// that is rejected at run time in `instantiate_class_in_scope`. The
    /// deferral is therefore limited to a NON-STATIC VIRTUAL method of the
    /// exact abstract class itself that RETURNS that class or an ancestor
    /// of it — the factory shape (the UVM macros' `create()` returns
    /// `uvm_object`/`uvm_component`, not the class itself). Any other
    /// virtual method (`virtual function void g();
    /// Abs a = new(); endfunction`) is not a factory registration, and
    /// its `new` is judged here; a static or non-virtual method is
    /// never overridden in a concrete subclass, an interface class is
    /// never exempt, and a `new` anywhere else (a module, another class, a
    /// derived class naming its abstract base, a property initializer)
    /// stays an elaboration error.
    defer_to_runtime: bool,
    /// Qualified return type of the enclosing function, so a bare
    /// `return new();` is judged against it like an assignment to a
    /// variable of that type.
    return_type: Option<&'a str>,
}

impl NewCheckCtx<'_> {
    const NONE: Self = Self {
        class_key: None,
        defer_to_runtime: false,
        return_type: None,
    };
}

/// Resolve a spelled type name to the class entry it denotes, by identity:
/// the exact `elab.classes` key first, then the lexically enclosing scopes
/// of the containing class (`Base` inside `p2::Base` is `p2::Base`, `Inner`
/// inside `Outer::Inner` is itself), following typedef aliases
/// (`typedef Abs alias_t; alias_t a = new();`). Never a bare leaf-name
/// match across scopes.
fn resolve_new_target<'e>(
    tn: &str,
    elab: &'e ElaboratedModule,
    ctx: NewCheckCtx<'_>,
) -> Option<&'e std::sync::Arc<ElaboratedClass>> {
    let mut name = tn.split('#').next().unwrap_or(tn).to_string();
    for _ in 0..16 {
        // Lexical scopes first: the bare key of a package class is
        // whichever same-named class registered last, so `Base` inside
        // `p2::Base` must resolve to `p2::Base` before the bare entry.
        if !name.contains("::")
            && let Some(cc) = ctx.class_key
        {
            // Lexical scopes, longest first: `Outer::Inner` sees
            // `Outer::Inner::<name>`, then `Outer::<name>`.
            let mut scope = cc;
            loop {
                let cand = format!("{scope}::{name}");
                if let Some(cls) = elab.classes.get(&cand) {
                    return Some(cls);
                }
                match scope.rsplit_once("::") {
                    Some((parent, _)) => scope = parent,
                    None => break,
                }
            }
        }
        if let Some(cls) = elab.classes.get(&name) {
            return Some(cls);
        }
        // A typedef alias of a class (possibly scoped, possibly class-local).
        let target = elab
            .typedef_types
            .get(&name)
            .or_else(|| {
                ctx.class_key
                    .and_then(|cc| elab.classes.get(cc))
                    .and_then(|cd| cd.typedef_targets.get(&name))
            })
            .and_then(qualified_type_name)?;
        if target == name {
            return None;
        }
        name = target;
    }
    None
}

fn reject_abstract_or_iface_type(
    tn: &str,
    elab: &ElaboratedModule,
    ctx: NewCheckCtx<'_>,
    span: Span,
) -> Result<(), String> {
    let Some(cls) = resolve_new_target(tn, elab, ctx) else {
        return Ok(());
    };
    if cls.is_interface {
        return Err(span_error(elab, span, &format!("Cannot instantiate interface class '{}'", tn)));
    }
    if cls.is_virtual || cls.has_pure_virtual {
        let is_self = ctx
            .class_key
            .and_then(|cc| elab.classes.get(cc))
            .is_some_and(|own| std::sync::Arc::ptr_eq(own, cls));
        if !(ctx.defer_to_runtime && is_self) {
            return Err(span_error(elab, span, &format!("Cannot instantiate abstract class '{}'", tn)));
        }
    }
    Ok(())
}

fn resolve_var_type_in_scope(
    name: &str,
    elab: &ElaboratedModule,
    ctx: NewCheckCtx<'_>,
    locals: &HashMap<String, (DataType, bool)>,
) -> Option<String> {
    if let Some((dt, is_arr)) = locals.get(name) {
        if *is_arr {
            return None;
        }
        if let Some(tn) = qualified_type_name(dt) {
            return Some(tn);
        }
    }
    if elab.dynamic_arrays.contains(name)
        || elab.arrays.contains_key(name)
        || elab.arrays_2d.contains_key(name)
        || elab.arrays_nd.contains_key(name)
        || elab.associative_arrays.contains_key(name)
    {
        return None;
    }
    if let Some(cc) = ctx.class_key {
        let mut cur = Some(cc.to_string());
        let mut guard = 0;
        while let Some(cname) = cur {
            guard += 1;
            if guard > 64 {
                break;
            }
            let Some(cd) = elab.classes.get(&cname) else {
                break;
            };
            if cd.queue_properties.contains_key(name)
                || cd.queue_property_names.contains(name)
                || cd.array_properties.contains_key(name)
                || cd.array_nd_properties.contains_key(name)
                || cd.assoc_properties.contains_key(name)
                || cd.wildcard_assoc_props.contains(name)
                || cd.prop_coll_shapes.contains_key(name)
                || cd.static_collections.iter().any(|x| x.0 == name)
                || cd.static_fixed_arrays.iter().any(|x| x.0 == name)
            {
                return None;
            }
            if let Some(dt) = cd.property_types.get(name) {
                if let Some(tn) = qualified_type_name(dt) {
                    if cd.typedef_unpacked_dims.contains_key(&tn)
                        || cd
                            .typedef_unpacked_dims
                            .contains_key(tn.rsplit("::").next().unwrap_or(&tn))
                    {
                        return None;
                    }
                    return Some(tn);
                }
            }
            cur = cd.extends.clone();
        }
    }
    elab.signals
        .get(name)
        .and_then(|s| s.type_name.as_ref().map(|t| t.to_string()))
}

fn check_new_assignment(
    lvalue: &Expression,
    rvalue: &Expression,
    elab: &ElaboratedModule,
    ctx: NewCheckCtx<'_>,
    locals: &HashMap<String, (DataType, bool)>,
) -> Result<(), String> {
    if let Some(explicit_cls) = expr_explicit_new_class(rvalue) {
        reject_abstract_or_iface_type(&explicit_cls, elab, ctx, rvalue.span)?;
    }
    if !expr_is_new(rvalue) {
        return Ok(());
    }
    let name = match simple_lhs_name(lvalue) {
        Some(n) => n,
        None => return Ok(()),
    };
    if let Some(tn) = resolve_var_type_in_scope(&name, elab, ctx, locals) {
        reject_abstract_or_iface_type(&tn, elab, ctx, rvalue.span)?;
    }
    Ok(())
}

fn check_expr_for_abstract_new(
    e: &Expression,
    elab: &ElaboratedModule,
    ctx: NewCheckCtx<'_>,
) -> Result<(), String> {
    let mut err: Option<String> = None;
    for_each_sub_expr(e, &mut |sub| {
        if err.is_some() {
            return;
        }
        if let Some(explicit_cls) = expr_explicit_new_class(sub) {
            if let Err(msg) = reject_abstract_or_iface_type(&explicit_cls, elab, ctx, sub.span) {
                err = Some(msg);
            }
        }
    });
    match err {
        Some(msg) => Err(msg),
        None => Ok(()),
    }
}

fn walk_stmt_for_class_new(
    stmt: &Statement,
    elab: &ElaboratedModule,
    ctx: NewCheckCtx<'_>,
    locals: &mut HashMap<String, (DataType, bool)>,
) -> Result<(), String> {
    match &stmt.kind {
        StatementKind::BlockingAssign { lvalue, rvalue }
        | StatementKind::NonblockingAssign { lvalue, rvalue, .. } => {
            check_new_assignment(lvalue, rvalue, elab, ctx, locals)?;
            check_expr_for_abstract_new(lvalue, elab, ctx)?;
            check_expr_for_abstract_new(rvalue, elab, ctx)?;
        }
        StatementKind::VarDecl {
            data_type,
            declarators,
            ..
        } => {
            for d in declarators {
                let is_arr = !d.dimensions.is_empty();
                locals.insert(d.name.name.clone(), (data_type.clone(), is_arr));
                if let Some(init) = &d.init {
                    check_expr_for_abstract_new(init, elab, ctx)?;
                    if !is_arr && expr_is_new(init) {
                        if let Some(tn) = qualified_type_name(data_type) {
                            reject_abstract_or_iface_type(&tn, elab, ctx, init.span)?;
                        }
                    }
                }
            }
        }
        StatementKind::Expr(e) => {
            if let ExprKind::AssignExpr { lvalue, rvalue } = &e.kind {
                check_new_assignment(lvalue, rvalue, elab, ctx, locals)?;
            }
            check_expr_for_abstract_new(e, elab, ctx)?;
        }
        StatementKind::If {
            condition,
            then_stmt,
            else_stmt,
            ..
        } => {
            check_expr_for_abstract_new(condition, elab, ctx)?;
            walk_stmt_for_class_new(then_stmt, elab, ctx, &mut locals.clone())?;
            if let Some(eb) = else_stmt {
                walk_stmt_for_class_new(eb, elab, ctx, &mut locals.clone())?;
            }
        }
        StatementKind::Case { expr, items, .. } => {
            check_expr_for_abstract_new(expr, elab, ctx)?;
            for it in items {
                walk_stmt_for_class_new(&it.stmt, elab, ctx, &mut locals.clone())?;
            }
        }
        StatementKind::For { init, body, .. } => {
            let mut inner = locals.clone();
            for i in init {
                match i {
                    crate::ast::stmt::ForInit::Assign { lvalue, rvalue } => {
                        check_new_assignment(lvalue, rvalue, elab, ctx, &inner)?;
                        check_expr_for_abstract_new(rvalue, elab, ctx)?;
                    }
                    // `for (Abs a = new();;)` — the declaration form is
                    // judged like a statement-level `VarDecl`.
                    crate::ast::stmt::ForInit::VarDecl {
                        data_type,
                        name,
                        init,
                    } => {
                        inner.insert(name.name.clone(), (data_type.clone(), false));
                        check_expr_for_abstract_new(init, elab, ctx)?;
                        if expr_is_new(init)
                            && let Some(tn) = qualified_type_name(data_type)
                        {
                            reject_abstract_or_iface_type(&tn, elab, ctx, init.span)?;
                        }
                    }
                }
            }
            walk_stmt_for_class_new(body, elab, ctx, &mut inner)?;
        }
        StatementKind::Foreach { body, .. }
        | StatementKind::While { body, .. }
        | StatementKind::DoWhile { body, .. }
        | StatementKind::Repeat { body, .. }
        | StatementKind::Forever { body } => {
            walk_stmt_for_class_new(body, elab, ctx, &mut locals.clone())?;
        }
        StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
            let mut inner = locals.clone();
            for s in stmts {
                walk_stmt_for_class_new(s, elab, ctx, &mut inner)?;
            }
        }
        StatementKind::TimingControl { stmt, .. } | StatementKind::Wait { stmt, .. } => {
            walk_stmt_for_class_new(stmt, elab, ctx, &mut locals.clone())?;
        }
        StatementKind::Return(Some(e)) => {
            check_expr_for_abstract_new(e, elab, ctx)?;
            if expr_is_new(e)
                && let Some(tn) = ctx.return_type
            {
                reject_abstract_or_iface_type(tn, elab, ctx, e.span)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn resolve_typedef_alias<'a>(
    mut dt: &'a DataType,
    elab: &'a ElaboratedModule,
    sub_cls: &ElaboratedClass,
    anc_cls: &ElaboratedClass,
    unpacked: &mut Vec<&'a UnpackedDimension>,
) -> Option<&'a DataType> {
    for _ in 0..=8 {
        let DataType::TypeReference { name, dimensions, .. } = dt else {
            return Some(dt);
        };
        if !dimensions.is_empty() {
            return Some(dt);
        }
        if name.has_scope() {
            // §8.20, §26.3: an explicitly qualified package typedef is
            // the same type as when the declaring package uses its bare
            // name. Look up the complete key to avoid binding a homonym.
            if let Some(scope) = name.single_scope()
                && elab.packages.contains(&scope.name)
                && !name.has_specialized_scope()
                && let Some(target) = elab.typedef_types.get(&name.qualified())
                // A forward class declaration occupies the typedef table
                // with a void placeholder. Keep the class reference.
                && !matches!(target, DataType::Void(_))
            {
                if let Some(dims) = elab.typedef_unpacked_dims.get(&name.qualified()) {
                    unpacked.extend(dims);
                }
                dt = target;
                continue;
            }
            return Some(dt);
        }
        let tname = name.name.name.as_str();
        if sub_cls.type_param_names.iter().any(|p| p == tname)
            || anc_cls.type_param_names.iter().any(|p| p == tname)
        {
            return None;
        }
        if elab.classes.contains_key(tname) {
            return Some(dt);
        }
        dt = elab.typedef_types.get(tname)?;
        if let Some(dims) = elab.typedef_unpacked_dims.get(tname) {
            unpacked.extend(dims);
        }
    }
    None
}

fn normalized_atom_signing(
    kind: crate::ast::types::IntegerAtomType,
    signing: Option<crate::ast::types::Signing>,
) -> bool {
    use crate::ast::types::{IntegerAtomType, Signing};
    match signing {
        Some(Signing::Signed) => true,
        Some(Signing::Unsigned) => false,
        None => !matches!(kind, IntegerAtomType::Time),
    }
}

fn const_packed_dim_width(dim: &crate::ast::types::PackedDimension) -> Option<i64> {
    use crate::ast::expr::{NumberBase, NumberLiteral};
    use crate::ast::types::PackedDimension;
    let (l, r) = match dim {
        PackedDimension::Range { left, right, .. } => (left, right),
        _ => return None,
    };
    let li = match &l.kind {
        ExprKind::Number(bx_number)
            if matches!(&**bx_number, NumberLiteral::Integer { base: NumberBase::Decimal, .. }) => { let NumberLiteral::Integer {
            base: NumberBase::Decimal,
            value,
            ..
         } = &**bx_number else { unreachable!() }; value.parse::<i64>().ok()? },
        _ => return None,
    };
    let ri = match &r.kind {
        ExprKind::Number(bx_number1)
            if matches!(&**bx_number1, NumberLiteral::Integer { base: NumberBase::Decimal, .. }) => { let NumberLiteral::Integer {
            base: NumberBase::Decimal,
            value,
            ..
         } = &**bx_number1 else { unreachable!() }; value.parse::<i64>().ok()? },
        _ => return None,
    };
    Some((li - ri).abs() + 1)
}

fn types_compatible_for_override(
    elab: &ElaboratedModule,
    sub: (&DataType, &[UnpackedDimension]),
    anc: (&DataType, &[UnpackedDimension]),
    sub_cls: &ElaboratedClass,
    anc_cls: &ElaboratedClass,
    allow_covariant_class: bool,
) -> bool {
    let mut sub_dims: Vec<_> = sub.1.iter().collect();
    let mut anc_dims: Vec<_> = anc.1.iter().collect();
    let Some(s_dt) = resolve_typedef_alias(sub.0, elab, sub_cls, anc_cls, &mut sub_dims) else {
        return true;
    };
    let Some(a_dt) = resolve_typedef_alias(anc.0, elab, sub_cls, anc_cls, &mut anc_dims) else {
        return true;
    };
    // §6.22.1: retain each array layer, including dimensions on the
    // typedef's declarator. Fixed-size arrays must match both bounds.
    if sub_dims.len() != anc_dims.len() {
        return false;
    }
    for (&s, &a) in sub_dims.iter().zip(&anc_dims) {
        let bounds = |dim| const_unpacked_decl_bounds(
            std::slice::from_ref(dim),
            Some(&elab.parameters),
        );
        let matches = match (bounds(s), bounds(a)) {
            (Some(s), Some(a)) => s == a,
            (Some(_), None) => matches!(a, UnpackedDimension::Range { .. } | UnpackedDimension::Expression { .. }),
            (None, Some(_)) => matches!(s, UnpackedDimension::Range { .. } | UnpackedDimension::Expression { .. }),
            (None, None) => match (s, a) {
                (UnpackedDimension::Range { .. } | UnpackedDimension::Expression { .. },
                 UnpackedDimension::Range { .. } | UnpackedDimension::Expression { .. }) => true,
                _ => std::mem::discriminant(s) == std::mem::discriminant(a),
            },
        };
        if !matches {
            return false;
        }
    }
    let allow_covariant_class = allow_covariant_class && sub_dims.is_empty();
    use crate::ast::types::Signing;
    match (s_dt, a_dt) {
        (DataType::Implicit { .. }, _) | (_, DataType::Implicit { .. }) => true,
        (DataType::Void(_), DataType::Void(_)) => true,
        (DataType::Void(_), _) | (_, DataType::Void(_)) => false,
        (DataType::Real { kind: k1, .. }, DataType::Real { kind: k2, .. }) => k1 == k2,
        (DataType::Real { .. }, _) | (_, DataType::Real { .. }) => false,
        (DataType::Simple { kind: k1, .. }, DataType::Simple { kind: k2, .. }) => k1 == k2,
        (DataType::Simple { .. }, _) | (_, DataType::Simple { .. }) => false,
        (
            DataType::IntegerAtom {
                kind: k1,
                signing: s1,
                ..
            },
            DataType::IntegerAtom {
                kind: k2,
                signing: s2,
                ..
            },
        ) => k1 == k2 && normalized_atom_signing(*k1, *s1) == normalized_atom_signing(*k2, *s2),
        (
            DataType::IntegerVector {
                kind: k1,
                signing: s1,
                dimensions: d1,
                ..
            },
            DataType::IntegerVector {
                kind: k2,
                signing: s2,
                dimensions: d2,
                ..
            },
        ) => {
            let sg1 = matches!(s1, Some(Signing::Signed));
            let sg2 = matches!(s2, Some(Signing::Signed));
            if k1 != k2 || sg1 != sg2 || d1.len() != d2.len() {
                return false;
            }
            for (p1, p2) in d1.iter().zip(d2.iter()) {
                if let (Some(w1), Some(w2)) =
                    (const_packed_dim_width(p1), const_packed_dim_width(p2))
                {
                    if w1 != w2 {
                        return false;
                    }
                }
            }
            true
        }
        (
            DataType::TypeReference {
                name: n1,
                dimensions: d1,
                ..
            },
            DataType::TypeReference {
                name: n2,
                dimensions: d2,
                ..
            },
        ) => {
            if n1.has_scope() || n2.has_scope() || !d1.is_empty() || !d2.is_empty() {
                return true;
            }
            let c1 = n1.name.name.as_str();
            let c2 = n2.name.name.as_str();
            if !elab.classes.contains_key(c1) || !elab.classes.contains_key(c2) {
                return true;
            }
            if allow_covariant_class {
                super::member_visibility::class_is_or_extends(elab, c1, c2)
            } else {
                c1 == c2
            }
        }
        (DataType::IntegerAtom { .. }, _)
        | (_, DataType::IntegerAtom { .. })
        | (DataType::IntegerVector { .. }, _)
        | (_, DataType::IntegerVector { .. }) => false,
        (DataType::Struct(_), DataType::Struct(_)) | (DataType::Enum(_), DataType::Enum(_)) => true,
        (DataType::Struct(_), _)
        | (_, DataType::Struct(_))
        | (DataType::Enum(_), _)
        | (_, DataType::Enum(_)) => false,
        _ => true,
    }
}

/// Typedef names declared OUTSIDE any class — in a module/interface/program
/// (generate blocks included), a package, or `$unit`. Class-local typedefs
/// also land in the bare `elab.typedefs` table, so that table cannot tell
/// whether a name is visible to a class from its enclosing scopes.
pub(super) fn non_class_typedef_names(
    defs: &HashMap<String, Definition>,
    module: &Definition,
) -> HashSet<String> {
    fn items(its: &[ModuleItem], out: &mut HashSet<String>) {
        for it in its {
            match it {
                ModuleItem::TypedefDeclaration(t) => {
                    out.insert(t.name.name.clone());
                }
                ModuleItem::GenerateRegion(g) => items(&g.items, out),
                ModuleItem::GenerateIf(g) => g.branches.iter().for_each(|(_, b)| items(b, out)),
                ModuleItem::GenerateFor(g) => items(&g.items, out),
                ModuleItem::GenerateCase(g) => g.arms.iter().for_each(|a| items(&a.items, out)),
                ModuleItem::NestedModule(m) => items(&m.items, out),
                _ => {}
            }
        }
    }
    let mut out = HashSet::default();
    for def in defs.values().chain(std::iter::once(module)) {
        match def {
            Definition::Module(_) | Definition::Interface(_) | Definition::Program(_) => {
                items(def.items(), &mut out)
            }
            Definition::Package(p) => {
                for it in &p.items {
                    if let PackageItem::Typedef(t) = it {
                        out.insert(t.name.name.clone());
                    }
                }
            }
            Definition::Typedef(t) => {
                out.insert(t.name.name.clone());
            }
            _ => {}
        }
    }
    out
}

pub(super) fn validate_class_usage(
    elab: &ElaboratedModule,
    scope_typedefs: Option<&HashSet<String>>,
) -> Result<(), String> {
    // §8.13: cyclic class inheritance, extending an interface class with a
    // non-interface class, and extending a non-class typedef are illegal.
    for (cname, cls) in &elab.classes {
        let mut visited: HashSet<&str> = HashSet::default();
        visited.insert(cname.as_str());
        let mut cur = cls.extends.as_deref();
        while let Some(parent_name) = cur {
            if !visited.insert(parent_name) {
                return Err(span_error(
                    elab,
                    cls.span,
                    &format!(
                        "Circular class inheritance involving '{}' (IEEE 1800-2023 §8.13)",
                        cls.name
                    ),
                ));
            }
            cur = elab
                .classes
                .get(parent_name)
                .and_then(|p| p.extends.as_deref());
        }
        if let Some(ext) = &cls.extends {
            if !cls.is_interface
                && elab.classes.get(ext).is_some_and(|p| p.is_interface)
            {
                return Err(span_error(
                    elab,
                    cls.span,
                    &format!(
                        "Class '{}' cannot extend interface class '{}' (IEEE 1800-2023 §8.13, §8.26)",
                        cls.name, ext
                    ),
                ));
            }
            if !cls.type_param_names.iter().any(|tp| tp == ext)
                && !elab.classes.contains_key(ext)
            {
                let mut cur_t = elab.typedef_types.get(ext);
                let mut hops = 0;
                while let Some(dt) = cur_t {
                    hops += 1;
                    if hops > 16 {
                        break;
                    }
                    if let DataType::TypeReference { name, .. } = dt {
                        let target = name.name.name.as_str();
                        if elab.classes.contains_key(target)
                            || cls.type_param_names.iter().any(|tp| tp == target)
                        {
                            break;
                        }
                        if let Some(next) = elab.typedef_types.get(target) {
                            cur_t = Some(next);
                            continue;
                        }
                        break;
                    } else {
                        return Err(span_error(
                            elab,
                            cls.span,
                            &format!(
                                "Class '{}' extends non-class typedef '{}' (IEEE 1800-2023 §8.13)",
                                cls.name, ext
                            ),
                        ));
                    }
                }
            }
        }
    }
    // §8.26.4: `implements T` where T is a class type parameter is illegal.
    // §8.26.2: `implements C` where C is a non-interface class is illegal.
    for cls in elab.classes.values() {
        for imp in cls.implements.iter() {
            if cls.type_param_names.iter().any(|n| n == imp) {
                return Err(span_error(
                    elab,
                    cls.span,
                    &format!(
                        "Class '{}' cannot implement type parameter '{}'",
                        cls.name, imp
                    ),
                ));
            }
            if !cls.is_interface {
                let base = imp.split('#').next().unwrap_or(imp);
                if elab.classes.get(base).is_some_and(|b| !b.is_interface) {
                    return Err(span_error(
                        elab,
                        cls.span,
                        &format!(
                            "Class '{}' cannot implement non-interface class '{}' (IEEE 1800-2023 §8.26.2)",
                            cls.name, imp
                        ),
                    ));
                }
            }
        }
    }
    // §8.26.1–§8.26.3, §8.26.7: an interface class's body is restricted to
    // `pure virtual` method prototypes. Data properties, method bodies,
    // constraint blocks and covergroups (which elaborate to a property of
    // the same name, §19.3) are illegal, as are nested classes, an
    // `implements` clause, and `extends` to a non-interface class.
    for cls in elab.classes.values() {
        if !cls.is_interface {
            continue;
        }
        if let Some(ext) = &cls.extends {
            let base = ext.split('#').next().unwrap_or(ext);
            if !elab.classes.get(base).is_some_and(|p| p.is_interface) {
                return Err(span_error(
                    elab,
                    cls.span,
                    &format!(
                        "Interface class '{}' cannot extend non-interface class '{}' (IEEE 1800-2023 §8.26.2)",
                        cls.name, ext
                    ),
                ));
            }
        }
        // §8.26.2: an interface class's base list comes entirely from
        // `extends InterfaceA, InterfaceB, ...`; a literal `implements` clause
        // is rejected at parse time. The `implements` entries that survive here
        // are the multi-`extends` extra bases (legal), so none must be flagged.
        //
        // §8.26.1: data properties (and covergroups, which elaborate to a
        // property of the same name per §19.3) are illegal. Body
        // `localparam`/`parameter` constants are legal and appear in
        // `param_defaults`, so they are exempted.
        let param_names: std::collections::HashSet<&str> =
            cls.param_defaults.iter().map(|(n, _)| n.as_str()).collect();
        for pname in cls.property_order.iter() {
            if param_names.contains(pname.as_str()) {
                continue;
            }
            return Err(span_error(
                elab,
                cls.span,
                &format!(
                    "Property '{pname}' cannot be declared in interface class '{}' (IEEE 1800-2023 §8.26.1)",
                    cls.name
                ),
            ));
        }
        if !cls.constraints.is_empty() {
            let cname = cls.constraints.keys().next().map(|s| s.as_str()).unwrap_or("constraint");
            return Err(span_error(
                elab,
                cls.span,
                &format!(
                    "Constraint block '{cname}' cannot be declared in interface class '{}' (IEEE 1800-2023 §8.26.1)",
                    cls.name
                ),
            ));
        }
        for (mname, m) in cls.methods.iter() {
            // A legal interface-class method is a `pure virtual` prototype:
            // either `ClassMethodKind::PureVirtual` (a function) or a
            // task/function declaration carrying the `pure` qualifier
            // (e.g. `pure virtual task t();`). Anything else has a body or
            // lacks `pure`, hence illegal.
            let is_pure = matches!(m.kind, ClassMethodKind::PureVirtual(_))
                || m.qualifiers.contains(&ClassQualifier::Pure);
            if !is_pure {
                return Err(span_error(
                    elab,
                    cls.span,
                    &format!(
                        "Method '{mname}' of interface class '{}' must be pure virtual (IEEE 1800-2023 §8.26.1)",
                        cls.name
                    ),
                ));
            }
        }
    }
    // §8.26.6.1: multiple interface-class bases that declare the same
    // method name with conflicting return types cannot be satisfied by a
    // single concrete method. The bases of an interface class are its whole
    // `extends` list — the parser folds every base after the first into
    // `implements`, so guarding on `implements.len() >= 2` skipped
    // `interface class I3 extends I1, I2;` entirely. A method the class
    // itself redeclares resolves the conflict.
    for cls in elab.classes.values() {
        let mut bases: Vec<&str> = Vec::new();
        if cls.is_interface
            && let Some(ext) = &cls.extends
        {
            bases.push(ext.split('#').next().unwrap_or(ext));
        }
        bases.extend(cls.implements.iter().map(|i| i.as_str()));
        if bases.len() < 2 {
            continue;
        }
        // Return type per method name, gathered through each base's own
        // extends chain (a base's redeclaration hides its ancestors').
        fn gather_methods(
            elab: &ElaboratedModule,
            name: &str,
            seen: &mut HashSet<String>,
            hidden: &HashSet<String>,
            out: &mut HashMap<String, String>,
        ) -> Result<(), String> {
            if !seen.insert(name.to_string()) {
                return Ok(());
            }
            let Some(iface) = elab.classes.get(name) else {
                return Ok(());
            };
            for (mname, m) in iface.methods.iter() {
                if hidden.contains(mname) {
                    continue;
                }
                let ret = match &m.kind {
                    ClassMethodKind::Function(f)
                    | ClassMethodKind::PureVirtual(f)
                    | ClassMethodKind::Extern(f) => {
                        let r = data_type_kind_name(&f.return_type);
                        // A return type naming the base's own type parameter
                        // is resolved by the specialization the subclass
                        // extends (`ic1#(int)` makes `T get()` an `int
                        // get()`), which the bare base name no longer
                        // records; it conflicts with nothing here.
                        if iface.type_param_names.iter().any(|t| r == format!("tref:{t}")) {
                            "*".to_string()
                        } else {
                            r
                        }
                    }
                    ClassMethodKind::Task(_) => "task".to_string(),
                };
                match out.get(mname) {
                    Some(prev) if prev != &ret && prev != "*" && ret != "*" => {
                        return Err(mname.clone());
                    }
                    None => {
                        out.insert(mname.clone(), ret);
                    }
                    Some(prev) if prev == "*" && ret != "*" => {
                        out.insert(mname.clone(), ret);
                    }
                    _ => {}
                }
            }
            let mut sub: Vec<&str> = Vec::new();
            if iface.is_interface
                && let Some(ext) = &iface.extends
            {
                sub.push(ext.split('#').next().unwrap_or(ext));
            }
            sub.extend(iface.implements.iter().map(|i| i.as_str()));
            // §8.26.6.1. A redeclaration hides ancestors only on this
            // inheritance path. A sibling may still expose those methods.
            let mut hidden = hidden.clone();
            hidden.extend(iface.methods.keys().cloned());
            for b in sub {
                gather_methods(elab, b, seen, &hidden, out)?;
            }
            seen.remove(name);
            Ok(())
        }
        let mut seen_methods: HashMap<String, String> = HashMap::default();
        let mut hidden = HashSet::default();
        if cls.is_interface {
            hidden.extend(cls.methods.keys().cloned());
        }
        for base in bases {
            let mut seen_classes = HashSet::default();
            if let Err(mname) = gather_methods(elab, base, &mut seen_classes, &hidden, &mut seen_methods)
            {
                return Err(span_error(
                    elab,
                    cls.span,
                    &format!(
                        "Class '{}' has conflicting return types for inherited method '{}' (IEEE 1800-2023 §8.26.6.1)",
                        cls.name, mname
                    ),
                ));
            }
        }
    }
    // §8.26.6.2: an interface class that inherits one typedef or parameter
    // name from two different base classes must declare that name itself.
    // The parser checks the same-file, strict-mode form; this elaboration
    // check covers bases from packages and other files too. A name reaching
    // the class through one common ancestor (a diamond) has one origin and
    // is legal; the nearest declaration in each base chain is the origin.
    for cls in elab.classes.values() {
        if !cls.is_interface {
            continue;
        }
        let mut bases: Vec<&str> = Vec::new();
        if let Some(ext) = &cls.extends {
            bases.push(ext.split('#').next().unwrap_or(ext));
        }
        bases.extend(cls.implements.iter().map(|i| i.as_str()));
        if bases.len() < 2 {
            continue;
        }
        fn own_names(cls: &ElaboratedClass) -> Vec<&str> {
            // A module-nested class's typedefs are recorded qualified
            // (`ic3::T`); the inherited name is the leaf.
            fn leaf(n: &str) -> &str {
                n.rsplit("::").next().unwrap_or(n)
            }
            cls.typedef_names
                .iter()
                .map(|n| leaf(n))
                .chain(cls.typedef_targets.keys().map(|n| leaf(n)))
                .chain(cls.param_defaults.iter().map(|(n, _)| leaf(n)))
                .chain(cls.type_param_names.iter().map(|n| leaf(n)))
                .collect()
        }
        fn inherited_names(
            elab: &ElaboratedModule,
            name: &str,
            seen: &mut HashSet<String>,
            out: &mut HashMap<String, String>,
        ) {
            if !seen.insert(name.to_string()) {
                return;
            }
            let Some(iface) = elab.classes.get(name) else {
                return;
            };
            for n in own_names(iface) {
                out.entry(n.to_string())
                    .or_insert_with(|| iface.name.clone());
            }
            let mut sub: Vec<&str> = Vec::new();
            if let Some(ext) = &iface.extends {
                sub.push(ext.split('#').next().unwrap_or(ext));
            }
            sub.extend(iface.implements.iter().map(|i| i.as_str()));
            for b in sub {
                inherited_names(elab, b, seen, out);
            }
        }
        let own: HashSet<&str> = own_names(cls).into_iter().collect();
        let mut origin: HashMap<String, String> = HashMap::default();
        for base in bases {
            let mut per_base: HashMap<String, String> = HashMap::default();
            let mut seen_classes = HashSet::default();
            inherited_names(elab, base, &mut seen_classes, &mut per_base);
            for (n, from) in per_base {
                if own.contains(n.as_str()) {
                    continue;
                }
                match origin.get(&n) {
                    Some(prev) if prev != &from => {
                        return Err(span_error(
                            elab,
                            cls.span,
                            &format!(
                                "Interface class '{}' inherits '{}' from '{}' and '{}' and must declare it itself (IEEE 1800-2023 §8.26.6.2)",
                                cls.name, n, prev, from
                            ),
                        ));
                    }
                    None => {
                        origin.insert(n, from);
                    }
                    _ => {}
                }
            }
        }
    }
    // §8.19: `static const` class properties must be initialized at declaration.
    for cls in elab.classes.values() {
        for (pname, sig) in cls.properties.iter() {
            if sig.is_const
                && cls.static_properties.contains(pname)
                && cls.property_types.contains_key(pname)
                && !cls.param_defaults.iter().any(|(n, _)| n == pname)
                && !cls.property_inits.contains_key(pname)
            {
                return Err(span_error(
                    elab,
                    cls.span,
                    &format!(
                        "Static const property '{}::{}' must be initialized at declaration (IEEE 1800-2023 §8.19)",
                        cls.name, pname
                    ),
                ));
            }
        }
    }

    // §8.17 Note 1: a subclass cannot extend a class whose nearest superclass
    // constructor is `local` (unless the subclass is lexically nested inside it).
    for cls in elab.classes.values() {
        let mut cur = cls.extends.clone();
        let mut guard = 0;
        while let Some(anc_name) = cur {
            guard += 1;
            if guard > 64 {
                break;
            }
            let Some(anc) = elab.classes.get(&anc_name) else {
                break;
            };
            if let Some(ctor) = anc.methods.get("new") {
                if ctor.qualifiers.contains(&ClassQualifier::Local)
                    && !super::member_visibility::class_is_nested_inside(elab, &cls.name, &anc_name)
                {
                    return Err(span_error(
                        elab,
                        cls.span,
                        &format!(
                            "Class '{}' cannot extend class '{}' whose constructor is `local` (IEEE 1800-2023 §8.17)",
                            cls.name, anc_name
                        ),
                    ));
                }
                break;
            }
            cur = anc.extends.clone();
        }
    }

    // §8.20: virtual method override signature compatibility.
    for cls in elab.classes.values() {
        for (mname, m) in cls.methods.iter() {
            if mname == "new" {
                continue;
            }
            let mut nearest_anc: Option<(&ElaboratedClass, &crate::ast::decl::ClassMethod)> = None;
            let mut any_virtual = false;
            let mut cur = cls.extends.as_deref();
            let mut guard = 0;
            while let Some(anc_name) = cur {
                guard += 1;
                if guard > 64 {
                    break;
                }
                let Some(anc) = elab.classes.get(anc_name) else {
                    break;
                };
                if let Some(am) = anc.methods.get(mname) {
                    if nearest_anc.is_none() {
                        nearest_anc = Some((anc, am));
                    }
                    if method_is_virtual(am) {
                        any_virtual = true;
                        break;
                    }
                }
                cur = anc.extends.as_deref();
            }
            let Some((anc_cls, anc_m)) = nearest_anc else {
                continue;
            };
            if !any_virtual {
                continue;
            }
            // Emit every §8.20 override-mismatch diagnostic at the offending
            // method's own span (not the enclosing class span) so the
            // negative class tests can pointer-match the exact construct.
            let override_err = |msg: String| Err(span_error(elab, m.span, &msg));
            match (&m.kind, &anc_m.kind) {
                (
                    ClassMethodKind::Function(sf)
                    | ClassMethodKind::PureVirtual(sf)
                    | ClassMethodKind::Extern(sf),
                    ClassMethodKind::Function(af)
                    | ClassMethodKind::PureVirtual(af)
                    | ClassMethodKind::Extern(af),
                ) => {
                    if sf.ports.len() != af.ports.len() {
                        return override_err(format!(
                            "Virtual method override '{}::{}' port count ({}) does not match '{}::{}' ({}) (IEEE 1800-2023 §8.20)",
                            cls.name,
                            mname,
                            sf.ports.len(),
                            anc_cls.name,
                            mname,
                            af.ports.len()
                        ));
                    }
                    if !types_compatible_for_override(
                        elab,
                        (&sf.return_type, &[]),
                        (&af.return_type, &[]),
                        cls,
                        anc_cls,
                        true,
                    ) {
                        return override_err(format!(
                            "Virtual method override '{}::{}' return type is incompatible with '{}::{}' (IEEE 1800-2023 §8.20)",
                            cls.name, mname, anc_cls.name, mname
                        ));
                    }
                    for (sp, ap) in sf.ports.iter().zip(af.ports.iter()) {
                        if sp.direction != ap.direction {
                            return override_err(format!(
                                "Virtual method override '{}::{}' argument '{}' direction differs from '{}::{}' (IEEE 1800-2023 §8.20)",
                                cls.name, mname, sp.name.name, anc_cls.name, mname
                            ));
                        }
                        if !sp.name.name.is_empty()
                            && !ap.name.name.is_empty()
                            && !sp.name.name.starts_with("__arg")
                            && !ap.name.name.starts_with("__arg")
                            && sp.name.name != ap.name.name
                        {
                            return override_err(format!(
                                "Virtual method override '{}::{}' argument name '{}' differs from '{}::{}' formal '{}' (IEEE 1800-2023 §8.20)",
                                cls.name, mname, sp.name.name, anc_cls.name, mname, ap.name.name
                            ));
                        }
                        if !types_compatible_for_override(
                            elab,
                            (&sp.data_type, &sp.dimensions),
                            (&ap.data_type, &ap.dimensions),
                            cls,
                            anc_cls,
                            false,
                        ) {
                            return override_err(format!(
                                "Virtual method override '{}::{}' argument '{}' type is incompatible with '{}::{}' (IEEE 1800-2023 §8.20)",
                                cls.name, mname, sp.name.name, anc_cls.name, mname
                            ));
                        }
                        if sp.default.is_some() != ap.default.is_some() {
                            return override_err(format!(
                                "Virtual method override '{}::{}' argument '{}' {} a default value compared to '{}::{}' (IEEE 1800-2023 §8.20)",
                                cls.name,
                                mname,
                                sp.name.name,
                                if sp.default.is_some() { "adds" } else { "drops" },
                                anc_cls.name,
                                mname
                            ));
                        }
                    }
                }
                (ClassMethodKind::Task(st), ClassMethodKind::Task(at)) => {
                    if st.ports.len() != at.ports.len() {
                        return override_err(format!(
                            "Virtual task override '{}::{}' port count ({}) does not match '{}::{}' ({}) (IEEE 1800-2023 §8.20)",
                            cls.name,
                            mname,
                            st.ports.len(),
                            anc_cls.name,
                            mname,
                            at.ports.len()
                        ));
                    }
                    for (sp, ap) in st.ports.iter().zip(at.ports.iter()) {
                        if sp.direction != ap.direction {
                            return override_err(format!(
                                "Virtual task override '{}::{}' argument '{}' direction differs from '{}::{}' (IEEE 1800-2023 §8.20)",
                                cls.name, mname, sp.name.name, anc_cls.name, mname
                            ));
                        }
                        if !sp.name.name.is_empty()
                            && !ap.name.name.is_empty()
                            && !sp.name.name.starts_with("__arg")
                            && !ap.name.name.starts_with("__arg")
                            && sp.name.name != ap.name.name
                        {
                            return override_err(format!(
                                "Virtual task override '{}::{}' argument name '{}' differs from '{}::{}' formal '{}' (IEEE 1800-2023 §8.20)",
                                cls.name, mname, sp.name.name, anc_cls.name, mname, ap.name.name
                            ));
                        }
                        if !types_compatible_for_override(
                            elab,
                            (&sp.data_type, &sp.dimensions),
                            (&ap.data_type, &ap.dimensions),
                            cls,
                            anc_cls,
                            false,
                        ) {
                            return override_err(format!(
                                "Virtual task override '{}::{}' argument '{}' type is incompatible with '{}::{}' (IEEE 1800-2023 §8.20)",
                                cls.name, mname, sp.name.name, anc_cls.name, mname
                            ));
                        }
                        if sp.default.is_some() != ap.default.is_some() {
                            return override_err(format!(
                                "Virtual task override '{}::{}' argument '{}' {} a default value compared to '{}::{}' (IEEE 1800-2023 §8.20)",
                                cls.name,
                                mname,
                                sp.name.name,
                                if sp.default.is_some() { "adds" } else { "drops" },
                                anc_cls.name,
                                mname
                            ));
                        }
                    }
                }
                _ => {
                    return override_err(format!(
                        "Virtual method override '{}::{}' mismatches function/task kind of '{}::{}' (IEEE 1800-2023 §8.20)",
                        cls.name, mname, anc_cls.name, mname
                    ));
                }
            }
        }
    }

    // §8.21: non-virtual, non-interface classes must implement all inherited
    // `pure virtual` methods (from `extends` and `implements`).
    for cls in elab.classes.values() {
        if cls.is_virtual || cls.is_interface {
            continue;
        }
        let mut pure_methods: Vec<String> = Vec::new();
        let mut seen_pure: HashSet<String> = HashSet::default();
        let mut collect_pure = |c: &ElaboratedClass| {
            for (mname, m) in c.methods.iter() {
                if matches!(m.kind, ClassMethodKind::PureVirtual(_))
                    && seen_pure.insert(mname.clone())
                {
                    pure_methods.push(mname.clone());
                }
            }
        };
        collect_pure(cls);
        let mut queue: Vec<String> = Vec::new();
        let mut visited: HashSet<String> = HashSet::default();
        visited.insert(cls.name.clone());
        if let Some(ext) = &cls.extends {
            queue.push(ext.clone());
        }
        for imp in cls.implements.iter() {
            queue.push(imp.clone());
        }
        let mut guard = 0;
        while let Some(cname) = queue.pop() {
            guard += 1;
            if guard > 128 || !visited.insert(cname.clone()) {
                continue;
            }
            let base = cname.split('#').next().unwrap_or(&cname);
            let Some(c) = elab.classes.get(&cname).or_else(|| elab.classes.get(base)) else {
                continue;
            };
            collect_pure(c);
            if let Some(ext) = &c.extends {
                queue.push(ext.clone());
            }
            for imp in c.implements.iter() {
                queue.push(imp.clone());
            }
        }
        for mname in pure_methods {
            let mut implemented = false;
            let mut cur = Some(cls.name.as_str());
            let mut guard = 0;
            while let Some(cname) = cur {
                guard += 1;
                if guard > 64 {
                    break;
                }
                let base = cname.split('#').next().unwrap_or(cname);
                let Some(c) = elab.classes.get(cname).or_else(|| elab.classes.get(base)) else {
                    break;
                };
                if let Some(m) = c.methods.get(&mname) {
                    if !matches!(m.kind, ClassMethodKind::PureVirtual(_)) {
                        implemented = true;
                    }
                    break;
                }
                cur = c.extends.as_deref();
            }
            if !implemented {
                return Err(span_error(
                    elab,
                    cls.span,
                    &format!(
                        "Concrete class '{}' does not implement pure virtual method '{}' (IEEE 1800-2023 §8.21)",
                        cls.name, mname
                    ),
                ));
            }
        }
    }

    // §8.26, §8.26.2, §8.26.7: a concrete or virtual class implementing an
    // interface class must declare every interface method (or inherit it, or
    // re-declare it pure virtual in a virtual class), and any concrete
    // implementation of an interface method must be virtual.
    for cls in elab.classes.values() {
        if cls.is_interface {
            continue;
        }
        let mut iface_methods: Vec<String> = Vec::new();
        let mut seen_iface_m: HashSet<String> = HashSet::default();
        let mut queue: Vec<String> = Vec::new();
        let mut visited: HashSet<String> = HashSet::default();
        for imp in cls.implements.iter() {
            queue.push(imp.clone());
        }
        let mut cur_ext = cls.extends.as_deref();
        let mut eguard = 0;
        while let Some(cname) = cur_ext {
            eguard += 1;
            if eguard > 64 {
                break;
            }
            let base = cname.split('#').next().unwrap_or(cname);
            let Some(c) = elab.classes.get(cname).or_else(|| elab.classes.get(base)) else {
                break;
            };
            for imp in c.implements.iter() {
                queue.push(imp.clone());
            }
            cur_ext = c.extends.as_deref();
        }
        let mut iguard = 0;
        while let Some(cname) = queue.pop() {
            iguard += 1;
            if iguard > 128 || !visited.insert(cname.clone()) {
                continue;
            }
            let base = cname.split('#').next().unwrap_or(&cname);
            let Some(c) = elab.classes.get(&cname).or_else(|| elab.classes.get(base)) else {
                continue;
            };
            if c.is_interface {
                for mname in c.methods.keys() {
                    if seen_iface_m.insert(mname.clone()) {
                        iface_methods.push(mname.clone());
                    }
                }
            }
            if let Some(ext) = &c.extends {
                queue.push(ext.clone());
            }
            for imp in c.implements.iter() {
                queue.push(imp.clone());
            }
        }
        for mname in iface_methods {
            let mut found_concrete = false;
            let mut found_any = false;
            let mut any_virtual = false;
            let mut cur = Some(cls.name.as_str());
            let mut cguard = 0;
            while let Some(cname) = cur {
                cguard += 1;
                if cguard > 64 {
                    break;
                }
                let base = cname.split('#').next().unwrap_or(cname);
                let Some(c) = elab.classes.get(cname).or_else(|| elab.classes.get(base)) else {
                    break;
                };
                if let Some(m) = c.methods.get(&mname) {
                    found_any = true;
                    if method_is_virtual(m) {
                        any_virtual = true;
                    }
                    if !matches!(m.kind, ClassMethodKind::PureVirtual(_)) {
                        found_concrete = true;
                    }
                }
                cur = c.extends.as_deref();
            }
            if cls.is_virtual && !found_any {
                return Err(span_error(
                    elab,
                    cls.span,
                    &format!(
                        "Virtual class '{}' leaves interface method '{}' undeclared (IEEE 1800-2023 §8.26.7)",
                        cls.name, mname
                    ),
                ));
            }
            if found_concrete && !any_virtual {
                return Err(span_error(
                    elab,
                    cls.span,
                    &format!(
                        "Class '{}' implements interface method '{}' without 'virtual' (IEEE 1800-2023 §8.26.2)",
                        cls.name, mname
                    ),
                ));
            }
        }
    }

    // §8.26.8: default argument values on interface class methods must be constant expressions.
    for cls in elab.classes.values() {
        if !cls.is_interface {
            continue;
        }
        for (mname, m) in cls.methods.iter() {
            let ports = match &m.kind {
                ClassMethodKind::Function(f)
                | ClassMethodKind::PureVirtual(f)
                | ClassMethodKind::Extern(f) => &f.ports,
                ClassMethodKind::Task(t) => &t.ports,
            };
            for p in ports {
                if let Some(def) = &p.default
                    && !iface_default_is_const(def, cls, elab)
                {
                    return Err(span_error(
                        elab,
                        p.span,
                        &format!(
                            "Interface class '{}' method '{}' argument '{}' default value must be a constant expression (IEEE 1800-2023 §8.26.8)",
                            cls.name, mname, p.name.name
                        ),
                    ));
                }
            }
        }
    }

    // §8.21/§8.26.5: reject instantiating an abstract or interface class.
    for ib in elab.initial_blocks.iter().chain(&elab.program_initial_blocks) {
        let mut locals = HashMap::default();
        walk_stmt_for_class_new(&ib.stmt, elab, NewCheckCtx::NONE, &mut locals)?;
    }
    for ab in &elab.always_blocks {
        let mut locals = HashMap::default();
        walk_stmt_for_class_new(&ab.stmt, elab, NewCheckCtx::NONE, &mut locals)?;
    }
    for p in &elab.pending_initial {
        let mut locals = HashMap::default();
        walk_stmt_for_class_new(&p.source, elab, NewCheckCtx::NONE, &mut locals)?;
    }
    for p in &elab.pending_always {
        let mut locals = HashMap::default();
        walk_stmt_for_class_new(&p.source, elab, NewCheckCtx::NONE, &mut locals)?;
    }
    for f in elab.functions.values() {
        let mut locals = HashMap::default();
        for p in &f.ports {
            locals.insert(
                p.name.name.clone(),
                (p.data_type.clone(), !p.dimensions.is_empty()),
            );
        }
        let ret = qualified_type_name(&f.return_type);
        let ctx = NewCheckCtx {
            return_type: ret.as_deref(),
            ..NewCheckCtx::NONE
        };
        for s in &f.items {
            walk_stmt_for_class_new(s, elab, ctx, &mut locals)?;
        }
    }
    for t in elab.tasks.values() {
        let mut locals = HashMap::default();
        for p in &t.ports {
            locals.insert(
                p.name.name.clone(),
                (p.data_type.clone(), !p.dimensions.is_empty()),
            );
        }
        for s in &t.items {
            walk_stmt_for_class_new(s, elab, NewCheckCtx::NONE, &mut locals)?;
        }
    }
    for (class_key, cls) in &elab.classes {
        // A property initializer is not a virtual method: `static Abs s =
        // new();` (or an instance property of abstract type) creates the
        // abstract object unconditionally, so it is judged here, never
        // deferred to run time.
        let prop_ctx = NewCheckCtx {
            class_key: Some(class_key),
            defer_to_runtime: false,
            return_type: None,
        };
        for (prop, init) in cls.property_inits.iter() {
            if let Some(explicit) = expr_explicit_new_class(init) {
                reject_abstract_or_iface_type(&explicit, elab, prop_ctx, init.span)?;
            } else if expr_is_new(init)
                && let Some(tn) = cls
                    .property_types
                    .get(prop)
                    .and_then(qualified_type_name)
            {
                reject_abstract_or_iface_type(&tn, elab, prop_ctx, init.span)?;
            }
        }
        for (mname, m) in cls.methods.iter() {
            // Only a non-static virtual method can be overridden by the
            // concrete subclass whose factory registration the abstract
            // class's own `create()` serves (§8.21); a static or
            // non-virtual method, and the constructor, create the abstract
            // object whenever they run. The method must also RETURN the
            // class or an ancestor of it — the factory shape (UVM's
            // `create()` returns `uvm_object`). A virtual method with
            // any other return type (or a task) that news the abstract
            // class is not registering a factory, so it is judged here.
            let virtual_factory_candidate = method_is_virtual(m)
                && !m.qualifiers.contains(&ClassQualifier::Static)
                && mname != "new";
            let ctx = NewCheckCtx {
                class_key: Some(class_key),
                defer_to_runtime: false,
                return_type: None,
            };
            match &m.kind {
                ClassMethodKind::Function(f) => {
                    let ret = qualified_type_name(&f.return_type);
                    let returns_self_or_ancestor =
                        ret.as_deref().is_some_and(|tn| {
                            let Some(target) = resolve_new_target(tn, elab, ctx)
                            else {
                                return false;
                            };
                            let mut cur = Some(cls);
                            for _ in 0..64 {
                                let Some(c) = cur else { break };
                                if std::sync::Arc::ptr_eq(c, target) {
                                    return true;
                                }
                                cur = c
                                    .extends
                                    .as_deref()
                                    .and_then(|e| elab.classes.get(e));
                            }
                            false
                        });
                    let ctx = NewCheckCtx {
                        defer_to_runtime: virtual_factory_candidate
                            && returns_self_or_ancestor,
                        return_type: ret.as_deref(),
                        ..ctx
                    };
                    let mut locals = HashMap::default();
                    for p in &f.ports {
                        locals.insert(
                            p.name.name.clone(),
                            (p.data_type.clone(), !p.dimensions.is_empty()),
                        );
                    }
                    for s in &f.items {
                        walk_stmt_for_class_new(s, elab, ctx, &mut locals)?;
                    }
                }
                ClassMethodKind::Task(t) => {
                    let mut locals = HashMap::default();
                    for p in &t.ports {
                        locals.insert(
                            p.name.name.clone(),
                            (p.data_type.clone(), !p.dimensions.is_empty()),
                        );
                    }
                    for s in &t.items {
                        walk_stmt_for_class_new(s, elab, ctx, &mut locals)?;
                    }
                }
                _ => {}
            }
        }
    }

    // §8.26.3: typedefs declared in an interface class are NOT inherited by
    // classes that implement it. Flag a method signature that references a
    // bare typedef that only exists inside an implemented interface class.
    for cls in elab.classes.values() {
        // §8.26.2/§8.26.3: an interface class INHERITS its extended bases'
        // typedefs (the parser folds bases after the first into
        // `implements`); only a concrete class's implemented-interface
        // typedefs stay out of scope.
        if cls.is_interface || cls.implements.is_empty() {
            continue;
        }
        // Gather typedef names contributed only by implemented interfaces.
        let mut iface_only_typedefs: HashSet<String> = HashSet::default();
        for iname in cls.implements.iter() {
            if let Some(iface) = elab.classes.get(iname) {
                for t in iface.typedef_names.iter() {
                    iface_only_typedefs.insert(t.clone());
                }
            }
        }
        // Remove anything the class itself (or its extends chain) defines,
        // plus names reachable through module-level typedefs.
        for t in cls.typedef_names.iter() {
            iface_only_typedefs.remove(t);
        }
        let mut cur = cls.extends.clone();
        let mut guard = 0;
        while let Some(base) = cur {
            guard += 1;
            if guard > 32 {
                break;
            }
            if let Some(b) = elab.classes.get(&base) {
                for t in b.typedef_names.iter() {
                    iface_only_typedefs.remove(t);
                }
                cur = b.extends.clone();
            } else {
                break;
            }
        }
        match scope_typedefs {
            Some(names) => iface_only_typedefs.retain(|t| !names.contains(t)),
            None => {
                for t in elab.typedefs.keys() {
                    iface_only_typedefs.remove(t);
                }
            }
        }
        if iface_only_typedefs.is_empty() {
            continue;
        }
        for m in cls.methods.values() {
            let func = match &m.kind {
                ClassMethodKind::Function(f)
                | ClassMethodKind::PureVirtual(f)
                | ClassMethodKind::Extern(f) => Some(f),
                _ => None,
            };
            if let Some(f) = func {
                for p in &f.ports {
                    if let DataType::TypeReference { name, .. } = &p.data_type {
                        if name.has_scope() {
                            continue;
                        }
                        if iface_only_typedefs.contains(&name.name.name) {
                            return Err(span_error(
                                elab,
                                cls.span,
                                &format!(
                                    "Class '{}' method '{}' references type '{}' — typedefs from implemented interfaces are not inherited",
                                    cls.name, f.name.name.name, name.name.name
                                ),
                            ));
                        }
                    }
                }
            }
        }
    }

    // §18.6.3, §18.8, §18.9: `randomize`, `rand_mode`, and `constraint_mode`
    // are built-in methods and cannot be overridden by a user class.
    const RESERVED_METHODS: &[&str] = &["randomize", "rand_mode", "constraint_mode"];
    for cls in elab.classes.values() {
        for reserved in RESERVED_METHODS {
            if cls.methods.contains_key(*reserved) {
                return Err(span_error(
                    elab,
                    cls.span,
                    &format!("Class '{}' cannot override built-in method '{}'", cls.name, reserved),
                ));
            }
        }
    }

    // §18.5.1: `extern constraint c;` must be accompanied by an out-of-class
    // definition `constraint ClassName::c { ... }`.
    for cls in elab.classes.values() {
        for (cname, con) in cls.constraints.iter() {
            if con.is_extern && !con.has_body {
                let defined = elab
                    .out_of_class_constraints
                    .contains(&(cls.name.clone(), cname.clone()));
                if !defined {
                    return Err(span_error(
                        elab,
                        cls.span,
                        &format!(
                            "Class '{}' declares extern constraint '{}' with no external definition",
                            cls.name, cname
                        ),
                    ));
                }
            }
        }
    }

    // §18.5.4, §18.5.10, §18.5.14: randc variables cannot appear in dist
    // expressions, solve..before lists, or soft constraints.
    for cls in elab.classes.values() {
        for con in cls.constraints.values() {
            for item in &con.items {
                check_randc_restrictions(item, &cls.randc_properties, &cls.name, cls.span)?;
            }
        }
    }

    Ok(())
}

fn check_randc_restrictions(
    item: &ConstraintItem,
    randc: &HashSet<String>,
    cls: &str,
    span: Span,
) -> Result<(), String> {
    if randc.is_empty() {
        return Ok(());
    }
    match item {
        ConstraintItem::Inside {
            expr,
            is_dist: true,
            ..
        } => {
            if let Some(n) = simple_expr_name(expr) {
                if randc.contains(&n) {
                    return Err(crate::elaborate::tls_span_error(
                        span,
                        &format!("Class '{}': dist constraint cannot be applied to randc variable '{}'", cls, n),
                    ));
                }
            }
        }
        ConstraintItem::Solve { before, after, .. } => {
            for id in before.iter().chain(after.iter()) {
                if randc.contains(&id.name) {
                    return Err(crate::elaborate::tls_span_error(
                        span,
                        &format!("Class '{}': randc variable '{}' cannot appear in solve..before", cls, id.name),
                    ));
                }
            }
        }
        ConstraintItem::Soft(inner) => {
            collect_soft_randc(inner, randc, cls, span)?;
        }
        ConstraintItem::Block(items) => {
            for i in items {
                check_randc_restrictions(i, randc, cls, span)?;
            }
        }
        ConstraintItem::Implication { constraint, .. } => {
            check_randc_restrictions(constraint, randc, cls, span)?;
        }
        ConstraintItem::IfElse {
            then_item,
            else_item,
            ..
        } => {
            check_randc_restrictions(then_item, randc, cls, span)?;
            if let Some(e) = else_item {
                check_randc_restrictions(e, randc, cls, span)?;
            }
        }
        ConstraintItem::Foreach { item, .. } => {
            check_randc_restrictions(item, randc, cls, span)?;
        }
        _ => {}
    }
    Ok(())
}

fn collect_soft_randc(
    item: &ConstraintItem,
    randc: &HashSet<String>,
    cls: &str,
    span: Span,
) -> Result<(), String> {
    // Any randc variable referenced inside a soft constraint is illegal.
    let mut names: HashSet<String> = HashSet::default();
    collect_constraint_idents(item, &mut names);
    for n in &names {
        if randc.contains(n) {
            return Err(crate::elaborate::tls_span_error(
                span,
                &format!("Class '{}': soft constraint cannot reference randc variable '{}'", cls, n),
            ));
        }
    }
    Ok(())
}

fn collect_constraint_idents(item: &ConstraintItem, out: &mut HashSet<String>) {
    match item {
        ConstraintItem::Expr(e) => collect_expr_idents(e, out),
        ConstraintItem::Inside { expr, range, .. } => {
            collect_expr_idents(expr, out);
            for r in range {
                match r {
                    ConstraintRange::Value(v) => collect_expr_idents(v, out),
                    ConstraintRange::Range { lo, hi } => {
                        collect_expr_idents(lo, out);
                        collect_expr_idents(hi, out);
                    }
                }
            }
        }
        ConstraintItem::Implication {
            condition,
            constraint,
            ..
        } => {
            collect_expr_idents(condition, out);
            collect_constraint_idents(constraint, out);
        }
        ConstraintItem::IfElse {
            condition,
            then_item,
            else_item,
            ..
        } => {
            collect_expr_idents(condition, out);
            collect_constraint_idents(then_item, out);
            if let Some(e) = else_item {
                collect_constraint_idents(e, out);
            }
        }
        ConstraintItem::Foreach { item, .. } => collect_constraint_idents(item, out),
        ConstraintItem::Soft(inner) => collect_constraint_idents(inner, out),
        ConstraintItem::Unique { exprs, .. } => {
            for e in exprs {
                collect_expr_idents(e, out);
            }
        }
        ConstraintItem::Block(items) => {
            for i in items {
                collect_constraint_idents(i, out);
            }
        }
        ConstraintItem::Solve { .. } => {}
        ConstraintItem::DisableSoft { expr, .. } => collect_expr_idents(expr, out),
    }
}

pub(super) fn collect_expr_idents(expr: &Expression, out: &mut HashSet<String>) {
    use crate::ast::expr::ExprKind;
    match &expr.kind {
        ExprKind::Ident(bx_ident3) => { let h = &**bx_ident3;
            if let Some(s) = h.path.first() {
                out.insert(s.name.name.clone());
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_expr_idents(left, out);
            collect_expr_idents(right, out);
        }
        ExprKind::Unary { operand, .. } => collect_expr_idents(operand, out),
        ExprKind::Paren(e) => collect_expr_idents(e, out),
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => {
            collect_expr_idents(condition, out);
            collect_expr_idents(then_expr, out);
            collect_expr_idents(else_expr, out);
        }
        _ => {}
    }
}

fn iface_default_is_const(
    expr: &Expression,
    cls: &ElaboratedClass,
    elab: &ElaboratedModule,
) -> bool {
    use crate::ast::expr::ExprKind;
    match &expr.kind {
        ExprKind::Number(_) | ExprKind::StringLiteral(_) | ExprKind::Null => true,
        ExprKind::Paren(e) | ExprKind::Unary { operand: e, .. } => {
            iface_default_is_const(e, cls, elab)
        }
        ExprKind::Binary { left, right, .. } => {
            iface_default_is_const(left, cls, elab) && iface_default_is_const(right, cls, elab)
        }
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => {
            iface_default_is_const(condition, cls, elab)
                && iface_default_is_const(then_expr, cls, elab)
                && iface_default_is_const(else_expr, cls, elab)
        }
        ExprKind::Concatenation(xs) => xs.iter().all(|x| iface_default_is_const(x, cls, elab)),
        ExprKind::Replication(r) => {
            iface_default_is_const(&r.count, cls, elab)
                && r.exprs.iter().all(|x| iface_default_is_const(x, cls, elab))
        }
        ExprKind::Ident(h) => {
            if h.path.len() >= 2 && h.path[1..].iter().all(|s| s.scoped) {
                true
            } else if h.root.is_none() && h.path.len() == 1 && h.path[0].selects.is_empty() {
                let n = &h.path[0].name.name;
                elab.parameters.contains_key(n)
                    || cls.param_defaults.iter().any(|(pn, _)| pn == n)
            } else {
                false
            }
        }
        ExprKind::MemberAccess(ma) => ma.scoped,
        _ => false,
    }
}

fn simple_expr_name(expr: &Expression) -> Option<String> {
    use crate::ast::expr::ExprKind;
    match &expr.kind {
        ExprKind::Ident(bx_ident4) if (&**bx_ident4).path.len() == 1 => { let h = &**bx_ident4; Some(h.path[0].name.name.clone()) },
        ExprKind::Paren(e) => simple_expr_name(e),
        _ => None,
    }
}
