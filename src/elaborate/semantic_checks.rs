use super::*;

/// §6.21 escape hatch: accept implicitly-static initializers (warn instead of
/// erroring). Real designs carry the pattern and other simulators let it be
/// suppressed, so a user hitting it mid-flow needs a way forward that is not
/// "edit a vendor's source tree".
static RELAX_IMPLICIT_STATIC: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

pub fn set_relax_implicit_static(on: bool) {
    RELAX_IMPLICIT_STATIC.store(on, std::sync::atomic::Ordering::Relaxed);
}

/// Whether accepted implicit initializers retain static lifetime (§6.21).
/// Consumers include this semantic mode in their elaborated-design cache key.
pub fn relax_implicit_static() -> bool {
    if RELAX_IMPLICIT_STATIC.load(std::sync::atomic::Ordering::Relaxed) {
        return true;
    }
    static ENV: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENV.get_or_init(|| std::env::var("XEZIM_ALLOW_IMPLICIT_STATIC").ok().as_deref() == Some("1"))
}

/// Where a §6.21 violation was found, for the diagnostic.
#[derive(Clone, Copy)]
pub(crate) struct StaticInitScope<'a> {
    /// "function" / "task"
    pub kind: &'a str,
    /// subroutine name
    pub name: &'a str,
    /// "package" / "module"
    pub owner_kind: &'a str,
    /// enclosing package / module name
    pub owner: &'a str,
}

pub(super) fn check_implicit_static_inits(
    stmts: &[crate::ast::stmt::Statement],
    elab: &ElaboratedModule,
    scope: StaticInitScope<'_>,
) -> Result<(), String> {
    use crate::ast::stmt::StatementKind as SK;
    fn walk(s: &crate::ast::stmt::Statement) -> Option<(String, Span)> {
        match &s.kind {
            SK::VarDecl {
                lifetime: None,
                declarators,
                ..
            } => {
                for d in declarators {
                    if d.init.is_some() {
                        return Some((d.name.name.clone(), d.name.span));
                    }
                }
                None
            }
            SK::SeqBlock { stmts, .. } | SK::ParBlock { stmts, .. } => stmts.iter().find_map(walk),
            SK::If {
                then_stmt,
                else_stmt,
                ..
            } => walk(then_stmt).or_else(|| else_stmt.as_ref().and_then(|eb| walk(eb))),
            SK::For { body, .. }
            | SK::While { body, .. }
            | SK::DoWhile { body, .. }
            | SK::Repeat { body, .. }
            | SK::Forever { body }
            | SK::Foreach { body, .. } => walk(body),
            SK::TimingControl { stmt, .. } | SK::Wait { stmt, .. } => walk(stmt),
            SK::Case { items, .. } => items.iter().find_map(|it| walk(&it.stmt)),
            _ => None,
        }
    }
    let Some((var, span)) = stmts.iter().find_map(walk) else {
        return Ok(());
    };

    // The location is the whole point of this diagnostic: without it a user
    // hitting the rule in a large multi-file design has no way to find the
    // declaration. Hint the file with the OWNER (package/module), whose span
    // space the subroutine body lives in.
    let where_ = match span_location_of(elab, span, scope.owner) {
        Some(loc) => format!(
            "  in {} '{}' of {} '{}' at {}",
            scope.kind, scope.name, scope.owner_kind, scope.owner, loc
        ),
        None => format!(
            "  in {} '{}' of {} '{}'",
            scope.kind, scope.name, scope.owner_kind, scope.owner
        ),
    };

    if relax_implicit_static() {
        crate::log_eprintln(&format!(
            "[xezim][warning] variable '{}' is implicitly static (§6.21); accepted because \
             --relax-implicit-static is in effect\n{}",
            var, where_
        ));
        return Ok(());
    }

    Err(format!(
        "Variable '{}' is implicitly static; declare it explicitly static or automatic (§6.21)\n\
         {}\n  \
         fix: `static <type> {} = ...;` (one copy, initialized once before time 0) or \
         `automatic <type> {} = ...;` (a fresh copy per call)\n  \
         or accept it as-is: --relax-implicit-static (env XEZIM_ALLOW_IMPLICIT_STATIC=1)",
        var, where_, var, var
    ))
}

pub(super) fn validate_enum_assignments(elab: &ElaboratedModule) -> Result<(), String> {
    use crate::ast::expr::{ExprKind, Expression};
    use crate::ast::stmt::{Statement, StatementKind};
    fn try_const_u64(e: &Expression, elab: &ElaboratedModule) -> Option<u64> {
        // Only fold pure constant rvalues. Anything with an Ident or
        // function call is conservatively skipped.
        match &e.kind {
            ExprKind::Number(_) => Some(eval_const_expr(e, &elab.parameters)),
            ExprKind::Paren(inner) => try_const_u64(inner, elab),
            _ => None,
        }
    }
    // §23.9: resolve the nearest declaration before consulting module signals.
    // None is a local declaration whose type is not a named enum.
    type Scope = HashMap<String, Option<String>>;
    fn bind(scope: &mut Scope, name: &str, dt: &DataType, elab: &ElaboratedModule) {
        let enum_name = match dt {
            // §7.4.1: a packed array of enums is not an enum variable; only
            // its elements are.
            DataType::TypeReference {
                name, dimensions, ..
            } if dimensions.is_empty() => {
                let full = name.qualified();
                if elab.enum_members.contains_key(&full) {
                    Some(full)
                } else {
                    elab.enum_members
                        .contains_key(&name.name.name)
                        .then(|| name.name.name.clone())
                }
            }
            _ => None,
        };
        scope.insert(name.to_string(), enum_name);
    }
    fn declarations(stmts: &[Statement], elab: &ElaboratedModule) -> Scope {
        let mut scope = Scope::default();
        for stmt in stmts {
            match &stmt.kind {
                StatementKind::VarDecl {
                    data_type,
                    declarators,
                    ..
                }
                | StatementKind::ParamDecl {
                    data_type,
                    declarators,
                    ..
                } => {
                    for decl in declarators {
                        bind(&mut scope, &decl.name.name, data_type, elab);
                    }
                }
                _ => {}
            }
        }
        scope
    }
    fn check_assign(
        lvalue: &Expression,
        rvalue: &Expression,
        elab: &ElaboratedModule,
        scopes: &[Scope],
    ) -> Result<(), String> {
        if let ExprKind::Ident(bx_ident) = &lvalue.kind { let h = &**bx_ident;
            if h.path.len() == 1 {
                let name = &h.path[0].name.name;
                let tname = match scopes.iter().rev().find_map(|scope| scope.get(name)) {
                    Some(local) => local.as_deref(),
                    None => elab.signals.get(name).and_then(|sig| {
                        let tname = sig.type_name.as_deref().map(String::as_str)?;
                        // §7.4.1: a packed array of the enum (`e_t [3:0] v`)
                        // carries the enum's name but is wider than one.
                        let w = elab.typedefs.get(tname);
                        w.is_none_or(|w| *w == sig.width).then_some(tname)
                    }),
                };
                if let Some(tname) = tname
                    && let Some(members) = elab.enum_members.get(tname)
                    && let Some(v) = try_const_u64(rvalue, elab)
                    && !members.iter().any(|(_, mv)| *mv == v)
                {
                    return Err(format!(
                        "Assignment of {} to enum '{}' variable '{}' is not a declared member (IEEE 1800-2017 §6.19.3)",
                        v, tname, name
                    ));
                }
            }
        }
        Ok(())
    }
    fn walk_stmt(
        s: &Statement,
        elab: &ElaboratedModule,
        scopes: &mut Vec<Scope>,
    ) -> Result<(), String> {
        match &s.kind {
            StatementKind::BlockingAssign { lvalue, rvalue }
            | StatementKind::NonblockingAssign { lvalue, rvalue, .. } => {
                check_assign(lvalue, rvalue, elab, scopes)?;
            }
            StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
                scopes.push(declarations(stmts, elab));
                for s in stmts {
                    walk_stmt(s, elab, scopes)?;
                }
                scopes.pop();
            }
            StatementKind::If {
                then_stmt,
                else_stmt,
                ..
            } => {
                walk_stmt(then_stmt, elab, scopes)?;
                if let Some(e) = else_stmt {
                    walk_stmt(e, elab, scopes)?;
                }
            }
            StatementKind::For { init, body, .. } => {
                let mut scope = Scope::default();
                for init in init {
                    if let crate::ast::stmt::ForInit::VarDecl {
                        name, data_type, ..
                    } = init
                    {
                        bind(&mut scope, &name.name, data_type, elab);
                    }
                }
                scopes.push(scope);
                walk_stmt(body, elab, scopes)?;
                scopes.pop();
            }
            StatementKind::Foreach { vars, body, .. } => {
                let scope = vars
                    .iter()
                    .flatten()
                    .map(|v| (v.name.clone(), None))
                    .collect();
                scopes.push(scope);
                walk_stmt(body, elab, scopes)?;
                scopes.pop();
            }
            StatementKind::While { body, .. }
            | StatementKind::DoWhile { body, .. }
            | StatementKind::Forever { body }
            | StatementKind::Repeat { body, .. } => walk_stmt(body, elab, scopes)?,
            StatementKind::Case { items, .. } => {
                for it in items {
                    walk_stmt(&it.stmt, elab, scopes)?;
                }
            }
            StatementKind::TimingControl { stmt, .. } => walk_stmt(stmt, elab, scopes)?,
            _ => {}
        }
        Ok(())
    }
    for ib in elab.initial_blocks.iter().chain(&elab.program_initial_blocks) {
        walk_stmt(&ib.stmt, elab, &mut Vec::new())?;
    }
    for ab in &elab.always_blocks {
        walk_stmt(&ab.stmt, elab, &mut Vec::new())?;
    }
    for f in elab.functions.values() {
        let mut scope = declarations(&f.items, elab);
        bind(&mut scope, &f.name.name.name, &f.return_type, elab);
        for port in &f.ports {
            bind(&mut scope, &port.name.name, &port.data_type, elab);
        }
        let mut scopes = vec![scope];
        for s in &f.items {
            walk_stmt(s, elab, &mut scopes)?;
        }
    }
    for t in elab.tasks.values() {
        let mut scope = declarations(&t.items, elab);
        for port in &t.ports {
            bind(&mut scope, &port.name.name, &port.data_type, elab);
        }
        let mut scopes = vec![scope];
        for s in &t.items {
            walk_stmt(s, elab, &mut scopes)?;
        }
    }
    Ok(())
}

fn is_lvalue_expr(e: &crate::ast::expr::Expression) -> bool {
    use crate::ast::expr::ExprKind;
    matches!(
        &e.kind,
        ExprKind::Ident(_)
            | ExprKind::Index { .. }
            | ExprKind::RangeSelect(_)
            | ExprKind::MemberAccess(_)
            | ExprKind::Concatenation(_)
    )
}

pub(super) fn validate_ref_arg_lvalues(elab: &ElaboratedModule) -> Result<(), String> {
    use crate::ast::expr::{ExprKind, Expression};
    use crate::ast::stmt::{Statement, StatementKind};
    // §26.3: package subroutines have both qualified registrations and bare
    // aliases. An alias still belongs to its declaration's package, even
    // when another package supplied the bare entry for a callee in its body.
    fn declaring_package<'a>(
        key: &'a str,
        span: crate::ast::Span,
        is_task: bool,
        elab: &'a ElaboratedModule,
    ) -> Option<&'a str> {
        if let Some((pkg, _)) = key.split_once("::")
            && elab.packages.contains(pkg)
        {
            return Some(pkg);
        }
        elab.packages.iter().find_map(|pkg| {
            let qualified = format!("{pkg}::{key}");
            let registered_span = if is_task {
                elab.tasks.get(&qualified).map(|t| t.span)
            } else {
                elab.functions.get(&qualified).map(|f| f.span)
            };
            (registered_span == Some(span)).then_some(pkg.as_str())
        })
    }
    fn callee_key(
        func: &Expression,
        package: Option<&str>,
        locals: &HashMap<String, DataType>,
        elab: &ElaboratedModule,
    ) -> Option<String> {
        // §23.8 / §26.3: `p.route(...)` can name an object variable p,
        // even when a package p exists. Never borrow the package signature
        // for a receiver declared in this call's scope.
        let is_package = |name: &str| {
            elab.packages.contains(name)
                && !locals.contains_key(name)
                && !elab.signals.contains_key(name)
        };
        match &func.kind {
            ExprKind::Ident(bx_ident1) if (&**bx_ident1).path.iter().all(|s| s.selects.is_empty()) => { let h = &**bx_ident1;
                let first = h.path.first()?.name.name.as_str();
                if h.path.len() == 1 {
                    if let Some(pkg) = package {
                        let key = format!("{pkg}::{first}");
                        if elab.functions.contains_key(&key) || elab.tasks.contains_key(&key) {
                            return Some(key);
                        }
                    }
                    return Some(first.to_string());
                }
                // A qualified call must never borrow an unrelated bare
                // function's signature (§13.5.2 / §26.3 / §23.8).
                let sep = if is_package(first) {
                    "::"
                } else {
                    "."
                };
                Some(
                    h.path
                        .iter()
                        .map(|s| s.name.name.as_str())
                        .collect::<Vec<_>>()
                        .join(sep),
                )
            }
            ExprKind::MemberAccess(bx_member_access) => {let (expr, member) = (&bx_member_access.expr, &bx_member_access.member);
                let base = callee_key(expr, None, locals, elab)?;
                let sep = if is_package(&base) {
                    "::"
                } else {
                    "."
                };
                Some(format!("{base}{sep}{}", member.name))
            }
            _ => None,
        }
    }
    fn check_call(
        callee_name: &str,
        args: &[Expression],
        elab: &ElaboratedModule,
    ) -> Result<(), String> {
        let formals: Option<&[crate::ast::decl::FunctionPort]> =
            if let Some(t) = elab.tasks.get(callee_name) {
                Some(t.ports.as_slice())
            } else if let Some(f) = elab.functions.get(callee_name) {
                Some(f.ports.as_slice())
            } else {
                None
            };
        if let Some(ports) = formals {
            // §13.5.3: actuals may be named (`.r(x)`) or omitted (`f(a, , c)`),
            // so map each actual to ITS formal instead of assuming pure
            // positional order — the old positional check flagged the wrong
            // formal (or a NamedArg wrapper) as a non-lvalue ref argument.
            let mut pos = 0usize;
            for a in args {
                let (formal, actual): (Option<&crate::ast::decl::FunctionPort>, &Expression) =
                    match &a.kind {
                        ExprKind::NamedArg(bx_named_arg) => {let (name, expr) = (&bx_named_arg.name, &bx_named_arg.expr);
                            let f = ports.iter().find(|p| p.name.name == name.name);
                            match expr {
                                Some(e) => (f, e.as_ref()),
                                None => continue,
                            }
                        }
                        ExprKind::Empty => {
                            pos += 1;
                            continue;
                        }
                        _ => {
                            let f = ports.get(pos);
                            pos += 1;
                            (f, a)
                        }
                    };
                if let Some(p) = formal {
                    if matches!(p.direction, crate::ast::types::PortDirection::Ref)
                        && !is_lvalue_expr(actual)
                    {
                        return Err(format!(
                            "Argument to `ref` formal '{}' of '{}' must be a variable (IEEE 1800-2017 §13.5.2)",
                            p.name.name, callee_name
                        ));
                    }
                }
            }
        }
        Ok(())
    }
    fn walk_expr(
        e: &Expression,
        elab: &ElaboratedModule,
        package: Option<&str>,
        locals: &HashMap<String, DataType>,
    ) -> Result<(), String> {
        if let ExprKind::Call(bx_call) = &e.kind {let (func, args) = (&bx_call.func, &bx_call.args);
            if let Some(key) = callee_key(func, package, locals, elab) {
                check_call(&key, args, elab)?;
            }
            for a in args {
                walk_expr(a, elab, package, locals)?;
            }
            return Ok(());
        }
        Ok(())
    }
    fn walk_stmt(
        s: &Statement,
        elab: &ElaboratedModule,
        package: Option<&str>,
        locals: &HashMap<String, DataType>,
    ) -> Result<(), String> {
        match &s.kind {
            StatementKind::Expr(e) => walk_expr(e, elab, package, locals)?,
            StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
                for s in stmts {
                    walk_stmt(s, elab, package, locals)?;
                }
            }
            StatementKind::If {
                then_stmt,
                else_stmt,
                condition: _,
                ..
            } => {
                walk_stmt(then_stmt, elab, package, locals)?;
                if let Some(e) = else_stmt {
                    walk_stmt(e, elab, package, locals)?;
                }
            }
            StatementKind::For { body, .. }
            | StatementKind::While { body, .. }
            | StatementKind::DoWhile { body, .. }
            | StatementKind::Forever { body }
            | StatementKind::Repeat { body, .. }
            | StatementKind::Foreach { body, .. } => walk_stmt(body, elab, package, locals)?,
            StatementKind::Case { items, .. } => {
                for it in items {
                    walk_stmt(&it.stmt, elab, package, locals)?;
                }
            }
            StatementKind::TimingControl { stmt, .. } => walk_stmt(stmt, elab, package, locals)?,
            _ => {}
        }
        Ok(())
    }
    for ib in elab.initial_blocks.iter().chain(&elab.program_initial_blocks) {
        let mut locals = HashMap::default();
        collect_stmt_declared_types(&ib.stmt, &mut locals);
        walk_stmt(&ib.stmt, elab, None, &locals)?;
    }
    for ab in &elab.always_blocks {
        let mut locals = HashMap::default();
        collect_stmt_declared_types(&ab.stmt, &mut locals);
        walk_stmt(&ab.stmt, elab, None, &locals)?;
    }
    for (key, f) in elab.functions.iter() {
        let package = declaring_package(key, f.span, false, elab);
        let mut locals = HashMap::default();
        for p in &f.ports {
            locals.insert(p.name.name.clone(), p.data_type.clone());
        }
        for s in &f.items {
            collect_stmt_declared_types(s, &mut locals);
        }
        for s in &f.items {
            walk_stmt(s, elab, package, &locals)?;
        }
    }
    for (key, t) in &elab.tasks {
        let package = declaring_package(key, t.span, true, elab);
        let mut locals = HashMap::default();
        for p in &t.ports {
            locals.insert(p.name.name.clone(), p.data_type.clone());
        }
        for s in &t.items {
            collect_stmt_declared_types(s, &mut locals);
        }
        for s in &t.items {
            walk_stmt(s, elab, package, &locals)?;
        }
    }
    Ok(())
}

/// LRM §25.4 modport direction enforcement (static check).
///
/// `modport_views: Map<signal_name, Map<member_name, PortDirection>>` is
/// populated when an interface instance signal is bound through a particular
/// modport. The *writing* side may only target members the modport tags as
/// `Output` or `Inout`. Writes to `Input` members violate the contract.
///
/// We catch the common static cases: continuous assigns and procedural
/// blocking/non-blocking assigns whose LHS is `iface_signal.member`. Dynamic
/// paths (passing the modport handle through tasks, virtual interfaces,
/// indexed selects) fall through silently — those need runtime tagging,
/// which is out of scope for this check.
/// LRM §25.4 modport direction enforcement (AST-level walk).
///
/// Two passes:
///   1. Build a map `iface_name -> modport_name -> {input members}` by
///      walking every `Definition::Interface` and collecting each modport's
///      `input`-direction members.
///   2. For every `Definition::Module`, find ports whose data type is a
///      modport-bound interface (`bus_if.slave foo`), then walk the
///      module body looking for assigns to `foo.<member>`. If `<member>`
///      appears in the input-set for that modport, error.
///
/// Dynamic paths (modport handles passed through tasks, virtual interfaces,
/// indexed selects) are out of scope for this check — they'd need runtime
/// tagging. The static walk catches the common direct-write cases.
pub(super) fn validate_modport_writes_at_ast(
    defs: &HashMap<String, Definition>,
) -> Result<(), String> {
    use crate::ast::expr::{ExprKind, Expression};
    use crate::ast::stmt::{Statement, StatementKind};
    use crate::ast::types::{DataType, PortDirection};

    #[derive(Clone)]
    struct ModportView {
        members: HashSet<String>,
        inputs: HashSet<String>,
    }

    // (1) iface_name -> modport_name -> ModportView (all members + input subset).
    let mut modport_views: HashMap<String, HashMap<String, ModportView>> = HashMap::default();
    for def in defs.values() {
        if let Definition::Interface(iface) = def {
            // §25.5.4 / §25.7: interface parameters, localparams, typedefs, and
            // enum literals cannot be listed in a modport and remain readable
            // through every modport of the interface.
            let mut iface_consts: HashSet<String> = HashSet::default();
            fn add_param(out: &mut HashSet<String>, p: &crate::ast::decl::ParameterDeclaration) {
                match &p.kind {
                    crate::ast::decl::ParameterKind::Data { assignments, .. } => {
                        for a in assignments {
                            out.insert(a.name.name.clone());
                        }
                    }
                    crate::ast::decl::ParameterKind::Type { assignments } => {
                        for a in assignments {
                            out.insert(a.name.name.clone());
                        }
                    }
                }
            }
            for p in &iface.params {
                add_param(&mut iface_consts, p);
            }
            for item in &iface.items {
                match item {
                    ModuleItem::ParameterDeclaration(p) | ModuleItem::LocalparamDeclaration(p) => {
                        add_param(&mut iface_consts, p);
                    }
                    ModuleItem::TypedefDeclaration(td) => {
                        iface_consts.insert(td.name.name.clone());
                        if let DataType::Enum(en) = &td.data_type {
                            for m in &en.members {
                                iface_consts.insert(m.name.name.clone());
                            }
                        }
                    }
                    _ => {}
                }
            }
            let mut per_modport: HashMap<String, ModportView> = HashMap::default();
            for item in &iface.items {
                if let ModuleItem::ModportDeclaration(md) = item {
                    for mp in &md.items {
                        let mut members: HashSet<String> = iface_consts.clone();
                        let mut inputs: HashSet<String> = iface_consts.clone();
                        for p in &mp.ports {
                            members.insert(p.name.name.clone());
                            if matches!(p.direction, PortDirection::Input) {
                                inputs.insert(p.name.name.clone());
                            }
                        }
                        per_modport.insert(mp.name.name.clone(), ModportView { members, inputs });
                    }
                }
            }
            if !per_modport.is_empty() {
                modport_views.insert(iface.name.name.clone(), per_modport);
            }
        }
    }
    if modport_views.is_empty() {
        return Ok(()); // nothing to check
    }

    // Helper: from a Module's port list, extract `(port_name, ModportView)`
    // for every port that's a modport-bound interface.
    fn module_modport_ports(
        m: &ModuleDeclaration,
        modport_views: &HashMap<String, HashMap<String, ModportView>>,
    ) -> HashMap<String, ModportView> {
        let mut out: HashMap<String, ModportView> = HashMap::default();
        if let PortList::Ansi(ports) = &m.ports {
            for port in ports {
                if let Some(DataType::Interface {
                    name,
                    modport: Some(mp),
                    ..
                }) = port.data_type.as_ref()
                {
                    if let Some(per_mp) = modport_views.get(&name.name) {
                        if let Some(view) = per_mp.get(&mp.name) {
                            out.insert(port.name.name.clone(), view.clone());
                        }
                    }
                }
            }
        }
        out
    }

    // A subroutine's formals and a block's locals hide a
    // same-named interface port (§23.9), so `b.field` of a struct `b` is no
    // modport member access. `None` when nothing is hidden.
    fn unshadowed(
        views: &HashMap<String, ModportView>,
        ports: &[crate::ast::decl::FunctionPort],
        items: &[crate::ast::stmt::Statement],
    ) -> Option<HashMap<String, ModportView>> {
        let locals = items.iter().flat_map(|st| match &st.kind {
            crate::ast::stmt::StatementKind::VarDecl { declarators, .. } => declarators.as_slice(),
            _ => &[],
        });
        let hidden: Vec<&str> = ports
            .iter()
            .map(|p| p.name.name.as_str())
            .chain(locals.map(|d| d.name.name.as_str()))
            .filter(|n| views.contains_key(*n))
            .collect();
        if hidden.is_empty() {
            return None;
        }
        let mut out = views.clone();
        for n in hidden {
            out.remove(n);
        }
        Some(out)
    }

    fn check_member(
        base: &str,
        member: &str,
        port_views: &HashMap<String, ModportView>,
        mod_name: &str,
        context: &str,
        is_write: bool,
    ) -> Result<(), String> {
        if let Some(view) = port_views.get(base) {
            if !view.members.contains(member) {
                return Err(format!(
                    "module '{}' {}: member '{}.{}' is not declared in modport (IEEE 1800-2023 §25.5.4)",
                    mod_name, context, base, member
                ));
            }
            if is_write && view.inputs.contains(member) {
                return Err(format!(
                    "module '{}' {}: cannot write to modport-input member '{}.{}' (IEEE 1800-2017 §25.4)",
                    mod_name, context, base, member
                ));
            }
        }
        Ok(())
    }

    fn check_lvalue(
        lv: &Expression,
        port_views: &HashMap<String, ModportView>,
        mod_name: &str,
        context: &str,
    ) -> Result<(), String> {
        match &lv.kind {
            ExprKind::MemberAccess(bx_member_access1) => {let (expr, member) = (&bx_member_access1.expr, &bx_member_access1.member);
                if let ExprKind::Ident(bx_ident2) = &expr.kind { let h = &**bx_ident2;
                    if h.path.len() == 1 {
                        check_member(
                            &h.path[0].name.name,
                            &member.name,
                            port_views,
                            mod_name,
                            context,
                            true,
                        )?;
                    }
                }
                walk_expr(expr, port_views, mod_name, context)
            }
            ExprKind::Ident(bx_ident3) if (&**bx_ident3).path.len() >= 2 => { let h = &**bx_ident3;
                check_member(
                    &h.path[0].name.name,
                    &h.path[1].name.name,
                    port_views,
                    mod_name,
                    context,
                    true,
                )?;
                for seg in &h.path {
                    for sel in &seg.selects {
                        walk_expr(sel, port_views, mod_name, context)?;
                    }
                }
                Ok(())
            }
            ExprKind::Index { expr, index } => {
                check_lvalue(expr, port_views, mod_name, context)?;
                walk_expr(index, port_views, mod_name, context)
            }
            ExprKind::RangeSelect(bx_range_select) => {let (expr, left, right) = (&bx_range_select.expr, &bx_range_select.left, &bx_range_select.right);
                check_lvalue(expr, port_views, mod_name, context)?;
                walk_expr(left, port_views, mod_name, context)?;
                walk_expr(right, port_views, mod_name, context)
            }
            ExprKind::Concatenation(xs) => xs
                .iter()
                .try_for_each(|x| check_lvalue(x, port_views, mod_name, context)),
            _ => walk_expr(lv, port_views, mod_name, context),
        }
    }

    fn walk_expr(
        e: &Expression,
        port_views: &HashMap<String, ModportView>,
        mod_name: &str,
        context: &str,
    ) -> Result<(), String> {
        match &e.kind {
            ExprKind::MemberAccess(bx_member_access2) => {let (expr, member) = (&bx_member_access2.expr, &bx_member_access2.member);
                if let ExprKind::Ident(bx_ident4) = &expr.kind { let h = &**bx_ident4;
                    if h.path.len() == 1 {
                        check_member(
                            &h.path[0].name.name,
                            &member.name,
                            port_views,
                            mod_name,
                            context,
                            false,
                        )?;
                    }
                }
                walk_expr(expr, port_views, mod_name, context)
            }
            ExprKind::Ident(bx_ident5) => { let h = &**bx_ident5;
                if h.path.len() >= 2 {
                    check_member(
                        &h.path[0].name.name,
                        &h.path[1].name.name,
                        port_views,
                        mod_name,
                        context,
                        false,
                    )?;
                }
                for seg in &h.path {
                    for sel in &seg.selects {
                        walk_expr(sel, port_views, mod_name, context)?;
                    }
                }
                Ok(())
            }
            ExprKind::Unary { operand, .. } | ExprKind::Paren(operand) => {
                walk_expr(operand, port_views, mod_name, context)
            }
            ExprKind::Binary { left, right, .. } | ExprKind::Range(left, right) => {
                walk_expr(left, port_views, mod_name, context)?;
                walk_expr(right, port_views, mod_name, context)
            }
            ExprKind::Conditional {
                condition,
                then_expr,
                else_expr,
            } => {
                walk_expr(condition, port_views, mod_name, context)?;
                walk_expr(then_expr, port_views, mod_name, context)?;
                walk_expr(else_expr, port_views, mod_name, context)
            }
            ExprKind::Concatenation(v) => v
                .iter()
                .try_for_each(|x| walk_expr(x, port_views, mod_name, context)),
            ExprKind::Replication(bx_replication) => {let (count, exprs) = (&bx_replication.count, &bx_replication.exprs);
                walk_expr(count, port_views, mod_name, context)?;
                exprs
                    .iter()
                    .try_for_each(|x| walk_expr(x, port_views, mod_name, context))
            }
            ExprKind::Call(bx_call1) => {let (func, args) = (&bx_call1.func, &bx_call1.args);
                walk_expr(func, port_views, mod_name, context)?;
                args.iter()
                    .try_for_each(|x| walk_expr(x, port_views, mod_name, context))
            }
            ExprKind::SystemCall(bx_system_call) => { let args = &bx_system_call.args; args
                .iter()
                .try_for_each(|x| walk_expr(x, port_views, mod_name, context)) },
            ExprKind::Inside(bx_inside) => {let (expr, ranges) = (&bx_inside.expr, &bx_inside.ranges);
                walk_expr(expr, port_views, mod_name, context)?;
                ranges
                    .iter()
                    .try_for_each(|x| walk_expr(x, port_views, mod_name, context))
            }
            ExprKind::Index { expr, index } => {
                walk_expr(expr, port_views, mod_name, context)?;
                walk_expr(index, port_views, mod_name, context)
            }
            ExprKind::RangeSelect(bx_range_select1) => {let (expr, left, right) = (&bx_range_select1.expr, &bx_range_select1.left, &bx_range_select1.right);
                walk_expr(expr, port_views, mod_name, context)?;
                walk_expr(left, port_views, mod_name, context)?;
                walk_expr(right, port_views, mod_name, context)
            }
            _ => Ok(()),
        }
    }

    fn walk_stmt(
        s: &Statement,
        port_views: &HashMap<String, ModportView>,
        mod_name: &str,
    ) -> Result<(), String> {
        match &s.kind {
            StatementKind::BlockingAssign { lvalue, rvalue }
            | StatementKind::NonblockingAssign { lvalue, rvalue, .. } => {
                check_lvalue(lvalue, port_views, mod_name, "procedural assignment")?;
                walk_expr(rvalue, port_views, mod_name, "procedural assignment")
            }
            StatementKind::Expr(e) => walk_expr(e, port_views, mod_name, "procedural statement"),
            StatementKind::VarDecl { declarators, .. } => {
                for d in declarators {
                    if let Some(init) = &d.init {
                        walk_expr(init, port_views, mod_name, "variable initializer")?;
                    }
                }
                Ok(())
            }
            StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
                let hidden = unshadowed(port_views, &[], stmts);
                for s in stmts {
                    walk_stmt(s, hidden.as_ref().unwrap_or(port_views), mod_name)?;
                }
                Ok(())
            }
            StatementKind::If {
                condition,
                then_stmt,
                else_stmt,
                ..
            } => {
                walk_expr(condition, port_views, mod_name, "if condition")?;
                walk_stmt(then_stmt, port_views, mod_name)?;
                if let Some(e) = else_stmt {
                    walk_stmt(e, port_views, mod_name)?;
                }
                Ok(())
            }
            StatementKind::Case { expr, items, .. } => {
                walk_expr(expr, port_views, mod_name, "case expression")?;
                for it in items {
                    walk_stmt(&it.stmt, port_views, mod_name)?;
                }
                Ok(())
            }
            StatementKind::For {
                condition,
                step,
                body,
                ..
            } => {
                if let Some(c) = condition {
                    walk_expr(c, port_views, mod_name, "for condition")?;
                }
                for st in step {
                    walk_expr(st, port_views, mod_name, "for step")?;
                }
                walk_stmt(body, port_views, mod_name)
            }
            StatementKind::While { condition, body }
            | StatementKind::DoWhile { body, condition } => {
                walk_expr(condition, port_views, mod_name, "loop condition")?;
                walk_stmt(body, port_views, mod_name)
            }
            StatementKind::Repeat { count, body } => {
                walk_expr(count, port_views, mod_name, "repeat count")?;
                walk_stmt(body, port_views, mod_name)
            }
            StatementKind::Forever { body, .. } | StatementKind::Foreach { body, .. } => {
                walk_stmt(body, port_views, mod_name)
            }
            StatementKind::TimingControl { control, stmt } => {
                if let crate::ast::stmt::TimingControl::Event(ev) = control {
                    match ev {
                        crate::ast::stmt::EventControl::EventExpr(items) => {
                            for item in items {
                                walk_expr(&item.expr, port_views, mod_name, "event control")?;
                                if let Some(iff) = &item.iff {
                                    walk_expr(iff, port_views, mod_name, "event control iff")?;
                                }
                            }
                        }
                        crate::ast::stmt::EventControl::HierIdentifier(expr) => {
                            walk_expr(expr, port_views, mod_name, "event control")?;
                        }
                        _ => {}
                    }
                }
                walk_stmt(stmt, port_views, mod_name)
            }
            StatementKind::Wait { condition, stmt } => {
                walk_expr(condition, port_views, mod_name, "wait condition")?;
                walk_stmt(stmt, port_views, mod_name)
            }
            StatementKind::Return(Some(e)) => {
                walk_expr(e, port_views, mod_name, "return expression")
            }
            _ => Ok(()),
        }
    }

    // (2) Walk every module Definition.
    for def in defs.values() {
        if let Definition::Module(m) = def {
            let port_views = module_modport_ports(m, &modport_views);
            if port_views.is_empty() {
                continue;
            }
            for item in &m.items {
                match item {
                    ModuleItem::ContinuousAssign(ca) => {
                        for (lhs, rhs) in &ca.assignments {
                            check_lvalue(lhs, &port_views, &m.name.name, "continuous assign")?;
                            walk_expr(rhs, &port_views, &m.name.name, "continuous assign")?;
                        }
                    }
                    ModuleItem::AlwaysConstruct(ac) => {
                        walk_stmt(&ac.stmt, &port_views, &m.name.name)?;
                    }
                    ModuleItem::InitialConstruct(ic) => {
                        walk_stmt(&ic.stmt, &port_views, &m.name.name)?;
                    }
                    ModuleItem::FinalConstruct(fc) => {
                        walk_stmt(&fc.stmt, &port_views, &m.name.name)?;
                    }
                    ModuleItem::FunctionDeclaration(fd) => {
                        let hidden = unshadowed(&port_views, &fd.ports, &fd.items);
                        for st in &fd.items {
                            walk_stmt(st, hidden.as_ref().unwrap_or(&port_views), &m.name.name)?;
                        }
                    }
                    ModuleItem::TaskDeclaration(td) => {
                        let hidden = unshadowed(&port_views, &td.ports, &td.items);
                        for st in &td.items {
                            walk_stmt(st, hidden.as_ref().unwrap_or(&port_views), &m.name.name)?;
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(())
}

#[allow(dead_code)]
fn validate_modport_writes(elab: &ElaboratedModule) -> Result<(), String> {
    // NOTE — kept for future per-module hook. Not currently invoked: the
    // ElaboratedModule visible at the validator call site is the *top* module
    // and its modport_views map is empty (per-instance modport binds happen
    // during sub-module elaboration and are not aggregated back up). To
    // actually enforce this, validate_modport_writes needs to run inside
    // `elaborate_module_with_defs` for every module that has modport ports,
    // not once on the top elab. That hook is the L-tier follow-up.
    use crate::ast::expr::{ExprKind, Expression};
    use crate::ast::stmt::{Statement, StatementKind};
    use crate::ast::types::PortDirection;

    fn check_lvalue(lv: &Expression, elab: &ElaboratedModule, context: &str) -> Result<(), String> {
        if let ExprKind::MemberAccess(bx_member_access3) = &lv.kind {let (expr, member) = (&bx_member_access3.expr, &bx_member_access3.member);
            if let ExprKind::Ident(bx_ident6) = &expr.kind { let h = &**bx_ident6;
                let base = h.path.last().map(|s| s.name.name.as_str()).unwrap_or("");
                if let Some(view) = elab.modport_views.get(base) {
                    if let Some(dir) = view.get(member.name.as_str()) {
                        if matches!(dir, PortDirection::Input) {
                            return Err(format!(
                                "{}: cannot write to modport-input member '{}.{}' (IEEE 1800-2017 §25.4)",
                                context, base, member.name
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn walk_stmt(s: &Statement, elab: &ElaboratedModule) -> Result<(), String> {
        match &s.kind {
            StatementKind::BlockingAssign { lvalue, .. }
            | StatementKind::NonblockingAssign { lvalue, .. } => {
                check_lvalue(lvalue, elab, "procedural assignment")
            }
            StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
                for s in stmts {
                    walk_stmt(s, elab)?;
                }
                Ok(())
            }
            StatementKind::If {
                then_stmt,
                else_stmt,
                ..
            } => {
                walk_stmt(then_stmt, elab)?;
                if let Some(e) = else_stmt {
                    walk_stmt(e, elab)?;
                }
                Ok(())
            }
            StatementKind::Case { items, .. } => {
                for it in items {
                    walk_stmt(&it.stmt, elab)?;
                }
                Ok(())
            }
            StatementKind::For { body, .. }
            | StatementKind::While { body, .. }
            | StatementKind::DoWhile { body, .. }
            | StatementKind::Repeat { body, .. }
            | StatementKind::Forever { body, .. }
            | StatementKind::Foreach { body, .. } => walk_stmt(body, elab),
            StatementKind::TimingControl { stmt, .. } => walk_stmt(stmt, elab),
            _ => Ok(()),
        }
    }

    for ca in &elab.continuous_assigns {
        check_lvalue(&ca.lhs_expr(), elab, "continuous assign")?;
    }
    for ab in &elab.always_blocks {
        walk_stmt(&ab.stmt, elab)?;
    }
    for ib in elab.initial_blocks.iter().chain(&elab.program_initial_blocks) {
        walk_stmt(&ib.stmt, elab)?;
    }
    Ok(())
}

/// IEEE 1800-2017 §9.2.2: legality of `always_comb` / `always_latch` /
/// `always_ff` bodies, and §9.2.2.1 the "an always process must advance
/// simulation time" (no zero-delay infinite loop) rule for a plain `always`.
///
///  * §9.2.2.2 always_comb / §9.2.2.3 always_latch: the body may contain no
///    blocking delay control (`#…`), no event control (`@…`), and no `wait`
///    statement — the sensitivity list is inferred, not written.
///  * §9.2.2.3 always_latch: the inferred sensitivity list must be non-empty
///    (a latch with no inputs has "no event control").
///  * §9.2.2.4 always_ff: the first statement must be a single event control;
///    no further event/delay/wait controls may appear in the body.
///  * §9.2.2.1 plain always: the process must be guaranteed to advance
///    simulation time on every iteration, else it is a zero-delay livelock
///    (a reference simulator: "always process does not have any delay").
/// IEEE 1800-2017 §11.5.1: the bounds of a constant part-select `[l:r]`
/// must be constant expressions; only the indexed forms (`+:` / `-:`) take
/// a variable base (their WIDTH must still be constant). Every engine used
/// to evaluate such a bound at run time from the variable's current value.
pub(super) fn validate_constant_part_select_bounds(elab: &ElaboratedModule) -> Result<(), String> {
    use crate::ast::expr::{ExprKind, Expression, RangeKind};
    use crate::ast::stmt::{Statement, StatementKind};

    // A variable can hide a module parameter as well as a block parameter.
    // Copy the visible environment only when the block changes a binding.
    fn const_value(e: &Expression, locals: &HashMap<String, Value>, elab: &ElaboratedModule) -> Option<i64> {
        const_eval_i64_with_params(&with_sizes(e, locals, elab), Some(locals))
    }
    /// `e` with its `$bits` of signals replaced by their sizes (§20.6.2).
    fn with_sizes<'a>(
        e: &'a Expression,
        locals: &HashMap<String, Value>,
        elab: &ElaboratedModule,
    ) -> std::borrow::Cow<'a, Expression> {
        if !expr_mentions_bits(e) {
            return std::borrow::Cow::Borrowed(e);
        }
        std::borrow::Cow::Owned(prebind_bits_of_signals(e, &elab.signals, locals, "", &elab.typedefs,
            &elab.typedef_types, &elab.packed_struct_fields, &elab.arrays))
    }
    /// §11.2.1, §20.3: a cast can fold an unbound time read to zero.
    /// Check before folding and skip type queries such as `$bits($time)`.
    fn reads_time(e: &Expression) -> bool {
        if let ExprKind::SystemCall(call) = &e.kind {
            if delays::unevaluated_operand_call(&call.name) {
                return call.args.iter().skip(1).any(reads_time);
            }
            if matches!(call.name.as_str(),
                "$time" | "$stime" | "$realtime" | "$__xz_time_at" | "$__xz_stime_at" | "$__xz_realtime_at")
            {
                return true;
            }
        }
        let mut found = false;
        for_each_expr_child(e, &mut |child| found = found || reads_time(child));
        found
    }
    /// §11.2.1: is `e` constant although `const_value` has no integer for it,
    /// as for a real or a string? Each name in it must be a constant, a
    /// function or a type, and each system function a conversion or a real
    /// math function (§20.5, §20.8.2).
    fn is_constant(e: &Expression, locals: &HashMap<String, Value>, elab: &ElaboratedModule) -> bool {
        let mut constant = true;
        for_each_sub_expr(&with_sizes(e, locals, elab), &mut |x| {
            constant &= match &x.kind {
                ExprKind::Ident(h) => {
                    let name = &h.path[0].name.name;
                    locals.contains_key(name)
                        || elab.functions.contains_key(name)
                        || elab.typedefs.contains_key(name)
                }
                ExprKind::SystemCall(call) => {
                    is_cast_call(&call.name)
                        || const_real_math_arity(&call.name).is_some()
                        || matches!(
                            call.name.as_str(),
                            "$clog2"
                                | "$signed"
                                | "$unsigned"
                                | "$rtoi"
                                | "$itor"
                                | "$realtobits"
                                | "$bitstoreal"
                                | "$shortrealtobits"
                                | "$bitstoshortreal"
                        )
                }
                _ => true,
            };
        });
        constant
    }
    /// The rule applies to a PACKED vector only. A queue, dynamic, unpacked
    /// or associative array, and a string, take variable slice bounds
    /// (§7.10.4, §7.5.2, §6.16), and a base that is not a plain identifier
    /// (an element or a member) has no type here to decide by, so it is
    /// left alone.
    fn packed_base(expr: &Expression, elab: &ElaboratedModule) -> bool {
        let ExprKind::Ident(h) = &expr.kind else {
            return false;
        };
        if h.path.len() != 1 || !h.path[0].selects.is_empty() {
            return false;
        }
        let n = h.path[0].name.name.as_str();
        !(elab.queue_vars.contains(n)
            || elab.dynamic_arrays.contains(n)
            || elab.arrays.contains_key(n)
            || elab.arrays_2d.contains_key(n)
            || elab.arrays_nd.contains_key(n)
            || elab.associative_arrays.contains_key(n)
            || elab.string_signals.contains(n))
            && elab.signals.contains_key(n)
    }
    fn walk_expr(e: &Expression, elab: &ElaboratedModule, locals: &HashMap<String, Value>) -> Result<(), String> {
        match &e.kind {
            ExprKind::RangeSelect(bx_range_select2) => {let (expr, kind, left, right) = (&bx_range_select2.expr, &bx_range_select2.kind, &bx_range_select2.left, &bx_range_select2.right);
                walk_expr(expr, elab, locals)?;
                walk_expr(left, elab, locals)?;
                walk_expr(right, elab, locals)?;
                if !packed_base(expr, elab) {
                    return Ok(());
                }
                match kind {
                    RangeKind::Constant => {
                        if const_value(left, locals, elab).is_none() || const_value(right, locals, elab).is_none() {
                            return Err(span_error(
                                elab,
                                e.span,
                                "the bounds of a part-select `[l:r]` must be constant \
                                 expressions; use `[base +: width]` or `[base -: width]` for a \
                                 variable base (IEEE 1800-2017 §11.5.1)",
                            ));
                        }
                    }
                    RangeKind::IndexedUp | RangeKind::IndexedDown => {
                        if const_value(right, locals, elab).is_none() {
                            return Err(span_error(
                                elab,
                                e.span,
                                "the width of an indexed part-select must be a constant \
                                 expression (IEEE 1800-2017 §11.5.1)",
                            ));
                        }
                    }
                }
                Ok(())
            }
            ExprKind::Unary { operand, .. } => walk_expr(operand, elab, locals),
            ExprKind::Binary { left, right, .. } => {
                walk_expr(left, elab, locals)?;
                walk_expr(right, elab, locals)
            }
            ExprKind::Conditional {
                condition,
                then_expr,
                else_expr,
            } => {
                walk_expr(condition, elab, locals)?;
                walk_expr(then_expr, elab, locals)?;
                walk_expr(else_expr, elab, locals)
            }
            ExprKind::Concatenation(v) => v.iter().try_for_each(|x| walk_expr(x, elab, locals)),
            ExprKind::Replication(bx_replication1) => {let (count, exprs) = (&bx_replication1.count, &bx_replication1.exprs);
                walk_expr(count, elab, locals)?;
                exprs.iter().try_for_each(|x| walk_expr(x, elab, locals))
            }
            ExprKind::Call(bx_call2) => {let (func, args) = (&bx_call2.func, &bx_call2.args);
                walk_expr(func, elab, locals)?;
                args.iter().try_for_each(|x| walk_expr(x, elab, locals))
            }
            ExprKind::SystemCall(bx_system_call1) => { let args = &bx_system_call1.args; args.iter().try_for_each(|x| walk_expr(x, elab, locals)) },
            ExprKind::Inside(bx_inside1) => {let (expr, ranges) = (&bx_inside1.expr, &bx_inside1.ranges);
                walk_expr(expr, elab, locals)?;
                ranges.iter().try_for_each(|x| walk_expr(x, elab, locals))
            }
            ExprKind::MemberAccess(bx_member_access4) => { let expr = &bx_member_access4.expr; walk_expr(expr, elab, locals) },
            ExprKind::Index { expr, index } => {
                walk_expr(expr, elab, locals)?;
                walk_expr(index, elab, locals)
            }
            ExprKind::Range(a, b) => {
                walk_expr(a, elab, locals)?;
                walk_expr(b, elab, locals)
            }
            ExprKind::Paren(x) => walk_expr(x, elab, locals),
            _ => Ok(()),
        }
    }
    fn walk_stmt(st: &Statement, elab: &ElaboratedModule, locals: &HashMap<String, Value>) -> Result<(), String> {
        match &st.kind {
            StatementKind::BlockingAssign { lvalue, rvalue }
            | StatementKind::NonblockingAssign { lvalue, rvalue, .. } => {
                walk_expr(lvalue, elab, locals)?;
                walk_expr(rvalue, elab, locals)
            }
            StatementKind::Expr(e) => walk_expr(e, elab, locals),
            StatementKind::If {
                condition,
                then_stmt,
                else_stmt,
                ..
            } => {
                walk_expr(condition, elab, locals)?;
                walk_stmt(then_stmt, elab, locals)?;
                if let Some(e) = else_stmt {
                    walk_stmt(e, elab, locals)?;
                }
                Ok(())
            }
            StatementKind::Case { expr, items, .. } => {
                walk_expr(expr, elab, locals)?;
                for it in items {
                    it.patterns.iter().try_for_each(|x| walk_expr(x, elab, locals))?;
                    walk_stmt(&it.stmt, elab, locals)?;
                }
                Ok(())
            }
            StatementKind::For {
                condition,
                step,
                body,
                ..
            } => {
                if let Some(c) = condition {
                    walk_expr(c, elab, locals)?;
                }
                step.iter().try_for_each(|x| walk_expr(x, elab, locals))?;
                walk_stmt(body, elab, locals)
            }
            StatementKind::Foreach { array, body, .. } => {
                walk_expr(array, elab, locals)?;
                walk_stmt(body, elab, locals)
            }
            StatementKind::While { condition, body }
            | StatementKind::DoWhile { body, condition } => {
                walk_expr(condition, elab, locals)?;
                walk_stmt(body, elab, locals)
            }
            StatementKind::Repeat { count, body } => {
                walk_expr(count, elab, locals)?;
                walk_stmt(body, elab, locals)
            }
            StatementKind::Forever { body } | StatementKind::ForeverTail { body } => {
                walk_stmt(body, elab, locals)
            }
            StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
                let mut inner = std::borrow::Cow::Borrowed(locals);
                for x in stmts {
                    if let StatementKind::ParamDecl { declarators, .. } = &x.kind {
                        for d in declarators {
                            if let Some(init) = &d.init
                                && reads_time(init)
                            {
                                return Err(span_error(elab, init.span,
                                    "a block parameter cannot depend on simulation time (IEEE 1800-2023 §11.2.1, §20.3)"));
                            }
                            // An unresolved initializer cannot prove that a
                            // select is constant, even when an outer name is.
                            // For a constant without an integer value any
                            // value will do: only constancy is checked here.
                            let v = d.init.as_ref().and_then(|e| {
                                const_value(e, &inner, elab)
                                    .or_else(|| is_constant(e, &inner, elab).then_some(0))
                            });
                            if let Some(v) = v {
                                let mut value = Value::from_u64(v as u64, 64);
                                value.is_signed = true;
                                inner.to_mut().insert(d.name.name.clone(), value);
                            } else if inner.contains_key(&d.name.name) {
                                inner.to_mut().remove(&d.name.name);
                            }
                        }
                    }
                    // §23.9: a variable hides an outer block's parameter of the
                    // same name (§6.20.1), and a variable is no constant bound
                    // (§11.5.1).
                    if let StatementKind::VarDecl { declarators, .. } = &x.kind {
                        for d in declarators {
                            if inner.contains_key(&d.name.name) {
                                inner.to_mut().remove(&d.name.name);
                            }
                        }
                    }
                    walk_stmt(x, elab, &inner)?;
                }
                Ok(())
            }
            StatementKind::TimingControl { stmt, .. } => walk_stmt(stmt, elab, locals),
            _ => Ok(()),
        }
    }
    let locals = &elab.parameters;
    for ca in &elab.continuous_assigns {
        walk_expr(&ca.lhs_expr(), elab, locals)?;
        walk_expr(&ca.rhs_expr(), elab, locals)?;
    }
    for ab in &elab.always_blocks {
        walk_stmt(&ab.stmt, elab, locals)?;
    }
    for pa in &elab.pending_always {
        walk_stmt(&pa.source, elab, locals)?;
    }
    for ib in elab.initial_blocks.iter().chain(&elab.program_initial_blocks).chain(&elab.final_blocks) {
        walk_stmt(&ib.stmt, elab, locals)?;
    }
    Ok(())
}

fn process_keyword(k: crate::ast::decl::AlwaysKind) -> &'static str {
    use crate::ast::decl::AlwaysKind;
    match k {
        AlwaysKind::AlwaysComb => "always_comb",
        AlwaysKind::AlwaysLatch => "always_latch",
        AlwaysKind::AlwaysFf => "always_ff",
        AlwaysKind::Always => "always",
    }
}

// §9.2.2 and §9.2.3: reject a control directly executing in a
// structured procedure that must finish without suspending.  Also walks
// expressions for intra-assignment-timing marker calls, which are illegal
// in an `always_comb` / `always_latch` body (§9.2.2.2/§9.2.2.3) and in a
// `final` procedure (§9.2.3).

// §9.4.5 intra-assignment timing is canonicalized pre-parse into marker
// system calls (`$__xz_intra_delay`, `$__xz_intra_ev`, `$__xz_intra_evl`,
// `$__xz_intra_cycle`). In an `always_comb` / `always_latch` body that timing
// is illegal (§9.2.2.2/§9.2.2.3); the reference simulator rejects `y = #5 a`
// there. (A plain `always` / `always_ff` may carry one.)
fn walk_expr_forbid_markers(e: &crate::ast::expr::Expression) -> bool {
    match &e.kind {
        ExprKind::SystemCall(bx_system_call2) => {let name = &bx_system_call2.name;
            name == "$__xz_intra_delay"
                || name == "$__xz_intra_ev"
                || name == "$__xz_intra_evl"
                || name == "$__xz_intra_cycle"
        }
        ExprKind::Paren(x) | ExprKind::Unary { operand: x, .. } => {
            walk_expr_forbid_markers(x)
        }
        ExprKind::Binary { left, right, .. } => {
            walk_expr_forbid_markers(left) || walk_expr_forbid_markers(right)
        }
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => {
            walk_expr_forbid_markers(condition)
                || walk_expr_forbid_markers(then_expr)
                || walk_expr_forbid_markers(else_expr)
        }
        ExprKind::Index { expr, index } => {
            walk_expr_forbid_markers(expr) || walk_expr_forbid_markers(index)
        }
        ExprKind::RangeSelect(bx_range_select3) => {let (expr, left, right) = (&bx_range_select3.expr, &bx_range_select3.left, &bx_range_select3.right);
            walk_expr_forbid_markers(expr)
                || walk_expr_forbid_markers(left)
                || walk_expr_forbid_markers(right)
        }
        ExprKind::Concatenation(xs) => xs.iter().any(walk_expr_forbid_markers),
        ExprKind::Replication(bx_replication2) => {let (count, exprs) = (&bx_replication2.count, &bx_replication2.exprs);
            walk_expr_forbid_markers(count) || exprs.iter().any(walk_expr_forbid_markers)
        }
        ExprKind::Call(bx_call3) => {let (func, args) = (&bx_call3.func, &bx_call3.args);
            walk_expr_forbid_markers(func) || args.iter().any(walk_expr_forbid_markers)
        }
        ExprKind::MemberAccess(bx_member_access5) => { let expr = &bx_member_access5.expr; walk_expr_forbid_markers(expr) },
        ExprKind::Inside(bx_inside2) => {let (expr, ranges) = (&bx_inside2.expr, &bx_inside2.ranges);
            walk_expr_forbid_markers(expr) || ranges.iter().any(walk_expr_forbid_markers)
        }
        ExprKind::AssignmentPattern(items) => items.iter().any(|it| match it {
            crate::ast::expr::AssignmentPatternItem::Ordered(e)
            | crate::ast::expr::AssignmentPatternItem::Named(_, e)
            | crate::ast::expr::AssignmentPatternItem::Typed(_, e)
            | crate::ast::expr::AssignmentPatternItem::Default(e) => {
                walk_expr_forbid_markers(e)
            }
            crate::ast::expr::AssignmentPatternItem::Keyed(k, v) => {
                walk_expr_forbid_markers(k) || walk_expr_forbid_markers(v)
            }
        }),
        ExprKind::TypedPattern { pattern, .. } => walk_expr_forbid_markers(pattern),
        ExprKind::StreamOp(bx_stream_op) => { let exprs = &bx_stream_op.exprs; exprs.iter().any(walk_expr_forbid_markers) },
        _ => false,
    }
}

fn walk_forbid(s: &Statement, k: Option<crate::ast::decl::AlwaysKind>) -> Result<(), String> {
    use crate::ast::stmt::{JoinType, TimingControl};
    let error = |control: &str| {
        let (procedure, section) = match k {
            Some(k) => (format!("an {} process", process_keyword(k)), "IEEE 1800-2017 §9.2.2"),
            None => ("a final procedure".to_string(), "IEEE 1800-2023 §9.2.3"),
        };
        Err(format!(
            "error: {control} is not allowed in {procedure} ({section})"
        ))
    };
    // Intra-assignment timing and `wait_order` are blocking controls that
    // suspend the procedure: illegal in `final` and in an `always_comb` /
    // `always_latch` body (§9.2.2.2/§9.2.2.3/§9.2.3), but legal in `always` /
    // `always_ff` (which admit a leading event control).
    let strict_blocking = |k: &Option<crate::ast::decl::AlwaysKind>| {
        k.is_none()
            || matches!(
                k,
                Some(crate::ast::decl::AlwaysKind::AlwaysComb
                    | crate::ast::decl::AlwaysKind::AlwaysLatch)
            )
    };
    match &s.kind {
        StatementKind::TimingControl { control, .. } => match control {
            TimingControl::Delay(_) => error("a blocking delay"),
            TimingControl::Event(_) => error("an event control"),
        },
        StatementKind::Wait { .. } | StatementKind::WaitFork => error("a wait statement"),
        StatementKind::WaitOrder { .. } if strict_blocking(&k) => error("a wait_order statement"),
        StatementKind::BlockingAssign { rvalue, .. }
            if strict_blocking(&k) && walk_expr_forbid_markers(rvalue) =>
        {
            error("an intra-assignment timing control")
        }
        StatementKind::NonblockingAssign { rvalue, .. }
            if k.is_none() && walk_expr_forbid_markers(rvalue) =>
        {
            error("an intra-assignment timing control")
        }
        StatementKind::Expr(e) => {
            if strict_blocking(&k) && walk_expr_forbid_markers(e) {
                error("an intra-assignment timing control")
            } else {
                Ok(())
            }
        }
        StatementKind::VarDecl { declarators, .. } => {
            for d in declarators {
                if strict_blocking(&k) && d.init.as_deref().is_some_and(walk_expr_forbid_markers)
                {
                    return error("an intra-assignment timing control");
                }
            }
            Ok(())
        }
        StatementKind::ParBlock { join_type: JoinType::JoinNone, .. } if k.is_none() => Ok(()),
        StatementKind::ParBlock { .. } if k.is_none() => error("a blocking fork"),
        StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
            for st in stmts {
                walk_forbid(st, k)?;
            }
            Ok(())
        }
        StatementKind::If {
            then_stmt,
            else_stmt,
            ..
        } => {
            walk_forbid(then_stmt, k)?;
            if let Some(e) = else_stmt {
                walk_forbid(e, k)?;
            }
            Ok(())
        }
        StatementKind::Assertion(assertion) if !assertion.is_property && !assertion.is_sequence => {
            for action in [assertion.action.as_deref(), assertion.else_action.as_deref()]
                .into_iter()
                .flatten()
            {
                walk_forbid(action, k)?;
            }
            Ok(())
        }
        StatementKind::Case { items, .. } => {
            for it in items {
                walk_forbid(&it.stmt, k)?;
            }
            Ok(())
        }
        StatementKind::For { body, .. }
        | StatementKind::While { body, .. }
        | StatementKind::DoWhile { body, .. }
        | StatementKind::Forever { body }
        | StatementKind::Repeat { body, .. }
        | StatementKind::Foreach { body, .. } => walk_forbid(body, k),
        _ => Ok(()),
    }
}


pub(super) fn validate_final_procedure(stmt: &Statement) -> Result<(), String> {
    if stmt_contains_nonblocking(stmt) {
        return Err("final procedures cannot contain nonblocking assignments (IEEE 1800-2023 §9.2.3)".to_string());
    }
    if sv_parser::strict_checks() {
        walk_forbid(stmt, None)?;
    }
    Ok(())
}

pub(super) fn validate_process_controls(elab: &ElaboratedModule) -> Result<(), String> {
    use crate::ast::decl::AlwaysKind;
    use crate::ast::expr::{ExprKind, NumberLiteral};
    use crate::ast::stmt::{JoinType, Statement, StatementKind, TimingControl};

    // §9.2.2.3: does the body read at least one identifier (its inferred
    // sensitivity)? A latch with an empty sensitivity list is illegal.
    fn expr_reads_ident(e: &crate::ast::expr::Expression) -> bool {
        match &e.kind {
            ExprKind::Ident(_) => true,
            ExprKind::Paren(x) | ExprKind::Unary { operand: x, .. } => expr_reads_ident(x),
            ExprKind::Binary { left, right, .. } => {
                expr_reads_ident(left) || expr_reads_ident(right)
            }
            ExprKind::Conditional {
                condition,
                then_expr,
                else_expr,
            } => {
                expr_reads_ident(condition)
                    || expr_reads_ident(then_expr)
                    || expr_reads_ident(else_expr)
            }
            ExprKind::Index { expr, index } => expr_reads_ident(expr) || expr_reads_ident(index),
            ExprKind::RangeSelect(bx_range_select4) => { let (expr, left, right) = (&bx_range_select4.expr, &bx_range_select4.left, &bx_range_select4.right); expr_reads_ident(expr) || expr_reads_ident(left) || expr_reads_ident(right) },
            ExprKind::Concatenation(xs) => xs.iter().any(expr_reads_ident),
            ExprKind::Replication(bx_replication3) => {let (count, exprs) = (&bx_replication3.count, &bx_replication3.exprs);
                expr_reads_ident(count) || exprs.iter().any(expr_reads_ident)
            }
            ExprKind::Call(bx_call4) => {let (func, args) = (&bx_call4.func, &bx_call4.args);
                // A function call's return generally depends on its arguments
                // AND on whatever module vars it reads — either way the latch
                // has a live sensitivity. Treat any call as a read.
                expr_reads_ident(func) || args.iter().any(expr_reads_ident) || true
            }
            ExprKind::MemberAccess(bx_member_access6) => { let expr = &bx_member_access6.expr; expr_reads_ident(expr) },
            ExprKind::Inside(bx_inside3) => {let (expr, ranges) = (&bx_inside3.expr, &bx_inside3.ranges);
                expr_reads_ident(expr) || ranges.iter().any(expr_reads_ident)
            }
            ExprKind::AssignmentPattern(items) => items.iter().any(|it| match it {
                crate::ast::expr::AssignmentPatternItem::Ordered(e)
                | crate::ast::expr::AssignmentPatternItem::Named(_, e)
                | crate::ast::expr::AssignmentPatternItem::Typed(_, e)
                | crate::ast::expr::AssignmentPatternItem::Default(e) => expr_reads_ident(e),
                crate::ast::expr::AssignmentPatternItem::Keyed(k, v) => {
                    expr_reads_ident(k) || expr_reads_ident(v)
                }
            }),
            ExprKind::TypedPattern { pattern, .. } => expr_reads_ident(pattern),
            ExprKind::StreamOp(bx_stream_op1) => { let exprs = &bx_stream_op1.exprs; exprs.iter().any(expr_reads_ident) },
            ExprKind::SystemCall(bx_system_call3) => { let args = &bx_system_call3.args; args.iter().any(expr_reads_ident) },
            _ => false,
        }
    }
    fn stmt_reads_ident(s: &Statement) -> bool {
        match &s.kind {
            StatementKind::BlockingAssign { rvalue, .. }
            | StatementKind::NonblockingAssign { rvalue, .. } => expr_reads_ident(rvalue),
            StatementKind::VarDecl { declarators, .. } => declarators
                .iter()
                .any(|d| d.init.as_deref().is_some_and(expr_reads_ident)),
            StatementKind::If {
                condition,
                then_stmt,
                else_stmt,
                ..
            } => {
                expr_reads_ident(condition)
                    || stmt_reads_ident(then_stmt)
                    || else_stmt.as_ref().is_some_and(|e| stmt_reads_ident(e))
            }
            StatementKind::Case { expr, items, .. } => {
                expr_reads_ident(expr)
                    || items.iter().any(|it| {
                        it.patterns.iter().any(expr_reads_ident) || stmt_reads_ident(&it.stmt)
                    })
            }
            StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
                stmts.iter().any(stmt_reads_ident)
            }
            StatementKind::For {
                init,
                condition,
                step,
                body,
            } => {
                init.iter().any(|fi| match fi {
                    crate::ast::stmt::ForInit::VarDecl { init, .. } => expr_reads_ident(init),
                    crate::ast::stmt::ForInit::Assign { rvalue, .. } => expr_reads_ident(rvalue),
                }) || condition.as_ref().is_some_and(expr_reads_ident)
                    || step.iter().any(expr_reads_ident)
                    || stmt_reads_ident(body)
            }
            StatementKind::While { condition, body }
            | StatementKind::DoWhile { body, condition } => {
                expr_reads_ident(condition) || stmt_reads_ident(body)
            }
            StatementKind::Repeat { count, body } => {
                expr_reads_ident(count) || stmt_reads_ident(body)
            }
            StatementKind::Forever { body } | StatementKind::Foreach { body, .. } => {
                stmt_reads_ident(body)
            }
            StatementKind::Expr(e) => expr_reads_ident(e),
            _ => false,
        }
    }

    // §9.2.2.1: CAN this statement block the always thread (advance simulation
    // time or wait on an event) before it loops? Deliberately OPTIMISTIC —
    // returns true whenever we cannot PROVE the statement completes in zero
    // time. Two things force optimism: (1) intra-assignment timing
    // (`x = #10 y`, `q <= #1 d`) is discarded by the parser, so an assignment
    // may carry a hidden delay; (2) an `always task();` may block inside the
    // (un-inlined) task body. We therefore reject only the structural cases we
    // can prove are zero-delay livelocks — chiefly `fork … join_none` and a
    // `join_any`/`join` whose parent unblocks at time 0 — which is exactly
    // what a reference simulator flags as "always process does not have any delay".
    fn is_literal_zero(e: &crate::ast::expr::Expression) -> bool {
        match &e.kind {
            ExprKind::Paren(x) => is_literal_zero(x),
            ExprKind::Number(bx_number)
                if matches!(&**bx_number, NumberLiteral::Integer { .. }) => {let NumberLiteral::Integer {  value, ..  } = &**bx_number else { unreachable!() };
                value.chars().filter(|c| *c != '_').all(|c| c == '0')
            }
            ExprKind::Number(__nr) => match &**__nr {
                NumberLiteral::Real(v) | NumberLiteral::Time(v) => *v == 0.0,
                _ => false,
            },
            _ => false,
        }
    }
    fn can_block(s: &Statement) -> bool {
        match &s.kind {
            StatementKind::TimingControl { control, .. } => match control {
                // `#0` is a zero delay (same time slot) — does not advance.
                TimingControl::Delay(e) => !is_literal_zero(e),
                TimingControl::Event(_) => true,
            },
            StatementKind::Wait { .. } | StatementKind::WaitFork => true,
            StatementKind::SeqBlock { stmts, .. } => stmts.iter().any(can_block),
            StatementKind::ParBlock {
                join_type, stmts, ..
            } => match join_type {
                // join: parent unblocks when the LAST child finishes.
                JoinType::Join => stmts.iter().any(can_block),
                // join_any: parent unblocks when the FIRST child finishes, so
                // every child must consume time for the parent to advance.
                JoinType::JoinAny => !stmts.is_empty() && stmts.iter().all(can_block),
                // join_none: parent never blocks on the children.
                JoinType::JoinNone => false,
            },
            StatementKind::Forever { body }
            | StatementKind::DoWhile { body, .. }
            | StatementKind::Repeat { body, .. }
            | StatementKind::While { body, .. }
            | StatementKind::For { body, .. }
            | StatementKind::Foreach { body, .. } => can_block(body),
            StatementKind::If {
                then_stmt,
                else_stmt,
                ..
            } => can_block(then_stmt) || else_stmt.as_ref().is_some_and(|e| can_block(e)),
            StatementKind::Case { items, .. } => items.iter().any(|it| can_block(&it.stmt)),
            // Assignments may carry (parser-discarded) intra-assignment timing;
            // an expression statement may be a time-consuming task call.
            StatementKind::BlockingAssign { .. }
            | StatementKind::NonblockingAssign { .. }
            | StatementKind::Expr(_) => true,
            _ => false,
        }
    }

    // Only fork-based bodies are flagged as no-delay livelocks here: a plain
    // `always` whose non-advancement comes from a bare zero-delay loop
    // (`always begin #0; end`, `always assign x = y;`) is left to the
    // runtime's zero-delay livelock guard, matching prior behavior. The
    // fork/join_none / min-zero-join_any cases (always4A / always4B) cannot be
    // caught at runtime the same way (they spawn children), so we reject them
    // at elaboration exactly as a reference simulator does.
    fn contains_fork(s: &Statement) -> bool {
        match &s.kind {
            StatementKind::ParBlock { .. } => true,
            StatementKind::SeqBlock { stmts, .. } => stmts.iter().any(contains_fork),
            StatementKind::TimingControl { stmt, .. } => contains_fork(stmt),
            StatementKind::If {
                then_stmt,
                else_stmt,
                ..
            } => contains_fork(then_stmt) || else_stmt.as_ref().is_some_and(|e| contains_fork(e)),
            StatementKind::Case { items, .. } => items.iter().any(|it| contains_fork(&it.stmt)),
            StatementKind::For { body, .. }
            | StatementKind::While { body, .. }
            | StatementKind::DoWhile { body, .. }
            | StatementKind::Forever { body }
            | StatementKind::Repeat { body, .. }
            | StatementKind::Foreach { body, .. }
            | StatementKind::Wait { stmt: body, .. } => contains_fork(body),
            _ => false,
        }
    }

    for ab in &elab.always_blocks {
        match ab.kind {
            AlwaysKind::AlwaysFf => {
                // §9.2.2.4: exactly ONE event control, and it must be the first
                // statement. Two legal spellings:
                //   (1) `always_ff @(posedge clk) begin … end`
                //         → the outer statement IS the event control; every
                //           statement in its body must be free of timing.
                //   (2) `always_ff begin @(posedge clk) …; … end`
                //         → the FIRST statement inside the block is the event
                //           control; the remaining statements must be free of
                //           timing.
                // Any further `@…`/`#…`/`wait` in the body is illegal.
                match &ab.stmt.kind {
                    StatementKind::TimingControl {
                        control: TimingControl::Event(_),
                        stmt,
                    } => {
                        walk_forbid(stmt, Some(AlwaysKind::AlwaysFf))?;
                    }
                    StatementKind::SeqBlock { stmts, .. }
                        if matches!(
                            stmts
                                .iter()
                                .find(|s| !matches!(
                                    s.kind,
                                    StatementKind::VarDecl { .. }
                                        | StatementKind::ParamDecl { .. }
                                        | StatementKind::Typedef(_)
                                ))
                                .map(|s| &s.kind),
                            Some(StatementKind::TimingControl {
                                control: TimingControl::Event(_),
                                ..
                            })
                        ) =>
                    {
                        let mut peeled = false;
                        for st in stmts.iter() {
                            if !peeled
                                && matches!(
                                    st.kind,
                                    StatementKind::VarDecl { .. }
                                        | StatementKind::ParamDecl { .. }
                                        | StatementKind::Typedef(_)
                                )
                            {
                                continue;
                            }
                            if !peeled {
                                peeled = true;
                                if let StatementKind::TimingControl { stmt, .. } = &st.kind {
                                    walk_forbid(stmt, Some(AlwaysKind::AlwaysFf))?;
                                }
                            } else {
                                walk_forbid(st, Some(AlwaysKind::AlwaysFf))?;
                            }
                        }
                    }
                    _ => {
                        return Err(
                            "error: the first statement of an always_ff process must be an \
                             event control statement (IEEE 1800-2017 §9.2.2.4)"
                                .into(),
                        );
                    }
                }
            }
            AlwaysKind::AlwaysComb => {
                walk_forbid(&ab.stmt, Some(AlwaysKind::AlwaysComb))?;
            }
            AlwaysKind::AlwaysLatch => {
                walk_forbid(&ab.stmt, Some(AlwaysKind::AlwaysLatch))?;
                if !stmt_reads_ident(&ab.stmt) {
                    return Err(
                        "error: always_latch process has no event control — its inferred \
                         sensitivity list is empty (IEEE 1800-2017 §9.2.2.3)"
                            .into(),
                    );
                }
            }
            AlwaysKind::Always => {
                if !can_block(&ab.stmt) && contains_fork(&ab.stmt) {
                    return Err(
                        "error: always process does not have any delay; a zero-delay infinite \
                         loop will occur (IEEE 1800-2017 §9.2.2.1)"
                            .into(),
                    );
                }
            }
        }
    }
    Ok(())
}

/// IEEE 1800-2023 §8.20.5: enforcement of the `:final` specifier.
///
/// Two checks:
///   1. `class :final X` — no class may declare `extends X`.
///   2. `function :final foo` — no derived class may declare a method
///      named `foo` anywhere in its ancestor chain.
pub(super) fn validate_final_method_overrides(elab: &ElaboratedModule) -> Result<(), String> {
    for (cname, cdef) in &elab.classes {
        // Direct-parent class-level :final check.
        if let Some(parent_name) = &cdef.extends {
            if let Some(parent) = elab.classes.get(parent_name) {
                if parent.is_final {
                    return Err(span_error(
                        elab,
                        cdef.span,
                        &format!(
                            "Class '{}' extends `final` class '{}' (IEEE 1800-2023 §8.20.5)",
                            cname, parent_name
                        ),
                    ));
                }
            }
        }
        // Walk every strict ancestor for `:final` methods (with cycle guard).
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
            for (mname, pmethod) in parent.methods.iter() {
                if method_is_final(pmethod)
                    && let Some(cm) = cdef.methods.get(mname)
                {
                    return Err(span_error(
                        elab,
                        cm.span,
                        &format!(
                            "Class '{}' overrides `:final` method '{}' from ancestor '{}' (IEEE 1800-2023 §8.20.5)",
                            cname, mname, parent_name
                        ),
                    ));
                }
            }
            cur = parent.extends.clone();
        }
    }
    Ok(())
}

/// IEEE 1800-2017 §28.8: "The bidirectional terminals of the pass switches
/// shall be connected only to scalar nets or bit-selects of vector nets."
/// A part-select (constant or indexed) as a `tran`/`tranif` terminal is
/// therefore illegal and must be diagnosed, not silently dropped by
/// `resolve_bidirectional_switches`. A whole vector net and a concatenation
/// of scalar nets/bit-selects stay accepted, as they are today.
pub(super) fn validate_tran_switch_terminals(elab: &ElaboratedModule, gi: &GateInstantiation) -> Result<(), String> {
    use crate::ast::expr::{ExprKind, Expression};

    fn check_terminal(elab: &ElaboratedModule, e: &Expression) -> Result<(), String> {
        match &e.kind {
            ExprKind::RangeSelect(_) => Err(span_error(
                elab,
                e.span,
                "a part-select is not a legal bidirectional terminal of a pass \
                 switch; the terminals shall be connected only to scalar nets \
                 or bit-selects of vector nets (IEEE 1800-2017 §28.8)",
            )),
            ExprKind::Paren(inner) => check_terminal(elab, inner),
            ExprKind::Concatenation(parts) => {
                for part in parts {
                    check_terminal(elab, part)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    // Check the written terminal before port substitution or gate expansion.
    // §28.3.6 distributes a vector connection across an array of primitives.
    if is_tran_switch(&gi.gate_type) {
        for inst in &gi.instances {
            if inst.dimensions.is_empty() {
                for term in inst.terminals.iter().take(2) {
                    check_terminal(elab, term)?;
                }
            }
        }
    }
    Ok(())
}
