use super::*;

/// An identifier or call in an inlined sub-instance body that NOTHING in the
/// design declares is an error — the reference tooling rejects it at
/// elaboration. The per-module validator only ever saw the TOP module's
/// blocks; sub-instance bodies are inlined afterwards and were never checked,
/// so `chk_always(...)` in an RTL module bound to a stale header that lacked
/// it simply never ran (assertions silently vanished), and a typo'd signal in
/// a child read x for the whole run.
///
/// §23.9, §23.8.1: the binding of a head decides (`head_verdict`). A head the
/// binder did not walk, or an upward path head, keeps the "declared nowhere"
/// bar: a bare name is accepted if the instance's own module declares it
/// (`local_names`, ports, interfaces), the body declares it, any elaborated
/// table knows it under any scope, or any definition in the design declares it.
pub(super) fn validate_inlined_bodies(
    elab: &ElaboratedModule,
    definitions: &HashMap<String, Definition>,
) -> Result<(), String> {
    let mut known = collect_design_declared_names(definitions, true);
    // §23.11: instances that compilation-unit binds add.
    UNIT_BIND_INSTANCES.with(|s| known.extend(s.borrow().names.iter().cloned()));
    extend_elaborated_decl_leaves(elab, &mut known);

    // §23.6: a named block of any process is a scope the module's other
    // processes may name (`blk.v`).
    let mut block_labels: HashSet<String> = HashSet::default();
    for p in &elab.pending_always {
        collect_block_labels(&p.source, &mut block_labels);
    }
    for p in &elab.pending_initial {
        collect_block_labels(&p.source, &mut block_labels);
    }
    let known: HashSet<String> = if block_labels.is_empty() {
        known
    } else {
        let mut k = known;
        k.extend(block_labels);
        k
    };
    // One check per distinct source body: sibling instances share the Rc.
    let mut seen: HashSet<usize> = HashSet::default();
    // Per body, its calls the binding leaves upward, checked per instance.
    let mut upward_calls: HashMap<usize, Vec<(String, Span)>> = HashMap::default();
    // Per body, the heads of its hierarchical names the binding leaves
    // upward (§23.8), checked per instance.
    let mut upward_paths: HashMap<usize, Vec<(String, Span)>> = HashMap::default();
    let mut first: Option<(String, Span, String)> = None;
    let mut check_body =
        |source_ptr: usize,
         ctx: &RewriteCtx,
         locals: &HashSet<String>,
         visit: &mut dyn FnMut(&mut dyn FnMut(&Expression))| {
            if first.is_some() {
                return;
            }
            if seen.insert(source_ptr) {
                let calls = upward_calls.entry(source_ptr).or_default();
                let paths = upward_paths.entry(source_ptr).or_default();
                let mut roles = HeadRoles::new();
                let mut check_expr = |e: &Expression| {
                    for_each_sub_expr(e, &mut |x| {
                        if first.is_some() {
                            return;
                        }
                        roles.note(x);
                        let ExprKind::Ident(h) = &x.kind else { return };
                        let Some(head) = h.path.first() else { return };
                        let raw = head.name.name.as_str();
                        let name = crate::sv_parser::strip_unit_scope_name(raw).unwrap_or(raw);
                        if name.starts_with('$')
                            || name.contains('.')
                            || matches!(
                                name,
                                "new"
                                    | "super"
                                    | "this"
                                    | "randomize"
                                    | "std"
                                    | "process"
                                    | "weak_reference"
                                    | "null"
                            )
                            || is_builtin_type_keyword(name)
                        {
                            return;
                        }
                        let role = roles.role(x);
                        let verdict = head_verdict(h, role);
                        // §23.8: the first segment of a hierarchical name
                        // (`b.y`, written as a path or as the base of a
                        // member select) that nothing here declares names a
                        // scope found by searching upward from the instance.
                        if !matches!(verdict, HeadVerdict::Undeclared)
                            && h.root.is_none()
                            && h.bound.is_upward()
                            && h.path[0].selects.is_empty()
                            && (h.path.len() > 1 || matches!(role, HeadRole::Path))
                            && !ctx.local_names.contains(name)
                            && !ctx.port_map.contains_key(name)
                            && !ctx.interface_map.contains_key(name)
                            && !ctx.type_binds.contains_key(name)
                            && !locals.contains(name)
                        {
                            paths.push((name.to_string(), x.span));
                            return;
                        }
                        match verdict {
                            HeadVerdict::Declared => return,
                            HeadVerdict::UpwardCall => {
                                calls.push((name.to_string(), x.span));
                                return;
                            }
                            HeadVerdict::Undeclared => {
                                first = Some((name.to_string(), x.span, ctx.owner.clone()));
                                return;
                            }
                            HeadVerdict::Unbound => {}
                        }
                        if h.root.is_some()
                            || h.path.len() != 1
                            || ctx.local_names.contains(name)
                            || ctx.port_map.contains_key(name)
                            || ctx.interface_map.contains_key(name)
                            || ctx.type_binds.contains_key(name)
                            || locals.contains(name)
                            || known.contains(name)
                        {
                            return;
                        }
                        first = Some((name.to_string(), x.span, ctx.owner.clone()));
                    });
                };
                visit(&mut check_expr);
            }
            // §23.8.1: each instance searches upward from where it sits.
            let inst = ctx.prefix.trim_end_matches('.');
            let upward = ctx.upward.borrow();
            if let Some((name, span)) = upward_calls
                .get(&source_ptr)
                .into_iter()
                .flatten()
                .find(|(n, _)| upward.find_subroutine(inst, n).is_none())
            {
                first.get_or_insert((name.clone(), *span, ctx.owner.clone()));
            }
            if let Some((name, span)) =
                upward_paths
                    .get(&source_ptr)
                    .into_iter()
                    .flatten()
                    .find(|(n, _)| {
                        !upward.packages.contains(n.as_str())
                            && matches!(upward.upward_head(inst, n), UpwardHead::Missing)
                            && !upward.indexed_child_upward(inst, n)
                    })
            {
                first.get_or_insert((name.clone(), *span, ctx.owner.clone()));
            }
        };
    for p in &elab.pending_always {
        let mut locals = HashSet::default();
        collect_stmt_declared_names(&p.source, &mut locals);
        add_construct_bound_names(&p.source, &mut locals);
        let src = &p.source;
        check_body(
            std::rc::Rc::as_ptr(src) as usize,
            &p.ctx,
            &locals,
            &mut |f| for_each_stmt_expr(src, f),
        );
    }
    for p in &elab.pending_initial {
        let mut locals = HashSet::default();
        collect_stmt_declared_names(&p.source, &mut locals);
        add_construct_bound_names(&p.source, &mut locals);
        let src = &p.source;
        check_body(
            std::rc::Rc::as_ptr(src) as usize,
            &p.ctx,
            &locals,
            &mut |f| for_each_stmt_expr(src, f),
        );
    }
    for p in &elab.pending_cont_assign {
        let locals = HashSet::default();
        let l = p.source_lhs();
        let r = &p.rhs_source;
        check_body(std::rc::Rc::as_ptr(r) as usize, &p.ctx, &locals, &mut |f| {
            f(&l);
            f(r);
        });
    }
    if let Some((name, span, owner)) = first {
        trace_undeclared(elab, definitions, &name, &owner, "", 1, &known);
        let loc = span_location_of(elab, span, &owner)
            .map(|l| format!(" at {}", l))
            .unwrap_or_default();
        return Err(format!("Undeclared identifier '{}'{}", name, loc));
    }
    validate_subroutine_bodies(elab, definitions, &known, Vec::new(), true)
}

/// Names a statement's constructs bind themselves, for the undeclared-name
/// checks: the §7.12 array-method iterator (`item`, or `x` in
/// `arr.find(x) with (x > 0)`) and the §18.11 `obj.randomize(v, w)` operands,
/// which name members of `obj`.
fn add_construct_bound_names(s: &Statement, locals: &mut HashSet<String>) {
    locals.insert("item".to_string());
    for_each_stmt_expr(s, &mut |e| {
        for_each_sub_expr(e, &mut |x| {
            let args = match &x.kind {
                ExprKind::WithClause { expr, .. } => match &expr.kind {
                    ExprKind::Call(bx_call) => { let args = &bx_call.args; args },
                    _ => return,
                },
                // §18.11: `obj.randomize(v, w)` names members of `obj`.
                ExprKind::Call(bx_call1) => { let (func, args) = (&bx_call1.func, &bx_call1.args); match &func.kind {
                    ExprKind::MemberAccess(bx_member_access) if bx_member_access.member.name == "randomize" => { let _member = &bx_member_access.member; args },
                    ExprKind::Ident(bx_ident)
                        if (&**bx_ident).path.len() > 1
                            && (&**bx_ident).path.last().is_some_and(|s| s.name.name == "randomize") =>
                    { let _h = &**bx_ident;
                        args
                    }
                    _ => return,
                } },
                // §12.6.2 / §12.6.3: `matches` pattern bindings are local to
                // subsequent `&&&` clauses and the true-arm / consequent.
                ExprKind::Matches { pattern, .. } => {
                    let mut bound = Vec::new();
                    collect_pattern_bindings(pattern, &mut bound);
                    locals.extend(bound);
                    return;
                }
                _ => return,
            };
            for a in args {
                if let ExprKind::Ident(bx_ident1) = &a.kind { let h = &**bx_ident1;
                    if h.path.len() == 1 {
                        locals.insert(h.path[0].name.name.clone());
                    }
                }
            }
        })
    });
}

/// One task/function body to check.
struct SubroutineBody<'a> {
    /// Definition it lives in, for the source location.
    owner: &'a str,
    /// Class whose members it may name bare: the enclosing class of a method,
    /// or the `C` of an out-of-class `C::m` body; empty otherwise.
    class: String,
    /// The subroutine's own name (a function's return variable).
    name: &'a str,
    ports: &'a [crate::ast::decl::FunctionPort],
    items: &'a [Statement],
}

impl<'a> SubroutineBody<'a> {
    fn local_names(&self) -> HashSet<String> {
        let mut locals: HashSet<String> = HashSet::default();
        locals.insert(self.name.to_string());
        for p in self.ports {
            locals.insert(p.name.name.clone());
        }
        for s in self.items {
            collect_stmt_declared_names(s, &mut locals);
        }
        for s in self.items {
            add_construct_bound_names(s, &mut locals);
        }
        locals
    }

    fn task(owner: &'a str, class: &str, t: &'a TaskDeclaration) -> Self {
        let class = Self::class_scope(class, &t.name);
        SubroutineBody {
            owner,
            class,
            name: &t.name.name.name,
            ports: &t.ports,
            items: &t.items,
        }
    }

    fn function(owner: &'a str, class: &str, f: &'a FunctionDeclaration) -> Self {
        let class = Self::class_scope(class, &f.name);
        SubroutineBody {
            owner,
            class,
            name: &f.name.name.name,
            ports: &f.ports,
            items: &f.items,
        }
    }

    /// §8.24/§23.9 (#842): preserve the complete owner of a nested method.
    /// A bare last component could name an unrelated class, while a body
    /// written inside its enclosing class has a relative class scope.
    fn class_scope(enclosing: &str, name: &crate::ast::types::TypeName) -> String {
        let scope = name.scope_prefix();
        if scope.is_empty() {
            enclosing.to_string()
        } else if enclosing.is_empty() {
            scope
        } else {
            nested_scope_name(enclosing, &scope)
        }
    }
}

fn class_bodies<'a>(owner: &'a str, c: &'a ClassDeclaration, out: &mut Vec<SubroutineBody<'a>>) {
    for it in &c.items {
        match it {
            ClassItem::Method(m) => match &m.kind {
                ClassMethodKind::Function(f) => {
                    out.push(SubroutineBody::function(owner, &c.name.name, f))
                }
                ClassMethodKind::Task(t) => out.push(SubroutineBody::task(owner, &c.name.name, t)),
                _ => {}
            },
            ClassItem::Class(inner) => class_bodies(owner, inner, out),
            _ => {}
        }
    }
}

/// §23.9, §26.3: a bare array written by a package class method cannot
/// come from a module instance. Diagnose it before building the hierarchy,
/// even if another definition happens to declare the same name (#721).
pub(super) fn validate_package_writes(
    elab: &ElaboratedModule,
    definitions: &HashMap<String, Definition>,
) -> Result<(), String> {
    fn indexed_writes(
        stmt: &Statement,
        imports: &mut Vec<ImportDeclaration>,
        visit: &mut dyn FnMut(&HierarchicalIdentifier, &[ImportDeclaration]),
    ) {
        if let StatementKind::Import(import) = &stmt.kind {
            imports.push((**import).clone());
            return;
        }
        let depth = imports.len();
        if let StatementKind::BlockingAssign { lvalue, .. }
        | StatementKind::NonblockingAssign { lvalue, .. } = &stmt.kind
        {
            let mut base = lvalue;
            while let ExprKind::Index { expr, .. } = &base.kind {
                base = expr;
            }
            if let ExprKind::Ident(h) = &base.kind
                && h.root.is_none()
                && h.path.len() == 1
                && (matches!(lvalue.kind, ExprKind::Index { .. }) || !h.path[0].selects.is_empty())
            {
                visit(h, imports);
            }
        }
        for_each_stmt_expr_with_children(stmt, &mut |_| {}, &mut |child, _| {
            indexed_writes(child, imports, visit);
        });
        imports.truncate(depth);
    }

    let names = crate::scope_tree::design_names();
    let mut packages: Vec<_> = definitions
        .iter()
        .filter_map(|(owner, def)| match def {
            Definition::Package(p) => Some((owner, p)),
            _ => None,
        })
        .collect();
    packages.sort_by_key(|(owner, _)| *owner);
    for (owner, pkg) in packages {
        let mut bodies = Vec::new();
        let mut classes = HashMap::default();
        for item in &pkg.items {
            match item {
                PackageItem::Class(c) => {
                    classes.insert(c.name.name.as_str(), c.as_ref());
                    class_bodies(owner, c, &mut bodies);
                }
                PackageItem::Function(f) if f.name.has_scope() => {
                    bodies.push(SubroutineBody::function(owner, "", f));
                }
                PackageItem::Task(t) if t.name.has_scope() => {
                    bodies.push(SubroutineBody::task(owner, "", t));
                }
                _ => {}
            }
        }
        for body in bodies {
            // Leave nested or unresolved class contexts to the full checker.
            let Some(class) = classes.get(body.class.as_str()) else {
                continue;
            };
            let mut locals = None;
            let mut missing = None;
            let mut imports = Vec::new();
            for stmt in body.items {
                indexed_writes(stmt, &mut imports, &mut |h, imports| {
                    let name = &h.path[0].name.name;
                    if missing.is_some()
                        || name.starts_with('$')
                        || name.contains('.')
                        || names.package_local(owner, name) != Some(false)
                        || locals
                            .get_or_insert_with(|| body.local_names())
                            .contains(name)
                        || imports.iter().any(|d| names.imports_name(d, name))
                        || pkg.items.iter().any(
                            |i| matches!(i, PackageItem::Import(d) if names.imports_name(d, name)),
                        )
                    {
                        return;
                    }
                    let mut current = *class;
                    for _ in 0..64 {
                        if current.items.iter().any(|i| match i {
                            ClassItem::Property(p) => {
                                p.declarators.iter().any(|d| d.name.name == *name)
                            }
                            ClassItem::Import(d) => names.imports_name(d, name),
                            _ => false,
                        }) {
                            return;
                        }
                        let Some(base) = &current.extends else {
                            missing = Some((name.clone(), h.span));
                            return;
                        };
                        if !base.scopes.is_empty() {
                            return;
                        }
                        let Some(parent) = classes.get(base.name.name.as_str()) else {
                            return;
                        };
                        current = parent;
                    }
                });
            }
            if let Some((name, span)) = missing {
                if crate::oom_trace::enabled() {
                    let known = collect_design_declared_names(definitions, false);
                    trace_undeclared(elab, definitions, &name, owner, &body.class, 3, &known);
                }
                return Err(span_error_of(
                    elab,
                    span,
                    owner,
                    &format!("Undeclared identifier '{name}'"),
                ));
            }
        }
    }
    Ok(())
}

/// §13.3/§13.4 (and §8.6 class methods): the same "declared nowhere" bar for
/// task and function BODIES — module, interface and program subroutines of
/// every definition the design instantiates, package subroutines, and class
/// methods wherever the class is declared. No validator ever walked them, so
/// `task t; undeclared_x = 1; endtask` elaborated and ran silently, while the
/// reference simulator rejects it at compile time.
///
/// A method is skipped when its class derives (directly or not) from a class
/// the design does not declare — `extends mailbox #(T)` or a type-parameter
/// base — since the members it may name bare are then unknown.
///
/// §8/§23.9: a class member is visible bare only inside its own class
/// hierarchy (and nested classes). A method body is therefore checked
/// against `outside_classes` — every name declared anywhere except class
/// members — plus the members of its own class, its ancestors, the
/// interface classes it implements and its enclosing classes. With the
/// plain "declared anywhere" bar, UVM 1.2 code naming the removed global
/// `factory` compiled because an unrelated class has a `factory` member,
/// and `factory.set_inst_override_by_name(...)` then did nothing.
/// §8.24/§3.12.1: body-check compilation-unit out-of-block method
/// definitions (`function int C::foo(...); ... endfunction`) when no
/// module/interface/program carrier exists to carry them into
/// `validate_inlined_bodies` (a class-only file). Without this their
/// bodies were never checked at all — an undeclared identifier inside
/// one elaborated silently.
pub fn validate_unit_method_bodies(
    elab: &ElaboratedModule,
    definitions: &HashMap<String, Definition>,
    unit_functions: &[crate::ast::decl::FunctionDeclaration],
    unit_tasks: &[crate::ast::decl::TaskDeclaration],
) -> Result<(), String> {
    let mut known = collect_design_declared_names(definitions, true);
    extend_elaborated_decl_leaves(elab, &mut known);
    let mut extra: Vec<SubroutineBody> = Vec::new();
    // §8.24: the body is checked in its OWNING class's scope — the
    // `C` of `C::foo` — so bare property/inherited-member/`this`/
    // `super`/class-parameter references resolve exactly as in an
    // in-class method, not against the design-wide name set.
    for f in unit_functions.iter().filter(|f| f.name.has_scope()) {
        extra.push(SubroutineBody::function("$unit", &f.name.scope_prefix(), f));
    }
    for t in unit_tasks.iter().filter(|t| t.name.has_scope()) {
        extra.push(SubroutineBody::task("$unit", &t.name.scope_prefix(), t));
    }
    if extra.is_empty() {
        return Ok(());
    }
    validate_subroutine_bodies(elab, definitions, &known, extra, false)
}

fn validate_subroutine_bodies(
    elab: &ElaboratedModule,
    definitions: &HashMap<String, Definition>,
    known: &HashSet<String>,
    extra_bodies: Vec<SubroutineBody>,
    include_definition_bodies: bool,
) -> Result<(), String> {
    use crate::ast::decl::{ClassItem, PackageItem};

    /// Module-level items of every generate branch, flattened.
    fn flat_items<'a>(items: &'a [ModuleItem], out: &mut Vec<&'a ModuleItem>) {
        for it in items {
            match it {
                ModuleItem::GenerateRegion(gr) => flat_items(&gr.items, out),
                ModuleItem::GenerateFor(gf) => flat_items(&gf.items, out),
                ModuleItem::GenerateIf(gi) => {
                    for (_, b) in &gi.branches {
                        flat_items(b, out);
                    }
                }
                ModuleItem::GenerateCase(gc) => {
                    for arm in &gc.arms {
                        flat_items(&arm.items, out);
                    }
                }
                _ => out.push(it),
            }
        }
    }
    fn all_classes<'a>(
        c: &'a ClassDeclaration,
        out: &mut HashMap<&'a str, &'a ClassDeclaration>,
        outer: &mut HashMap<&'a str, &'a str>,
        same_name: &mut HashMap<&'a str, Vec<&'a ClassDeclaration>>,
    ) {
        out.insert(c.name.name.as_str(), c);
        same_name.entry(c.name.name.as_str()).or_default().push(c);
        for it in &c.items {
            if let ClassItem::Class(inner) = it {
                outer.insert(inner.name.name.as_str(), c.name.name.as_str());
                all_classes(inner, out, outer, same_name);
            }
        }
    }

    // Definitions the elaborated design instantiates (binds were already
    // folded into their targets as plain instantiations).
    let mut used: HashSet<&str> = HashSet::default();
    let mut stack: Vec<&str> = vec![elab.name.as_str()];
    while let Some(n) = stack.pop() {
        let Some((key, def)) = definitions.get_key_value(n) else {
            continue;
        };
        if !used.insert(key.as_str()) {
            continue;
        }
        let mut items = Vec::new();
        flat_items(def.items(), &mut items);
        for it in items {
            if let ModuleItem::ModuleInstantiation(mi) = it {
                stack.push(&mi.module_name.name);
            }
        }
    }

    let mut names: Vec<&String> = definitions.keys().collect();
    names.sort();
    let mut classes: HashMap<&str, &ClassDeclaration> = HashMap::default();
    let mut outer: HashMap<&str, &str> = HashMap::default();
    let mut same_name: HashMap<&str, Vec<&ClassDeclaration>> = HashMap::default();
    let mut bodies: Vec<SubroutineBody> = Vec::new();
    for name in names {
        let def = &definitions[name];
        match def {
            Definition::Module(_) | Definition::Interface(_) | Definition::Program(_) => {
                let mut items = Vec::new();
                flat_items(def.items(), &mut items);
                let checked = include_definition_bodies && used.contains(name.as_str());
                for it in items {
                    match it {
                        ModuleItem::ClassDeclaration(c) => {
                            all_classes(c, &mut classes, &mut outer, &mut same_name);
                            if checked {
                                class_bodies(name, c, &mut bodies);
                            }
                        }
                        ModuleItem::TaskDeclaration(t) if checked => {
                            bodies.push(SubroutineBody::task(name, "", t))
                        }
                        ModuleItem::FunctionDeclaration(f) if checked => {
                            bodies.push(SubroutineBody::function(name, "", f))
                        }
                        _ => {}
                    }
                }
            }
            Definition::Package(p) => {
                for it in &p.items {
                    match it {
                        PackageItem::Task(t) if include_definition_bodies => {
                            bodies.push(SubroutineBody::task(name, "", t))
                        }
                        PackageItem::Function(f) if include_definition_bodies => {
                            bodies.push(SubroutineBody::function(name, "", f))
                        }
                        PackageItem::Class(c) => {
                            all_classes(c, &mut classes, &mut outer, &mut same_name);
                            if include_definition_bodies {
                                class_bodies(name, c, &mut bodies);
                            }
                        }
                        _ => {}
                    }
                }
            }
            Definition::Class(c) => {
                all_classes(c, &mut classes, &mut outer, &mut same_name);
                if include_definition_bodies {
                    class_bodies(name, c, &mut bodies);
                }
            }
            _ => {}
        }
    }
    bodies.extend(extra_bodies);
    let bases_declared = |class: &str| -> bool {
        let mut cur = class;
        for _ in 0..64 {
            let Some(cd) = classes.get(cur) else {
                return false;
            };
            match &cd.extends {
                None => return true,
                Some(ext) => cur = ext.name.name.as_str(),
            }
        }
        false
    };
    // Members a method of `class` may name bare (see the doc comment).
    let class_scope = |class: &str| -> HashSet<String> {
        let mut out: HashSet<String> = HashSet::default();
        let mut todo: Vec<&str> = vec![class];
        let mut seen: HashSet<&str> = HashSet::default();
        while let Some(c) = todo.pop() {
            if !seen.insert(c) {
                continue;
            }
            // Same-named classes of different packages: take them all.
            for cd in same_name.get(c).into_iter().flatten() {
                decl_class_member_names(cd, &mut out);
                if let Some(ext) = &cd.extends {
                    todo.push(ext.name.name.as_str());
                }
                todo.extend(cd.implements.iter().map(|i| i.name.as_str()));
            }
            if let Some(o) = outer.get(c) {
                todo.push(o);
            }
        }
        out
    };
    let mut scopes: HashMap<&str, HashSet<String>> = HashMap::default();
    // Only class methods need the stricter namespace. Most generated designs
    // have no class methods, so keep their large global-name table singular.
    let mut outside_classes = None;
    for body in &bodies {
        // Qualified and bare aliases point to one elaborated class, whose
        // declared name indexes the AST's lexical scope maps. Resolve the
        // full chain before choosing the declarations visible to the body.
        let class = elab
            .classes
            .get(&body.class)
            .map_or(body.class.as_str(), |c| c.name.as_str());
        if !class.is_empty() && !bases_declared(class) {
            continue;
        }
        let upward = |n: &str| {
            elab.upward_scopes
                .borrow()
                .every_instance_finds(body.owner, n)
        };
        let upward_scope = |n: &str| {
            elab.upward_scopes
                .borrow()
                .every_instance_finds_scope(body.owner, n)
        };
        let found = if class.is_empty() {
            first_undeclared_in_subroutine(body, known, None, &upward, &upward_scope)
        } else {
            let scope = scopes.entry(class).or_insert_with(|| class_scope(class));
            let outside = outside_classes.get_or_insert_with(|| {
                let mut names = collect_design_declared_names(definitions, false);
                extend_elaborated_decl_leaves(elab, &mut names);
                names
            });
            first_undeclared_in_subroutine(body, outside, Some(scope), &upward, &|_| true)
        };
        if let Some((name, span)) = found {
            let site = if class.is_empty() { 2 } else { 3 };
            trace_undeclared(elab, definitions, &name, body.owner, class, site, known);
            return Err(span_error_of(
                elab,
                span,
                body.owner,
                &format!("Undeclared identifier '{}'", name),
            ));
        }
    }
    Ok(())
}

/// For the memory trace's failure record: what an identifier reported as
/// undeclared is known as elsewhere in the design, as counts. A reporter who
/// cannot share the source can share these, and they tell which lookup
/// missed the name. `site` is 1 for a process or continuous assignment, 2 for
/// a task or function, 3 for a class method.
fn trace_undeclared(
    elab: &ElaboratedModule,
    definitions: &HashMap<String, Definition>,
    name: &str,
    owner: &str,
    class: &str,
    site: usize,
    known: &HashSet<String>,
) {
    if !crate::oom_trace::enabled() {
        return;
    }
    let leaf_is = |full: &str| {
        full.len() > name.len()
            && full.ends_with(name)
            && full.as_bytes()[full.len() - name.len() - 1] == b'.'
    };
    let owner_def = definitions.get(owner);
    let owner_kind = match owner_def {
        Some(Definition::Module(_)) => 1,
        Some(Definition::Interface(_)) => 2,
        Some(Definition::Program(_)) => 3,
        Some(Definition::Package(_)) => 4,
        Some(Definition::Class(_)) => 5,
        Some(_) => 6,
        None => 0,
    };
    let mut package_declarators = 0;
    let mut package_array_rank = 0;
    let mut package_model_array_rank = 0;
    let mut package_model_signal = false;
    if let Some(Definition::Package(package)) = owner_def {
        let bare = match name.split_once("::") {
            Some((package, name)) if package == owner => Some(name),
            Some(_) => None,
            None => Some(name),
        };
        if let Some(bare) = bare {
            for item in &package.items {
                if let crate::ast::decl::PackageItem::Data(data) = item {
                    for decl in data.declarators.iter().filter(|decl| decl.name.name == bare) {
                        package_declarators += 1;
                        package_array_rank = package_array_rank.max(decl.dimensions.len());
                    }
                }
            }
            let qualified = format!("{owner}::{bare}");
            package_model_signal = elab.signals.contains_key(qualified.as_str());
            package_model_array_rank = if let Some((dims, _)) = elab.arrays_nd.get(&qualified) {
                dims.len()
            } else if elab.arrays_2d.contains_key(&qualified) {
                2
            } else {
                usize::from(elab.arrays.contains_key(&qualified))
            };
        }
    }
    let class_entry = elab.classes.get(class);
    let mut base_depth = 0;
    let mut base_missing = 0;
    let mut in_base_properties = 0;
    let mut next = class_entry.and_then(|c| c.extends.clone());
    while let Some(base) = next {
        base_depth += 1;
        match elab.classes.get(&base) {
            Some(entry) => {
                if entry.properties.contains_key(name) {
                    in_base_properties += 1;
                }
                next = entry.extends.clone();
            }
            None => {
                base_missing = 1;
                next = None;
            }
        }
        if base_depth > 64 {
            break;
        }
    }
    let counts = [
        ("site", site),
        ("owner_kind", owner_kind),
        ("package_declarators", package_declarators),
        ("package_array_rank", package_array_rank),
        ("package_model_array_rank", package_model_array_rank),
        ("package_model_signal", usize::from(package_model_signal)),
        ("in_class", usize::from(!class.is_empty())),
        ("class_elaborated", usize::from(class_entry.is_some())),
        (
            "in_own_properties",
            usize::from(class_entry.is_some_and(|c| c.properties.contains_key(name))),
        ),
        (
            "in_own_methods",
            usize::from(class_entry.is_some_and(|c| c.methods.contains_key(name))),
        ),
        ("base_depth", base_depth),
        ("base_missing", base_missing),
        ("in_base_properties", in_base_properties),
        (
            "classes_with_property",
            elab.classes
                .values()
                .filter(|c| c.properties.contains_key(name))
                .count(),
        ),
        ("is_class_name", usize::from(elab.classes.contains_key(name))),
        ("is_definition_name", usize::from(definitions.contains_key(name))),
        ("is_top_signal", usize::from(elab.signals.contains_key(name))),
        (
            "signals_with_leaf_name",
            elab.signals.keys().filter(|k| leaf_is(k.as_ref())).count(),
        ),
        (
            "instances_with_leaf_name",
            elab.instances
                .iter()
                .filter(|i| i.path.as_ref() == name || leaf_is(i.path.as_ref()))
                .count(),
        ),
        (
            "parameters_with_leaf_name",
            elab.parameters
                .keys()
                .filter(|k| k.as_str() == name || leaf_is(k))
                .count(),
        ),
        (
            "tasks_with_leaf_name",
            elab.tasks.keys().filter(|k| k.as_str() == name || leaf_is(k)).count(),
        ),
        ("in_design_names", usize::from(known.contains(name))),
        (
            "in_design_names_with_class_members",
            usize::from(collect_design_declared_names(definitions, true).contains(name)),
        ),
        ("name_has_scope_operator", usize::from(name.contains("::"))),
        ("name_is_escaped", usize::from(name.starts_with('\\'))),
    ];
    crate::oom_trace::note("undeclared identifier detail", &counts);
}

/// The first bare identifier (or called name) in a subroutine body that the
/// binding leaves undeclared, or, where the binder did not walk, that is
/// neither local to it — a formal, the function's own name, a body-local
/// declaration, a `with` iterator — nor declared anywhere in the design.
/// `upward` says whether a bare call the binding leaves upward is found.
fn first_undeclared_in_subroutine(
    body: &SubroutineBody,
    known: &HashSet<String>,
    class_scope: Option<&HashSet<String>>,
    upward: &dyn Fn(&str) -> bool,
    upward_scope: &dyn Fn(&str) -> bool,
) -> Option<(String, Span)> {
    let locals = body.local_names();
    let mut first: Option<(String, Span)> = None;
    let mut roles = HeadRoles::new();
    for s in body.items {
        for_each_stmt_expr(s, &mut |e| {
            for_each_sub_expr(e, &mut |x| {
                if first.is_some() {
                    return;
                }
                roles.note(x);
                let ExprKind::Ident(h) = &x.kind else { return };
                let Some(head) = h.path.first() else { return };
                let raw = head.name.name.as_str();
                let name = crate::sv_parser::strip_unit_scope_name(raw).unwrap_or(raw);
                if name.starts_with('$') || name.contains('.') || is_builtin_bare_name(name) {
                    return;
                }
                let role = roles.role(x);
                let verdict = head_verdict(h, role);
                // §23.8: the first segment of a hierarchical name nothing in
                // the subroutine declares names a scope found upward from
                // the instances of its module.
                if !matches!(verdict, HeadVerdict::Undeclared)
                    && h.root.is_none()
                    && h.bound.is_upward()
                    && h.path[0].selects.is_empty()
                    && (h.path.len() > 1 || matches!(role, HeadRole::Path))
                    && !locals.contains(name)
                {
                    if !upward_scope(name) {
                        first = Some((name.to_string(), x.span));
                    }
                    return;
                }
                match verdict {
                    HeadVerdict::Declared => return,
                    HeadVerdict::UpwardCall if upward(name) => return,
                    HeadVerdict::UpwardCall | HeadVerdict::Undeclared => {
                        first = Some((name.to_string(), x.span));
                        return;
                    }
                    HeadVerdict::Unbound => {}
                }
                if h.root.is_some()
                    || h.path.len() != 1
                    || locals.contains(name)
                    || known.contains(name)
                    || class_scope.is_some_and(|c| c.contains(name))
                {
                    return;
                }
                first = Some((name.to_string(), x.span));
            })
        });
        if first.is_some() {
            break;
        }
    }
    first
}

/// Names legal as a bare identifier without any declaration: `this`/`super`,
/// the built-in `std` package and `process` class, the §18 built-in class
/// methods callable unqualified inside a method, and built-in type keywords
/// (`$bits(int)`).
fn is_builtin_bare_name(name: &str) -> bool {
    matches!(
        name,
        "new"
            | "super"
            | "this"
            | "null"
            | "std"
            | "process"
            | "weak_reference"
            | "randomize"
            | "srandom"
            | "get_randstate"
            | "set_randstate"
            | "rand_mode"
            | "constraint_mode"
            | "pre_randomize"
            | "post_randomize"
            | "integer"
            | "int"
            | "shortint"
            | "longint"
            | "byte"
            | "time"
            | "bit"
            | "logic"
            | "reg"
            | "real"
            | "shortreal"
            | "realtime"
            | "string"
            | "chandle"
            | "void"
    )
}
