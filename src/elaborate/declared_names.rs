use super::*;

/// Every name DECLARED anywhere in the design: ports, nets, variables,
/// parameters, typedefs and their enum members, genvars, subroutines, class
/// properties and methods, clocking/let/property/sequence/covergroup names —
/// across modules, interfaces, programs, packages, classes, generate blocks.
/// `params` is the enclosing constant scope (§6.19.2 name ranges may
/// be bounded by a `localparam`: `enum {R[N]}` declares `R0..R(N-1)`,
/// and expanding against an empty map kept only `R0`).
fn decl_enum_member_names(
    dt: &DataType,
    out: &mut HashSet<String>,
    params: &HashMap<String, Value>,
) {
    // §6.19: an enum declared inside a struct member's type installs its
    // members in the scope enclosing the struct, like the bare form.
    if let DataType::Struct(su) = dt {
        for m in &su.members {
            decl_enum_member_names(&m.data_type, out, params);
        }
        return;
    }
    if let DataType::Enum(e) = dt {
        // §6.19.2: `A[3]` declares A0/A1/A2, not `A`.
        for m in &e.members {
            out.extend(enums::enum_member_expanded_names(m, params));
        }
    }
}
pub(super) fn decl_param_names(p: &ParameterDeclaration, out: &mut HashSet<String>) {
    decl_param_names_in(p, out, &HashMap::default());
}
fn decl_param_names_in(
    p: &ParameterDeclaration,
    out: &mut HashSet<String>,
    params: &HashMap<String, Value>,
) {
    match &p.kind {
        ParameterKind::Data {
            data_type,
            assignments,
        } => {
            decl_enum_member_names(data_type, out, params);
            for a in assignments {
                out.insert(a.name.name.clone());
            }
        }
        // `parameter type T` — `$bits(T)` names it like a value.
        ParameterKind::Type { assignments } => {
            for a in assignments {
                out.insert(a.name.name.clone());
            }
        }
    }
}
fn decl_typedef_names(
    t: &crate::ast::decl::TypedefDeclaration,
    out: &mut HashSet<String>,
    params: &HashMap<String, Value>,
) {
    out.insert(t.name.name.clone());
    decl_enum_member_names(&t.data_type, out, params);
}
fn decl_port_names(pl: &PortList, out: &mut HashSet<String>) {
    match pl {
        PortList::Ansi(ps) => {
            for p in ps {
                out.insert(p.name.name.clone());
            }
        }
        PortList::NonAnsi(ids) => {
            for id in ids {
                out.insert(id.name.clone());
            }
        }
        PortList::Empty => {}
    }
}
/// Every name a class declares for bare use inside its own methods.
pub(super) fn decl_class_member_names(
    c: &crate::ast::decl::ClassDeclaration,
    out: &mut HashSet<String>,
) {
    decl_class_member_names_in(c, out, &HashMap::default());
}
fn decl_class_member_names_in(
    c: &crate::ast::decl::ClassDeclaration,
    out: &mut HashSet<String>,
    enclosing: &HashMap<String, Value>,
) {
    use crate::ast::decl::ClassItem as CI;
    // §6.19.2/§8.25: header parameters and body `localparam`s bound
    // the name ranges of the class's anonymous enums.
    let params = class_const_scope(c, Some(enclosing));
    out.insert(c.name.name.clone());
    for p in &c.params {
        decl_param_names_in(p, out, &params);
    }
    for it in &c.items {
        match it {
            CI::Property(p) => {
                decl_enum_member_names(&p.data_type, out, &params);
                for d in &p.declarators {
                    out.insert(d.name.name.clone());
                }
            }
            CI::Method(m) => match &m.kind {
                crate::ast::decl::ClassMethodKind::Function(fd)
                | crate::ast::decl::ClassMethodKind::PureVirtual(fd)
                // §8.24: an `extern` prototype declares the method in the
                // class scope exactly like an in-class body, so a bare call
                // from the class (or a subclass) names it. Omitting it made
                // a class-only file reject such calls as undeclared; a
                // module top masked the omission because the out-of-class
                // definition's leaf name leaked into the design-wide set.
                | crate::ast::decl::ClassMethodKind::Extern(fd) => {
                    out.insert(fd.name.name.name.clone());
                }
                crate::ast::decl::ClassMethodKind::Task(td) => {
                    out.insert(td.name.name.name.clone());
                }
            },
            CI::Typedef(t) => decl_typedef_names(t, out, &params),
            CI::Parameter(p) => decl_param_names_in(p, out, &params),
            CI::Class(inner) => decl_class_member_names_in(inner, out, &params),
            CI::Covergroup(cg) => {
                out.insert(cg.name.name.clone());
            }
            // `c_addr.constraint_mode(0)` inside a method.
            CI::Constraint(c) => {
                out.insert(c.name.name.clone());
            }
            _ => {}
        }
    }
}
/// Names declared anywhere in the design. Without `class_members`, a class
/// contributes only its own name: its members are visible bare only inside
/// its own hierarchy (see `validate_subroutine_bodies`).
pub(super) fn collect_design_declared_names(
    definitions: &HashMap<String, Definition>,
    class_members: bool,
) -> HashSet<String> {
    /// A class's own name, and with `members` everything it declares.
    fn class_names(
        c: &crate::ast::decl::ClassDeclaration,
        out: &mut HashSet<String>,
        members: bool,
        enclosing: &HashMap<String, Value>,
    ) {
        if members {
            decl_class_member_names_in(c, out, enclosing);
        } else {
            out.insert(c.name.name.clone());
        }
    }
    fn dpi_name(di: &crate::ast::decl::DPIImport) -> String {
        match &di.proto {
            crate::ast::decl::DPIProto::Function(fd) => fd.name.name.name.clone(),
            crate::ast::decl::DPIProto::Task(td) => td.name.name.name.clone(),
        }
    }
    fn module_items(
        items: &[ModuleItem],
        out: &mut HashSet<String>,
        members: bool,
        enclosing: &HashMap<String, Value>,
    ) {
        // §6.19.2: this scope's parameters/localparams bound its
        // anonymous-enum name ranges.
        let params = enums::param_scope(
            items.iter().filter_map(|it| match it {
                ModuleItem::ParameterDeclaration(p) | ModuleItem::LocalparamDeclaration(p) => {
                    Some(p)
                }
                _ => None,
            }),
            enclosing,
        );
        for it in items {
            match it {
                ModuleItem::PortDeclaration(pd) => {
                    decl_enum_member_names(&pd.data_type, out, &params);
                    for d in &pd.declarators {
                        out.insert(d.name.name.clone());
                    }
                }
                ModuleItem::NetDeclaration(nd) => {
                    decl_enum_member_names(&nd.data_type, out, &params);
                    for d in &nd.declarators {
                        out.insert(d.name.name.clone());
                    }
                }
                ModuleItem::DataDeclaration(dd) => {
                    decl_enum_member_names(&dd.data_type, out, &params);
                    for d in &dd.declarators {
                        out.insert(d.name.name.clone());
                    }
                }
                ModuleItem::ParameterDeclaration(p) | ModuleItem::LocalparamDeclaration(p) => {
                    decl_param_names_in(p, out, &params);
                }
                ModuleItem::TypedefDeclaration(t) => decl_typedef_names(t, out, &params),
                ModuleItem::GenvarDeclaration(g) => {
                    for n in &g.names {
                        out.insert(n.name.clone());
                    }
                }
                ModuleItem::FunctionDeclaration(fd) => {
                    out.insert(fd.name.name.name.clone());
                }
                ModuleItem::TaskDeclaration(td) if td.interface_port.is_none() => {
                    out.insert(td.name.name.name.clone());
                }
                ModuleItem::DPIImport(di) => {
                    out.insert(dpi_name(di));
                }
                ModuleItem::ClassDeclaration(c) => class_names(c, out, members, &params),
                ModuleItem::ClockingDeclaration(c) => {
                    out.insert(c.name.name.clone());
                }
                ModuleItem::LetDeclaration(l) => {
                    out.insert(l.name.name.clone());
                }
                ModuleItem::PropertyDeclaration(p) => {
                    out.insert(p.name.name.clone());
                }
                ModuleItem::SequenceDeclaration(sq) => {
                    out.insert(sq.name.name.clone());
                }
                ModuleItem::CovergroupDeclaration(cg) => {
                    out.insert(cg.name.name.clone());
                }
                ModuleItem::NettypeDeclaration(n) => {
                    out.insert(n.name.name.clone());
                }
                ModuleItem::ModuleInstantiation(mi) => {
                    for hi in &mi.instances {
                        out.insert(hi.name.name.clone());
                    }
                }
                ModuleItem::GenerateRegion(gr) => module_items(&gr.items, out, members, &params),
                // §27.6: a generate block's label is a scope name, legal as the
                // root of a hierarchical reference (`blk.f(0)`, `g[i-1].t`).
                ModuleItem::GenerateIf(gi) => {
                    out.extend(gi.branch_labels.iter().flatten().cloned());
                    for (_, items) in &gi.branches {
                        module_items(items, out, members, &params);
                    }
                }
                ModuleItem::GenerateFor(gf) => {
                    out.insert(gf.var.clone());
                    out.extend(gf.name.iter().cloned());
                    module_items(&gf.items, out, members, &params);
                }
                ModuleItem::GenerateCase(gc) => {
                    for arm in &gc.arms {
                        out.extend(arm.label.iter().cloned());
                        module_items(&arm.items, out, members, &params);
                    }
                }
                ModuleItem::NestedModule(m) => {
                    let inner = enums::param_scope(m.params.iter(), &params);
                    for p in &m.params {
                        decl_param_names_in(p, out, &inner);
                    }
                    decl_port_names(&m.ports, out);
                    module_items(&m.items, out, members, &inner);
                }
                ModuleItem::ModportDeclaration(md) => {
                    for mi in &md.items {
                        out.insert(mi.name.name.clone());
                    }
                }
                ModuleItem::CheckerDeclaration(cd) => {
                    out.insert(cd.name.name.clone());
                    decl_port_names(&cd.ports, out);
                    module_items(&cd.items, out, members, &params);
                }
                ModuleItem::Bind(b) => {
                    for hi in &b.instantiation.instances {
                        out.insert(hi.name.name.clone());
                    }
                }
                _ => {}
            }
        }
    }
    let mut out = HashSet::default();
    for def in definitions.values() {
        out.insert(def.name().to_string());
        let header = enums::param_scope(def.params().iter(), &HashMap::default());
        for p in def.params() {
            decl_param_names_in(p, &mut out, &header);
        }
        decl_port_names(def.ports(), &mut out);
        match def {
            Definition::Module(_) | Definition::Interface(_) | Definition::Program(_) => {
                module_items(def.items(), &mut out, class_members, &header);
            }
            Definition::Package(p) => {
                use crate::ast::decl::PackageItem as PI;
                let params = enums::param_scope(
                    p.items.iter().filter_map(|it| match it {
                        PI::Parameter(pd) => Some(pd),
                        _ => None,
                    }),
                    &header,
                );
                for it in &p.items {
                    match it {
                        PI::Parameter(pd) => decl_param_names_in(pd, &mut out, &params),
                        PI::Typedef(t) => decl_typedef_names(t, &mut out, &params),
                        PI::Function(fd) => {
                            out.insert(fd.name.name.name.clone());
                        }
                        PI::Task(td) => {
                            out.insert(td.name.name.name.clone());
                        }
                        PI::DPIImport(di) => {
                            out.insert(dpi_name(di));
                        }
                        PI::Data(dd) => {
                            decl_enum_member_names(&dd.data_type, &mut out, &params);
                            for d in &dd.declarators {
                                out.insert(d.name.name.clone());
                            }
                        }
                        PI::Class(c) => class_names(c, &mut out, class_members, &params),
                        PI::Let(l) => {
                            out.insert(l.name.name.clone());
                        }
                        PI::Nettype(n) => {
                            out.insert(n.name.name.clone());
                        }
                        PI::Property(pr) => {
                            out.insert(pr.name.name.clone());
                        }
                        PI::Sequence(sq) => {
                            out.insert(sq.name.name.clone());
                        }
                        _ => {}
                    }
                }
            }
            Definition::Class(c) => class_names(c, &mut out, class_members, &header),
            Definition::Typedef(t) => decl_typedef_names(t, &mut out, &header),
            _ => {}
        }
    }
    out
}

/// Names a statement itself declares — block-local variables, for/foreach
/// loop variables, named blocks. Flow-insensitive: a name declared anywhere
/// in the body counts everywhere in it.
/// The labels of the named blocks (sequential and parallel) in `stmt`.
pub(super) fn collect_block_labels<S: std::hash::BuildHasher>(
    stmt: &Statement,
    out: &mut std::collections::HashSet<String, S>,
) {
    use crate::ast::stmt::StatementKind as K;
    match &stmt.kind {
        K::SeqBlock { name, stmts } | K::ParBlock { name, stmts, .. } => {
            if let Some(n) = name {
                out.insert(n.name.clone());
            }
            for st in stmts {
                collect_block_labels(st, out);
            }
        }
        K::If {
            then_stmt,
            else_stmt,
            ..
        } => {
            collect_block_labels(then_stmt, out);
            if let Some(e) = else_stmt {
                collect_block_labels(e, out);
            }
        }
        K::Case { items, .. } => {
            for it in items {
                collect_block_labels(&it.stmt, out);
            }
        }
        K::For { body, .. }
        | K::Foreach { body, .. }
        | K::While { body, .. }
        | K::DoWhile { body, .. }
        | K::Repeat { body, .. }
        | K::Forever { body }
        | K::TimingControl { stmt: body, .. }
        | K::Wait { stmt: body, .. } => collect_block_labels(body, out),
        _ => {}
    }
}

pub(super) fn collect_stmt_declared_names(stmt: &Statement, out: &mut HashSet<String>) {
    collect_stmt_declared_names_in(stmt, out, &HashMap::default());
}
fn collect_stmt_declared_names_in(
    stmt: &Statement,
    out: &mut HashSet<String>,
    params: &HashMap<String, Value>,
) {
    use crate::ast::stmt::StatementKind as K;
    match &stmt.kind {
        K::VarDecl {
            data_type,
            declarators,
            ..
        }
        | K::ParamDecl {
            data_type,
            declarators,
            ..
        } => {
            for d in declarators {
                out.insert(d.name.name.clone());
            }
            // §6.19: a method-local struct's embedded anonymous enum (and
            // name-range members) installs its members in the block scope,
            // like the direct inline-enum local.
            decl_enum_member_names(data_type, out, params);
        }
        K::For { init, body, .. } => {
            for i in init {
                if let crate::ast::stmt::ForInit::VarDecl { name, .. } = i {
                    out.insert(name.name.clone());
                }
            }
            collect_stmt_declared_names_in(body, out, params);
        }
        K::Foreach { vars, body, .. } => {
            for v in vars.iter().flatten() {
                out.insert(v.name.clone());
            }
            collect_stmt_declared_names_in(body, out, params);
        }
        K::ForeachTail(ft) => {
            if let Some(v) = &ft.loop_var {
                out.insert(v.clone());
            }
            for k in &ft.keys {
                out.insert(k.clone());
            }
            collect_stmt_declared_names_in(&ft.body, out, params);
        }
        K::If {
            condition,
            then_stmt,
            else_stmt,
            ..
        } => {
            // §12.6.2: `if (e matches tagged Valid .n)` declares `n`.
            if let ExprKind::Matches { pattern, .. } = &condition.kind {
                let mut bound = Vec::new();
                collect_pattern_bindings(pattern, &mut bound);
                out.extend(bound);
            }
            collect_stmt_declared_names_in(then_stmt, out, params);
            if let Some(e) = else_stmt {
                collect_stmt_declared_names_in(e, out, params);
            }
        }
        K::Case { items, .. } => {
            for it in items {
                // §12.6.1: a `case … matches` item's `.v` bindings.
                if let Some(pat) = &it.pattern {
                    let mut bound = Vec::new();
                    collect_pattern_bindings(pat, &mut bound);
                    out.extend(bound);
                }
                collect_stmt_declared_names_in(&it.stmt, out, params);
            }
        }
        K::While { body, .. }
        | K::DoWhile { body, .. }
        | K::Repeat { body, .. }
        | K::Forever { body }
        | K::ForeverTail { body }
        | K::RsAction { body } => collect_stmt_declared_names_in(body, out, params),
        K::SeqBlock { name, stmts } | K::ParBlock { name, stmts, .. } => {
            if let Some(n) = name {
                out.insert(n.name.clone());
            }
            // §6.19.2: a block `localparam` may bound a name range in
            // the same block (`localparam int N = 3; enum {R[N]} r;`).
            let mut inner = params.clone();
            for st in stmts {
                if let K::ParamDecl { declarators, .. } = &st.kind {
                    for d in declarators {
                        if let Some(init) = &d.init {
                            let v = eval_const_expr_val(init, &inner);
                            if !(v.has_xz()
                                && inner.get(&d.name.name).is_some_and(|old| !old.has_xz()))
                            {
                                inner.insert(d.name.name.clone(), v);
                            }
                        }
                    }
                }
            }
            for st in stmts {
                collect_stmt_declared_names_in(st, out, &inner);
            }
        }
        K::TimingControl { stmt, .. } | K::Wait { stmt, .. } => {
            collect_stmt_declared_names_in(stmt, out, params);
        }
        // §16 immediate/concurrent assertions: the `pass` / `else` statements
        // may declare block-locals (e.g. `assert (c) else begin int e; ... end`
        // after macro expansion), which later statements in the same body may
        // reference. Mirror the `K::If` recursion so those names are collected.
        K::Assertion(a) => {
            if let Some(s) = &a.action {
                collect_stmt_declared_names_in(s, out, params);
            }
            if let Some(s) = &a.else_action {
                collect_stmt_declared_names_in(s, out, params);
            }
        }
        K::RandCase { items } => {
            for (_, st) in items {
                collect_stmt_declared_names_in(st, out, params);
            }
        }
        K::Typedef(t) => {
            out.insert(t.name.name.clone());
            decl_enum_member_names(&t.data_type, out, params);
        }
        _ => {}
    }
}
