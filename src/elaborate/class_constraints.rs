use super::*;

pub(super) fn resolve_interface_modport_view(
    interface_name: &str,
    modport_name: &str,
    all_defs: Option<&HashMap<String, Definition>>,
) -> Option<HashMap<String, PortDirection>> {
    let defs = all_defs?;
    let idef = match defs.get(interface_name) {
        Some(Definition::Interface(i)) => i,
        _ => return None,
    };
    for item in &idef.items {
        if let ModuleItem::ModportDeclaration(md) = item {
            for mp in &md.items {
                if mp.name.name == modport_name {
                    let mut dirs = HashMap::default();
                    for p in &mp.ports {
                        dirs.insert(p.name.name.clone(), p.direction);
                    }
                    return Some(dirs);
                }
            }
        }
    }
    None
}

fn validate_class_constraint_expr(
    expr: &Expression,
    names: &ConstraintNames,
    locals: &[&str],
) -> Result<(), String> {
    match &expr.kind {
        ExprKind::Ident(bx_ident) if (&**bx_ident).path.len() == 1 => { let hier = &**bx_ident;
            let n = &hier.path[0].name.name;
            if n != "this" && n != "super" && n != "new" && !names.contains(n, locals) {
                return Err(crate::elaborate::tls_span_error(
                    hier.path[0].name.span,
                    &format!("Undeclared identifier '{}' in class constraint", n),
                ));
            }
        }
        ExprKind::Unary { operand, .. } => validate_class_constraint_expr(operand, names, locals)?,
        ExprKind::Binary { left, right, .. } => {
            validate_class_constraint_expr(left, names, locals)?;
            validate_class_constraint_expr(right, names, locals)?;
        }
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => {
            validate_class_constraint_expr(condition, names, locals)?;
            validate_class_constraint_expr(then_expr, names, locals)?;
            validate_class_constraint_expr(else_expr, names, locals)?;
        }
        ExprKind::Concatenation(parts) => {
            for p in parts {
                validate_class_constraint_expr(p, names, locals)?;
            }
        }
        ExprKind::Replication(bx_replication) => {let (count, exprs) = (&bx_replication.count, &bx_replication.exprs);
            validate_class_constraint_expr(count, names, locals)?;
            for e in exprs {
                validate_class_constraint_expr(e, names, locals)?;
            }
        }
        ExprKind::Index { expr, index } => {
            validate_class_constraint_expr(expr, names, locals)?;
            validate_class_constraint_expr(index, names, locals)?;
        }
        ExprKind::RangeSelect(bx_range_select) => {let (expr, left, right) = (&bx_range_select.expr, &bx_range_select.left, &bx_range_select.right);
            validate_class_constraint_expr(expr, names, locals)?;
            validate_class_constraint_expr(left, names, locals)?;
            validate_class_constraint_expr(right, names, locals)?;
        }
        ExprKind::Inside(bx_inside) => {let (expr, ranges) = (&bx_inside.expr, &bx_inside.ranges);
            validate_class_constraint_expr(expr, names, locals)?;
            for r in ranges {
                validate_class_constraint_expr(r, names, locals)?;
            }
        }
        ExprKind::Range(lo, hi) => {
            validate_class_constraint_expr(lo, names, locals)?;
            validate_class_constraint_expr(hi, names, locals)?;
        }
        ExprKind::Paren(inner) => validate_class_constraint_expr(inner, names, locals)?,
        ExprKind::Call(bx_call) => {let args = &bx_call.args;
            // Don't validate the callee identifier: it resolves to a function/method
            // (including class methods, package functions, built-ins) that may not be
            // in the property-name allowed set.
            for a in args {
                validate_class_constraint_expr(a, names, locals)?;
            }
        }
        ExprKind::SystemCall(bx_system_call) => {let args = &bx_system_call.args;
            for a in args {
                validate_class_constraint_expr(a, names, locals)?;
            }
        }
        ExprKind::MemberAccess(bx_member_access) => { let expr = &bx_member_access.expr; validate_class_constraint_expr(expr, names, locals)? },
        _ => {}
    }
    Ok(())
}

fn validate_constraint_item_names(
    item: &ConstraintItem,
    names: &ConstraintNames,
    locals: &[&str],
) -> Result<(), String> {
    match item {
        ConstraintItem::Expr(expr) => validate_class_constraint_expr(expr, names, locals)?,
        ConstraintItem::Inside { expr, range, .. } => {
            validate_class_constraint_expr(expr, names, locals)?;
            for r in range {
                match r {
                    ConstraintRange::Value(e) => validate_class_constraint_expr(e, names, locals)?,
                    ConstraintRange::Range { lo, hi } => {
                        validate_class_constraint_expr(lo, names, locals)?;
                        validate_class_constraint_expr(hi, names, locals)?;
                    }
                }
            }
        }
        ConstraintItem::Implication {
            condition,
            constraint,
            ..
        } => {
            validate_class_constraint_expr(condition, names, locals)?;
            validate_constraint_item_names(constraint, names, locals)?;
        }
        ConstraintItem::IfElse {
            condition,
            then_item,
            else_item,
            ..
        } => {
            validate_class_constraint_expr(condition, names, locals)?;
            validate_constraint_item_names(then_item, names, locals)?;
            if let Some(ei) = else_item {
                validate_constraint_item_names(ei, names, locals)?;
            }
        }
        ConstraintItem::Foreach {
            array, vars, item, ..
        } => {
            validate_class_constraint_expr(array, names, locals)?;
            // §18.5.8.1: the loop variables are a scope of their own over
            // the enclosing one, not a copy of every name.
            let inner: Vec<&str> = locals
                .iter()
                .copied()
                .chain(vars.iter().flatten().map(|id| id.name.as_str()))
                .collect();
            validate_constraint_item_names(item, names, &inner)?;
        }
        ConstraintItem::Soft(inner) => validate_constraint_item_names(inner, names, locals)?,
        ConstraintItem::DisableSoft { expr, .. } => {
            validate_class_constraint_expr(expr, names, locals)?
        }
        ConstraintItem::Unique { exprs, .. } => {
            for e in exprs {
                validate_class_constraint_expr(e, names, locals)?;
            }
        }
        ConstraintItem::Block(items) => {
            for it in items {
                validate_constraint_item_names(it, names, locals)?;
            }
        }
        ConstraintItem::Solve { before, after, .. } => {
            for id in before {
                if !names.contains(&id.name, locals) {
                    return Err(crate::elaborate::tls_span_error(
                        id.span,
                        &format!("Undeclared identifier '{}' in class constraint", id.name),
                    ));
                }
            }
            for id in after {
                if !names.contains(&id.name, locals) {
                    return Err(crate::elaborate::tls_span_error(
                        id.span,
                        &format!("Undeclared identifier '{}' in class constraint", id.name),
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Add the member names of `c` and of its base classes to `allowed`. Returns
/// whether every base was found. A base that is a type parameter (§8.25) or a
/// typedef name (§6.18) is not, so members of it may be missing.
fn collect_class_member_names(
    c: &ClassDeclaration,
    all_defs: Option<&HashMap<String, Definition>>,
    body_classes: &[&ClassDeclaration],
    allowed: &mut HashSet<String>,
    seen: &mut HashSet<String>,
) -> bool {
    if !seen.insert(c.name.name.clone()) {
        return true;
    }
    // §6.19.2/§8.25: header parameters and body `localparam`s bound
    // the name ranges of the class's anonymous enums.
    let params = class_const_scope(c, None);
    for item in &c.items {
        match item {
            ClassItem::Property(p) => {
                // §6.19/§18.3: members of an anonymous enum declared as a
                // property's type are class-scope constants, legal in a
                // constraint (`if (scale == LOW) ...`) like typedef-enum
                // members.
                collect_dt_enum_member_names(&p.data_type, allowed, &params);
                for d in &p.declarators {
                    allowed.insert(d.name.name.clone());
                }
            }
            ClassItem::Parameter(pd) => match &pd.kind {
                ParameterKind::Data {
                    data_type,
                    assignments,
                } => {
                    collect_dt_enum_member_names(data_type, allowed, &params);
                    for a in assignments {
                        allowed.insert(a.name.name.clone());
                    }
                }
                ParameterKind::Type { assignments } => {
                    for a in assignments {
                        allowed.insert(a.name.name.clone());
                    }
                }
            },
            ClassItem::Method(m) => {
                let name = match &m.kind {
                    ClassMethodKind::Function(f) => &f.name.name.name,
                    ClassMethodKind::Task(t) => &t.name.name.name,
                    ClassMethodKind::PureVirtual(f) => &f.name.name.name,
                    ClassMethodKind::Extern(f) => &f.name.name.name,
                };
                allowed.insert(name.clone());
            }
            ClassItem::Typedef(td) => {
                allowed.insert(td.name.name.clone());
                // §6.19: direct, struct-embedded, and name-range members.
                collect_dt_enum_member_names(&td.data_type, allowed, &params);
            }
            _ => {}
        }
    }
    for p in &c.params {
        match &p.kind {
            ParameterKind::Data {
                data_type,
                assignments,
            } => {
                collect_dt_enum_member_names(data_type, allowed, &params);
                for a in assignments {
                    allowed.insert(a.name.name.clone());
                }
            }
            ParameterKind::Type { assignments } => {
                for a in assignments {
                    allowed.insert(a.name.name.clone());
                }
            }
        }
    }
    let Some(ext) = &c.extends else {
        return true;
    };
    // §8.25/§23.9: a type parameter hides any class of the same name.
    let is_type_param = c.params.iter().any(|p| {
        matches!(&p.kind, ParameterKind::Type { assignments }
            if assignments.iter().any(|a| a.name.name == ext.name.name))
    });
    if is_type_param {
        return false;
    }
    if let Some(defs) = all_defs {
        // §8.16/§26.3: the base of a class declared in a MODULE body (or
        // another package) may live INSIDE an imported package
        // (`mypacket extends packet` where `packet` is `packet_pkg`'s
        // class) rather than as a top-level Class definition. Packages
        // are kept whole in `all_defs` (Definition::Package), so a bare
        // `defs.get(base)` lookup misses package members and an inherited
        // property reference in a derived constraint is wrongly rejected
        // as undeclared. Fall back to searching every package's classes.
        let parent = body_classes
            .iter()
            .copied()
            .find(|p| p.name.name == ext.name.name)
            .or_else(|| match defs.get(&ext.name.name) {
                Some(Definition::Class(p)) => Some(p),
                Some(Definition::Package(_)) | None => {
                    find_base_class_in_packages(defs, &ext.name.name)
                }
                _ => None,
            });
        if let Some(parent) = parent {
            return collect_class_member_names(parent, all_defs, body_classes, allowed, seen);
        }
    }
    false
}

/// Search every package in `defs` for a class named `name`, used to resolve
/// a bare base-class name over which a module/package class `extends` when
/// the base lives inside an imported package (not as a top-level Class def).
fn find_base_class_in_packages<'a>(
    defs: &'a HashMap<String, Definition<'a>>,
    name: &str,
) -> Option<&'a ClassDeclaration> {
    for def in defs.values() {
        if let Definition::Package(pkg) = def {
            for item in &pkg.items {
                if let crate::ast::decl::PackageItem::Class(c) = item {
                    if c.name.name == name {
                        return Some(c);
                    }
                }
            }
        }
    }
    None
}

/// Add the member names of an anonymous enum declared in a type (§6.19),
/// directly or inside a struct member's type, to `allowed`.
/// `params` is the enclosing constant scope: a §6.19.2 name range may
/// be bounded by a `localparam` (`enum {R[N]}`), and expanding against
/// an empty map kept only `R0`, rejecting legal `R1`/`R2` in a
/// constraint as undeclared.
fn collect_dt_enum_member_names(
    dt: &DataType,
    allowed: &mut HashSet<String>,
    params: &HashMap<String, Value>,
) {
    match dt {
        DataType::Enum(et) => {
            // §6.19.2: `A[3]` declares A0/A1/A2, not `A`.
            for m in &et.members {
                allowed.extend(enums::enum_member_expanded_names(m, params));
            }
        }
        DataType::Struct(su) => {
            for m in &su.members {
                collect_dt_enum_member_names(&m.data_type, allowed, params);
            }
        }
        _ => {}
    }
}

/// Add the enum constant names introduced by an enum typedef to `allowed`.
fn collect_enum_member_names(
    td: &TypedefDeclaration,
    allowed: &mut HashSet<String>,
    params: &HashMap<String, Value>,
) {
    collect_dt_enum_member_names(&td.data_type, allowed, params);
}

/// Collect the names the DIRECT items of one lexical scope declare, in any
/// order: a class declared in that scope may read them from a constraint
/// even when the declaration follows the class (§18.3, §23.9). A generate
/// region is not a scope (§27.3), so its items count as direct; a generate
/// if/for/case block IS a child scope, so its declarations stay out — a
/// class outside the block cannot name them unqualified, and collecting
/// them leaked every module's private signals into every class constraint
/// in the design. Declaration names inside a generate block arrive renamed
/// (`g.bound`); the constraint spells the leaf, so record that.
fn collect_direct_item_constraint_names(items: &[ModuleItem], allowed: &mut HashSet<String>) {
    fn leaf(name: &str) -> &str {
        name.rsplit('.').next().unwrap_or(name)
    }
    fn enum_members(dt: &DataType, allowed: &mut HashSet<String>) {
        if let DataType::Enum(et) = dt {
            for m in &et.members {
                allowed.insert(m.name.name.clone());
            }
        }
    }
    for item in items {
        match item {
            ModuleItem::DataDeclaration(d) => {
                allowed.extend(d.declarators.iter().map(|v| leaf(&v.name.name).to_string()));
                enum_members(&d.data_type, allowed);
            }
            ModuleItem::NetDeclaration(d) => {
                allowed.extend(d.declarators.iter().map(|v| leaf(&v.name.name).to_string()));
                enum_members(&d.data_type, allowed);
            }
            ModuleItem::PortDeclaration(d) => {
                allowed.extend(d.declarators.iter().map(|v| leaf(&v.name.name).to_string()));
                enum_members(&d.data_type, allowed);
            }
            ModuleItem::ParameterDeclaration(pd) | ModuleItem::LocalparamDeclaration(pd) => {
                match &pd.kind {
                    ParameterKind::Data {
                        assignments,
                        data_type,
                    } => {
                        allowed.extend(
                            assignments.iter().map(|a| leaf(&a.name.name).to_string()),
                        );
                        enum_members(data_type, allowed);
                    }
                    ParameterKind::Type { assignments } => {
                        allowed.extend(
                            assignments.iter().map(|a| leaf(&a.name.name).to_string()),
                        );
                    }
                }
            }
            ModuleItem::TypedefDeclaration(td) => {
                // Generate elaboration qualifies typedefs in casts. Retain
                // both spellings only inside the defining lexical scope.
                allowed.insert(td.name.name.clone());
                if let Some((_, local)) = td.name.name.rsplit_once('.') {
                    allowed.insert(local.to_string());
                }
                collect_enum_member_names(td, allowed, &HashMap::default());
            }
            ModuleItem::ClassDeclaration(c) => {
                allowed.insert(leaf(&c.name.name).to_string());
            }
            ModuleItem::FunctionDeclaration(f) => {
                allowed.insert(leaf(&f.name.name.name).to_string());
            }
            ModuleItem::TaskDeclaration(t) => {
                allowed.insert(leaf(&t.name.name.name).to_string());
            }
            ModuleItem::LetDeclaration(l) => {
                allowed.insert(leaf(&l.name.name).to_string());
            }
            ModuleItem::NettypeDeclaration(n) => {
                allowed.insert(leaf(&n.name.name).to_string());
            }
            ModuleItem::CovergroupDeclaration(c) => {
                allowed.insert(leaf(&c.name.name).to_string());
            }
            ModuleItem::SequenceDeclaration(q) => {
                allowed.insert(leaf(&q.name.name).to_string());
            }
            ModuleItem::PropertyDeclaration(q) => {
                allowed.insert(leaf(&q.name.name).to_string());
            }
            ModuleItem::CheckerDeclaration(c) => {
                allowed.insert(leaf(&c.name.name).to_string());
            }
            ModuleItem::ClockingDeclaration(c) => {
                allowed.insert(leaf(&c.name.name).to_string());
            }
            ModuleItem::GenerateRegion(g) => {
                collect_direct_item_constraint_names(&g.items, allowed)
            }
            _ => {}
        }
    }
}

/// §18.3/§23.9: the names a class declared directly in `def` (a module,
/// interface or program) may read from a constraint: the definition's own
/// direct items, its ANSI/non-ANSI ports and its header parameters — and
/// nothing from any other definition or from a child generate scope.
/// Classes in a package or at $unit scope get no such names; their caller
/// passes an empty set.
pub(super) fn enclosing_constraint_names(def: &Definition) -> HashSet<String> {
    let mut allowed = HashSet::default();
    collect_direct_item_constraint_names(def.items(), &mut allowed);
    collect_port_constraint_names(def.ports(), &mut allowed);
    for pd in def.params() {
        collect_param_constraint_names(pd, &mut allowed);
    }
    allowed
}

/// The formal-port names of one port list (a definition's or a checker's
/// §17.2 formals), with the enum constants an ANSI port's type declares.
pub(super) fn collect_port_constraint_names(ports: &PortList, allowed: &mut HashSet<String>) {
    match ports {
        PortList::Ansi(ports) => {
            for p in ports {
                allowed.insert(p.name.name.clone());
                if let Some(dt) = &p.data_type
                    && let DataType::Enum(et) = dt
                {
                    allowed.extend(et.members.iter().map(|m| m.name.name.clone()));
                }
            }
        }
        PortList::NonAnsi(names) => {
            allowed.extend(names.iter().map(|n| n.name.clone()));
        }
        PortList::Empty => {}
    }
}

fn collect_param_constraint_names(pd: &ParameterDeclaration, allowed: &mut HashSet<String>) {
    match &pd.kind {
        ParameterKind::Data {
            assignments,
            data_type,
        } => {
            allowed.extend(assignments.iter().map(|a| a.name.name.clone()));
            if let DataType::Enum(et) = data_type {
                allowed.extend(et.members.iter().map(|m| m.name.name.clone()));
            }
        }
        ParameterKind::Type { assignments } => {
            allowed.extend(assignments.iter().map(|a| a.name.name.clone()));
        }
    }
}

/// The direct-item names of one item slice (a generate block or checker
/// body a class is declared in), as leaf spellings.
pub(super) fn direct_item_constraint_names(items: &[ModuleItem]) -> HashSet<String> {
    let mut allowed = HashSet::default();
    collect_direct_item_constraint_names(items, &mut allowed);
    allowed
}

/// §18.3/§23.9/§27: the enclosing-scope names of every class declared in
/// `def`, keyed by the class declaration's span: the definition's own
/// names plus each enclosing generate block's direct declarations, each
/// enclosing generate-for's genvar (§27.4), and each enclosing checker's
/// formals (§17.2). An instantiated definition's items reach the inliner
/// flattened (`collect_effective_items`), so the lexical chain a class sat
/// in is recovered from the source definition here; a sibling generate
/// block's or sibling instance's declarations never enter the set.
pub(super) fn class_constraint_scopes(def: &Definition) -> HashMap<(u32, u32), HashSet<String>> {
    fn walk(
        items: &[ModuleItem],
        chain: &HashSet<String>,
        out: &mut HashMap<(u32, u32), HashSet<String>>,
    ) {
        // This slice's own direct declarations are visible to every class
        // in it and below, whatever order they are written in.
        let mut here = chain.clone();
        collect_direct_item_constraint_names(items, &mut here);
        for item in items {
            match item {
                ModuleItem::ClassDeclaration(c) => {
                    out.insert((c.span.start, c.span.end), here.clone());
                }
                // A generate region is not a scope (§27.3); its items were
                // already counted as direct above.
                ModuleItem::GenerateRegion(g) => walk(&g.items, &here, out),
                ModuleItem::GenerateIf(g) => {
                    for (_, branch) in &g.branches {
                        walk(branch, &here, out);
                    }
                }
                ModuleItem::GenerateCase(g) => {
                    for arm in &g.arms {
                        walk(&arm.items, &here, out);
                    }
                }
                ModuleItem::GenerateFor(g) => {
                    let mut inner = here.clone();
                    inner.insert(g.var.clone());
                    walk(&g.items, &inner, out);
                }
                ModuleItem::CheckerDeclaration(c) => {
                    let mut inner = here.clone();
                    collect_port_constraint_names(&c.ports, &mut inner);
                    walk(&c.items, &inner, out);
                }
                _ => {}
            }
        }
    }
    let mut chain = HashSet::default();
    collect_port_constraint_names(def.ports(), &mut chain);
    for pd in def.params() {
        collect_param_constraint_names(pd, &mut chain);
    }
    let mut out = HashMap::default();
    walk(def.items(), &chain, &mut out);
    out
}

/// Collect identifier names that are legal to reference from any class
/// constraint regardless of class membership: package- and top-level enum
/// constants, class names, parameters/localparams, and `const` data declarations.
/// Without these, a constraint such as `reg != ZERO` (where `ZERO` is a package enum
/// literal) is wrongly rejected as an undeclared identifier.
fn collect_global_constraint_names(
    all_defs: &HashMap<String, Definition>,
    allowed: &mut HashSet<String>,
) {
    for def in all_defs.values() {
        // Package and class names are legal roots of scoped constraint
        // references (`pkg::CONST`, `ClassName::STATIC`).
        allowed.insert(def.name().to_string());
        match def {
            Definition::Typedef(td) => {
                collect_enum_member_names(td, allowed, &HashMap::default())
            }
            Definition::Package(p) => {
                let params = enums::param_scope(
                    p.items.iter().filter_map(|it| match it {
                        crate::ast::decl::PackageItem::Parameter(pd) => Some(pd),
                        _ => None,
                    }),
                    &HashMap::default(),
                );
                for item in &p.items {
                    match item {
                        // §8.23 / §18.3 / §26.3: a package class is a legal
                        // root of a scoped reference (`codes::REQUEST`), just
                        // like a class recorded as a top-level definition.
                        crate::ast::decl::PackageItem::Class(c) => {
                            allowed.insert(c.name.name.clone());
                        }
                        crate::ast::decl::PackageItem::Typedef(td) => {
                            allowed.insert(td.name.name.clone());
                            collect_enum_member_names(td, allowed, &params);
                        }
                        crate::ast::decl::PackageItem::Parameter(pd) => {
                            if let ParameterKind::Data {
                                data_type,
                                assignments,
                            } = &pd.kind
                            {
                                // §6.19: `parameter enum {PA, PB} P` in a
                                // package installs PA/PB in that scope.
                                collect_dt_enum_member_names(data_type, allowed, &params);
                                for a in assignments {
                                    allowed.insert(a.name.name.clone());
                                }
                            }
                        }
                        crate::ast::decl::PackageItem::Data(d) => {
                            collect_dt_enum_member_names(&d.data_type, allowed, &params);
                            for decl in &d.declarators {
                                allowed.insert(decl.name.name.clone());
                            }
                        }
                        _ => {}
                    }
                }
            }
            // A module/interface/program's own declarations are NOT global:
            // only a class lexically inside it may name them, through the
            // enclosing-scope set its caller passes (§18.3, §23.9).
            _ => {}
        }
    }
}

/// §8.20/§18.5: the definition map a class declared in a MODULE body must be
/// validated against. A nested class's base is a `ModuleItem::ClassDeclaration`
/// of the same body, not a top-level definition, so resolving `extends` through
/// `all_defs` alone never found it: the base's properties never joined the
/// allowed set and a derived constraint referring to an INHERITED property was
/// rejected outright ("Undeclared identifier"), aborting the whole simulation.
/// The identical code at $unit or package scope was accepted, which is what
/// made it look like a constraint bug rather than a scoping one.
pub(super) fn defs_with_local_classes<'a>(
    items: &'a [ModuleItem],
    all_defs: Option<&HashMap<String, Definition<'a>>>,
) -> Option<HashMap<String, Definition<'a>>> {
    let mut local: Vec<(&'a str, &'a crate::ast::decl::ClassDeclaration)> = Vec::new();
    for it in items {
        if let ModuleItem::ClassDeclaration(cd) = it {
            local.push((cd.name.name.as_str(), cd));
        }
    }
    if local.is_empty() {
        return None;
    }
    let mut merged: HashMap<String, Definition<'a>> = all_defs.cloned().unwrap_or_default();
    for (n, cd) in local {
        // §23.9: the nearest lexical class hides an enclosing declaration.
        merged.insert(n.to_string(), Definition::Class(cd));
    }
    Some(merged)
}

pub(super) fn validate_class_constraints(
    c: &ClassDeclaration,
    all_defs: Option<&HashMap<String, Definition>>,
) -> Result<(), String> {
    // A package or $unit class has no enclosing module scope (§23.9).
    validate_class_constraints_in_body(c, all_defs, &[], &HashSet::default())
}

/// §8.3/§18.5: an instantiated module's own classes participate in base
/// lookup and scoped constraint names. Borrow its prepared body rather than
/// copying the design-wide definition table for each instance.
pub(super) fn validate_class_constraints_in_body(
    c: &ClassDeclaration,
    all_defs: Option<&HashMap<String, Definition>>,
    body_classes: &[&ClassDeclaration],
    enclosing_names: &HashSet<String>,
) -> Result<(), String> {
    // A class without a constraint has nothing to check (aionhw/xezim#871).
    if !c
        .items
        .iter()
        .any(|it| matches!(it, ClassItem::Constraint(_)))
    {
        return Ok(());
    }
    let mut allowed = HashSet::default();
    let mut seen = HashSet::default();
    // §8.13/§8.25: a name can be a member of a base that is not known here, so
    // it cannot be reported as undeclared.
    if !collect_class_member_names(c, all_defs, body_classes, &mut allowed, &mut seen) {
        return Ok(());
    }
    allowed.extend(body_classes.iter().map(|c| c.name.name.clone()));
    allowed.extend(enclosing_names.iter().cloned());
    if let Some(defs) = all_defs {
        collect_global_constraint_names(defs, &mut allowed);
    }
    let names = ConstraintNames { own: allowed };
    for item in &c.items {
        if let ClassItem::Constraint(con) = item {
            for it in &con.items {
                validate_constraint_item_names(it, &names, &[])?;
            }
        }
    }
    Ok(())
}

/// The names a class constraint may read (§18.3): the class's own members,
/// the global (package/$unit) names, and the declarations of the lexical
/// scope the class is declared in — all folded into `own` by the caller.
/// Nothing is looked up in the elaborated design: a bare signal/parameter
/// table hit, or the leaf of a prefixed signal key, accepted a sibling
/// instance's or parent module's declaration depending on inlining order,
/// which is the silent-wrong class §23.9 forbids.
struct ConstraintNames {
    own: HashSet<String>,
}

impl ConstraintNames {
    /// Whether `n` is a name a constraint may read; `locals` are the loop
    /// variables of the enclosing `foreach` constraints (§18.5.8.1).
    fn contains(&self, n: &str, locals: &[&str]) -> bool {
        locals.contains(&n) || self.own.contains(n)
    }
}

/// §6.21 (measured): a local variable WITH an initializer inside a
/// STATIC-lifetime task/function must carry an explicit `static` or
/// `automatic` keyword — the reference rejects the implicit form at compile
/// time ("implicitly static"), even under an explicit `task static`, and in
/// package scope too. Measured exemptions: for-header declarations,
/// initial/always block locals, no-init locals, automatic subroutines,
/// `module automatic` scope, and class methods.
/// §8.4/§6.20: `return null` is only meaningful for class-handle (or
/// chandle) return types. A function whose return type is an integral
/// vector — including the IMPLICIT logic return of `function f();` —
/// cannot return null (ivtest br_gh440; the reference rejects it).
pub(super) fn check_non_class_null_return(
    fd: &crate::ast::decl::FunctionDeclaration,
) -> Result<(), String> {
    let integral_ret = matches!(
        fd.return_type,
        DataType::Implicit { .. } | DataType::IntegerVector { .. } | DataType::IntegerAtom { .. }
    );
    if !integral_ret {
        return Ok(());
    }
    fn walk(s: &crate::ast::stmt::Statement, fname: &str) -> Result<(), String> {
        use crate::ast::stmt::StatementKind as SK;
        match &s.kind {
            SK::Return(Some(e)) if matches!(e.kind, ExprKind::Null) => Err(format!(
                "function '{}' has a non-class return type and cannot return null (§8.4)",
                fname
            )),
            SK::SeqBlock { stmts, .. } | SK::ParBlock { stmts, .. } => {
                for st in stmts {
                    walk(st, fname)?;
                }
                Ok(())
            }
            SK::If {
                then_stmt,
                else_stmt,
                ..
            } => {
                walk(then_stmt, fname)?;
                if let Some(e) = else_stmt {
                    walk(e, fname)?;
                }
                Ok(())
            }
            SK::For { body, .. }
            | SK::Foreach { body, .. }
            | SK::While { body, .. }
            | SK::DoWhile { body, .. }
            | SK::Repeat { body, .. }
            | SK::Forever { body, .. } => walk(body, fname),
            SK::Case { items, .. } => {
                for it in items {
                    walk(&it.stmt, fname)?;
                }
                Ok(())
            }
            SK::TimingControl { stmt, .. } => walk(stmt, fname),
            _ => Ok(()),
        }
    }
    for st in &fd.items {
        walk(st, &fd.name.name.name)?;
    }
    Ok(())
}
