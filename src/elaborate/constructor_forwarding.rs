//! IEEE 1800-2023 §8.17: constructor argument forwarding.
//!
//! * `function new(default);` takes the argument list of the nearest base
//!   constructor that declares one (an empty list when no base does) and,
//!   when the class has a base, opens with `super.new` of those arguments
//!   unless its body calls `super.new` itself.
//! * `extends Base(default)` on a class with an explicit constructor opens
//!   that constructor the same way; a class with no constructor of its own
//!   already hands its `new` arguments to the base at run time.
//! * `super.new(default)` in a constructor body is `super.new` with the
//!   constructor's formals, in order.
//!
//! Rewrites the parsed descriptions before they are registered, so every
//! registry sees one declaration and the formals exist by the time a
//! constructor body is checked for undeclared names. A formal is copied
//! whole, so its declared type and default value travel with it.

use crate::ast::{Description, Identifier};
use crate::ast::decl::{
    ClassDeclaration, ClassItem, ClassMethodKind, ClassQualifier, FunctionDeclaration, FunctionPort,
    ModuleItem, PackageItem,
};
use crate::ast::expr::{CallData, ExprKind, Expression, HierPathSegment, HierarchicalIdentifier};
use crate::ast::stmt::{Statement, StatementKind};
use crate::ast::types::DataType;
use crate::hasher::{HashMap, HashSet};

/// A constructor declaration: in its class, or an out-of-body
/// `function C::new(...)` (`class` names the class).
enum Site<'a> {
    Class(&'a mut ClassDeclaration),
    OutOfBody {
        class: String,
        func: &'a mut FunctionDeclaration,
    },
}

#[derive(Clone, Default)]
struct Ctor {
    ports: Vec<FunctionPort>,
    default_args_pos: Option<usize>,
}

/// The constructor declared in the class body, if any.
fn class_ctor(c: &mut ClassDeclaration) -> Option<&mut FunctionDeclaration> {
    c.items.iter_mut().find_map(|it| match it {
        ClassItem::Method(m) => match &mut m.kind {
            ClassMethodKind::Function(f) | ClassMethodKind::Extern(f)
                if f.name.scopes.is_empty() && f.name.name.name == "new" =>
            {
                Some(f)
            }
            _ => None,
        },
        _ => None,
    })
}

fn out_of_body_ctor(f: &FunctionDeclaration) -> Option<String> {
    (f.name.name.name == "new")
        .then(|| f.name.scopes.last().map(|s| s.name.name.clone()))
        .flatten()
}

fn package_item(item: &mut PackageItem, f: &mut dyn FnMut(Site<'_>)) {
    match item {
        PackageItem::Class(c) => class(c, f),
        PackageItem::Function(fd) => {
            if let Some(class) = out_of_body_ctor(fd) {
                f(Site::OutOfBody { class, func: fd });
            }
        }
        _ => {}
    }
}

fn walk(descriptions: &mut [Description], f: &mut dyn FnMut(Site<'_>)) {
    for d in descriptions.iter_mut() {
        match d {
            Description::Module(m) => items(&mut m.items, f),
            Description::Interface(m) => items(&mut m.items, f),
            Description::Program(m) => items(&mut m.items, f),
            Description::Package(p) => {
                for item in &mut p.items {
                    package_item(item, f);
                }
            }
            Description::Class(c) => class(c, f),
            Description::PackageItem(item) => package_item(item, f),
            _ => {}
        }
    }
}

fn class(c: &mut ClassDeclaration, f: &mut dyn FnMut(Site<'_>)) {
    for it in &mut c.items {
        if let ClassItem::Class(nested) = it {
            class(nested, f);
        }
    }
    f(Site::Class(c));
}

fn items(body: &mut [ModuleItem], f: &mut dyn FnMut(Site<'_>)) {
    for item in body {
        match item {
            ModuleItem::ClassDeclaration(c) => class(c, f),
            ModuleItem::FunctionDeclaration(fd) => {
                if let Some(class) = out_of_body_ctor(fd) {
                    f(Site::OutOfBody { class, func: fd });
                }
            }
            ModuleItem::GenerateRegion(g) => items(&mut g.items, f),
            ModuleItem::GenerateFor(g) => items(&mut g.items, f),
            ModuleItem::GenerateIf(g) => {
                for (_, branch) in &mut g.branches {
                    items(branch, f);
                }
            }
            ModuleItem::GenerateCase(g) => {
                for arm in &mut g.arms {
                    items(&mut arm.items, f);
                }
            }
            ModuleItem::NestedModule(m) => items(&mut m.items, f),
            _ => {}
        }
    }
}

fn ident(path: &[&str], span: crate::ast::Span) -> Expression {
    Expression::new(
        ExprKind::Ident(Box::new(HierarchicalIdentifier {
            root: None,
            module_scoped: false,
            path: path
                .iter()
                .map(|n| HierPathSegment {
                    name: Identifier {
                        name: n.to_string(),
                        span,
                    },
                    selects: Vec::new(),
                    scoped: false,
                })
                .collect(),
            span,
            cached_signal_id: crate::ast::cache::SignalCache::new(None),
            cached_resolved_name: crate::ast::cache::NameCache::new(),
            bound: crate::ast::binding::Bound::UNSET,
        })),
        span,
    )
}

fn is_default_ident(e: &Expression) -> bool {
    matches!(&e.kind, ExprKind::Ident(h)
        if h.root.is_none()
            && h.path.len() == 1
            && h.path[0].name.name == "default"
            && h.path[0].selects.is_empty())
}

/// The argument list of a `super.new(...)` call expression.
fn super_new_args(e: &mut Expression) -> Option<&mut Vec<Expression>> {
    let ExprKind::Call(bx_call) = &mut e.kind else {
        return None;
    };let (func, args) = (&mut bx_call.func, &mut bx_call.args);
    let is_super_new = match &func.kind {
        ExprKind::Ident(bx_ident) => { let h = &**bx_ident;
            h.path.len() == 2 && h.path[0].name.name == "super" && h.path[1].name.name == "new"
        }
        ExprKind::MemberAccess(bx_member_access) => {let (expr, member) = (&bx_member_access.expr, &bx_member_access.member);
            member.name == "new"
                && matches!(&expr.kind, ExprKind::Ident(h)
                    if h.path.len() == 1 && h.path[0].name.name == "super")
        }
        _ => false,
    };
    is_super_new.then_some(args)
}

/// Expands `super.new(default)` in a constructor body; reports whether the
/// body calls `super.new` at all, and whether it uses `super.new(default)`.
fn rewrite(
    stmts: &mut [Statement],
    formals: &[Expression],
    saw: &mut bool,
    saw_default: &mut bool,
) {
    for s in stmts.iter_mut() {
        match &mut s.kind {
            StatementKind::Expr(e) => {
                if let Some(args) = super_new_args(e) {
                    *saw = true;
                    if args.len() == 1 && is_default_ident(&args[0]) {
                        *saw_default = true;
                        *args = formals.to_vec();
                    }
                }
            }
            StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
                rewrite(stmts, formals, saw, saw_default)
            }
            StatementKind::If {
                then_stmt,
                else_stmt,
                ..
            } => {
                rewrite(std::slice::from_mut(then_stmt), formals, saw, saw_default);
                if let Some(e) = else_stmt {
                    rewrite(std::slice::from_mut(e), formals, saw, saw_default);
                }
            }
            _ => {}
        }
    }
}

fn collect_local_members(c: &ClassDeclaration) -> HashSet<String> {
    let mut locals = HashSet::default();
    for item in &c.items {
        match item {
            ClassItem::Property(p) if p.qualifiers.contains(&ClassQualifier::Local) => {
                for d in &p.declarators {
                    locals.insert(d.name.name.clone());
                }
                if let DataType::Enum(et) = &p.data_type {
                    for m in &et.members {
                        locals.insert(m.name.name.clone());
                    }
                }
            }
            ClassItem::Method(m) if m.qualifiers.contains(&ClassQualifier::Local) => match &m.kind {
                ClassMethodKind::Function(f)
                | ClassMethodKind::PureVirtual(f)
                | ClassMethodKind::Extern(f) => {
                    locals.insert(f.name.name.name.clone());
                }
                ClassMethodKind::Task(t) => {
                    locals.insert(t.name.name.name.clone());
                }
            },
            _ => {}
        }
    }
    locals
}

fn expr_refs_local(
    e: &Expression,
    locals: &HashSet<String>,
) -> Option<String> {
    if locals.is_empty() {
        return None;
    }
    match &e.kind {
        ExprKind::Ident(bx_ident1) if (&**bx_ident1).root.is_none() => { let h = &**bx_ident1;
            let first = h.path.first()?.name.name.as_str();
            if first == "this" {
                let second = h.path.get(1)?.name.name.as_str();
                if locals.contains(second) {
                    return Some(second.to_string());
                }
            } else if locals.contains(first) {
                return Some(first.to_string());
            }
            for seg in &h.path {
                for sel in &seg.selects {
                    if let Some(m) = expr_refs_local(sel, locals) {
                        return Some(m);
                    }
                }
            }
            None
        }
        ExprKind::This
        | ExprKind::Dollar
        | ExprKind::Null
        | ExprKind::Number(_)
        | ExprKind::StringLiteral(_)
        | ExprKind::TypeLiteral(_)
        | ExprKind::Empty => None,
        ExprKind::Unary { operand, .. } | ExprKind::Paren(operand) => {
            expr_refs_local(operand, locals)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_refs_local(left, locals).or_else(|| expr_refs_local(right, locals))
        }
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => expr_refs_local(condition, locals)
            .or_else(|| expr_refs_local(then_expr, locals))
            .or_else(|| expr_refs_local(else_expr, locals)),
        ExprKind::Concatenation(xs) => xs.iter().find_map(|x| expr_refs_local(x, locals)),
        ExprKind::AssignmentPattern(items) => items
            .iter()
            .find_map(|it| expr_refs_local(it.expr(), locals)),
        ExprKind::TypedPattern { pattern, .. } => expr_refs_local(pattern, locals),
        ExprKind::Replication(bx_replication) => { let (count, exprs) = (&bx_replication.count, &bx_replication.exprs); expr_refs_local(count, locals)
            .or_else(|| exprs.iter().find_map(|x| expr_refs_local(x, locals))) },
        ExprKind::Call(bx_call1) => { let (func, args) = (&bx_call1.func, &bx_call1.args); expr_refs_local(func, locals)
            .or_else(|| args.iter().find_map(|x| expr_refs_local(x, locals))) },
        ExprKind::NamedArg(bx_named_arg) => { let expr = &bx_named_arg.expr; expr
            .as_deref()
            .and_then(|x| expr_refs_local(x, locals)) },
        ExprKind::SystemCall(bx_system_call) => { let args = &bx_system_call.args; args.iter().find_map(|x| expr_refs_local(x, locals)) },
        ExprKind::MemberAccess(bx_member_access1) => {let (expr, member) = (&bx_member_access1.expr, &bx_member_access1.member);
            if matches!(&expr.kind, ExprKind::This) && locals.contains(&member.name) {
                return Some(member.name.clone());
            }
            expr_refs_local(expr, locals)
        }
        ExprKind::Index { expr, index } => {
            expr_refs_local(expr, locals).or_else(|| expr_refs_local(index, locals))
        }
        ExprKind::RangeSelect(bx_range_select) => { let (expr, left, right) = (&bx_range_select.expr, &bx_range_select.left, &bx_range_select.right); expr_refs_local(expr, locals)
            .or_else(|| expr_refs_local(left, locals))
            .or_else(|| expr_refs_local(right, locals)) },
        _ => None,
    }
}

fn effective_with_owners(
    name: &str,
    ctors: &HashMap<String, Ctor>,
    bases: &HashMap<String, (Option<String>, bool)>,
    visiting: &mut HashSet<String>,
) -> Vec<(FunctionPort, String)> {
    if !visiting.insert(name.to_string()) {
        return Vec::new();
    }
    let out = if let Some(c) = ctors.get(name) {
        if let Some(pos) = c.default_args_pos {
            let parent_ports = match bases.get(name).and_then(|(b, _)| b.as_deref()) {
                Some(b) => effective_with_owners(b, ctors, bases, visiting),
                None => Vec::new(),
            };
            let pos = pos.min(c.ports.len());
            let mut combined = Vec::with_capacity(c.ports.len() + parent_ports.len());
            combined.extend(
                c.ports[..pos]
                    .iter()
                    .map(|p| (p.clone(), name.to_string())),
            );
            combined.extend(parent_ports);
            combined.extend(
                c.ports[pos..]
                    .iter()
                    .map(|p| (p.clone(), name.to_string())),
            );
            combined
        } else {
            c.ports
                .iter()
                .map(|p| (p.clone(), name.to_string()))
                .collect()
        }
    } else if let Some(b) = bases.get(name).and_then(|(b, _)| b.as_deref()) {
        effective_with_owners(b, ctors, bases, visiting)
    } else {
        Vec::new()
    };
    visiting.remove(name);
    out
}

/// Validates §8.17 `default` constructor rules and rewrites one constructor:
/// splices forwarded superclass formals at `default_args_pos`, expands
/// `super.new(default)`, and inserts implicit leading `super.new(...)`.
fn apply(
    cname: &str,
    f: &mut FunctionDeclaration,
    super_with_owners: &[(FunctionPort, String)],
    ext_default: bool,
    has_base: bool,
    local_members: &HashMap<String, HashSet<String>>,
) -> Result<(), String> {
    // §8.17 diagnostics name the offending constructor; render them at its
    // own span (the TLS sources are published before this pass).
    let ctor_err = |m: String| Err(crate::elaborate::tls_span_error(f.span, &m));
    let default_pos = f.default_args_index();
    if !has_base && default_pos.is_some() {
        return ctor_err(format!(
            "Class '{}' declares constructor 'function new(default)' without a base class (IEEE 1800-2023 §8.17)",
            cname
        ));
    }
    if ext_default && default_pos.is_none() {
        return ctor_err(format!(
            "Class '{}' specifies 'extends Base(default)' with an explicit constructor that omits 'default' (IEEE 1800-2023 §8.17)",
            cname
        ));
    }
    if let Some(pos) = default_pos {
        for ep in &f.ports {
            if super_with_owners
                .iter()
                .any(|(sp, _)| sp.name.name == ep.name.name)
            {
                return ctor_err(format!(
                    "Class '{}' constructor formal '{}' collides with forwarded superclass constructor formal (IEEE 1800-2023 §8.17)",
                    cname, ep.name.name
                ));
            }
        }
        let pos = pos.min(f.ports.len());
        let mut combined = Vec::with_capacity(f.ports.len() + super_with_owners.len());
        combined.extend(f.ports[..pos].iter().cloned());
        combined.extend(super_with_owners.iter().map(|(p, _)| p.clone()));
        combined.extend(f.ports[pos..].iter().cloned());
        f.ports = combined;
    }
    let span = f.span;
    let super_actuals: Vec<Expression> = super_with_owners
        .iter()
        .map(|(p, _)| ident(&[p.name.name.as_str()], p.span))
        .collect();
    let mut saw_super_new = false;
    let mut saw_super_default = false;
    rewrite(
        &mut f.items,
        &super_actuals,
        &mut saw_super_new,
        &mut saw_super_default,
    );
    if ext_default && saw_super_default {
        return ctor_err(format!(
            "Class '{}' cannot specify 'extends Base(default)' together with 'super.new(default)' (IEEE 1800-2023 §8.17)",
            cname
        ));
    }
    if saw_super_default && default_pos.is_none() && !ext_default {
        return ctor_err(format!(
            "Class '{}' calls 'super.new(default)' in a constructor that does not specify 'default' (IEEE 1800-2023 §8.17)",
            cname
        ));
    }
    let forwards = default_pos.is_some() || ext_default;
    if (forwards || saw_super_default) && !super_with_owners.is_empty() {
        for (sp, owner) in super_with_owners {
            if let Some(def) = &sp.default
                && let Some(locals) = local_members.get(owner)
                && let Some(mem) = expr_refs_local(def, locals)
            {
                return ctor_err(format!(
                    "Class '{}' forwards superclass constructor argument '{}' whose default value references 'local' member '{}' in '{}' (IEEE 1800-2023 §8.17)",
                    cname, sp.name.name, mem, owner
                ));
            }
        }
    }
    if forwards && has_base && !saw_super_new {
        let call = Expression::new(
            ExprKind::Call(Box::new(CallData {
                func: Box::new(ident(&["super", "new"], span)),
                args: super_actuals,
            })),
            span,
        );
        f.items
            .insert(0, Statement::new(StatementKind::Expr(call), span));
    }
    Ok(())
}

pub(crate) fn forward(descriptions: &mut [Description]) -> Result<(), String> {
    // Pass 1: every class's base, local members, and constructor argument list.
    let mut ctors: HashMap<String, Ctor> = HashMap::default();
    let mut bases: HashMap<String, (Option<String>, bool)> = HashMap::default();
    let mut local_members: HashMap<String, HashSet<String>> = HashMap::default();
    walk(descriptions, &mut |site| match site {
        Site::Class(c) => {
            let name = c.name.name.clone();
            let locals = collect_local_members(c);
            if !locals.is_empty() {
                local_members.insert(name.clone(), locals);
            }
            let ext = c.extends.as_ref();
            bases.insert(
                name.clone(),
                (
                    ext.map(|e| e.name.name.clone()),
                    ext.is_some_and(|e| e.default_args),
                ),
            );
            if let Some(f) = class_ctor(c) {
                let dpos = f.default_args_index();
                let slot = ctors.entry(name).or_default();
                // An out-of-body definition seen first keeps its list.
                if slot.ports.is_empty() && slot.default_args_pos.is_none() {
                    *slot = Ctor {
                        ports: f.ports.clone(),
                        default_args_pos: dpos,
                    };
                }
            }
        }
        Site::OutOfBody { class, func } => {
            let dpos = func.default_args_index();
            let slot = ctors.entry(class).or_default();
            if slot.ports.is_empty() || dpos.is_some() {
                *slot = Ctor {
                    ports: func.ports.clone(),
                    default_args_pos: dpos,
                };
            }
        }
    });
    // Pass 2: validate and rewrite constructors.
    let mut err: Option<String> = None;
    walk(descriptions, &mut |site| {
        if err.is_some() {
            return;
        }
        match site {
            Site::Class(c) => {
                let name = c.name.name.clone();
                let base_name = c.extends.as_ref().map(|e| e.name.name.clone());
                let has_base = base_name.is_some();
                let ext_default = c.extends.as_ref().is_some_and(|e| e.default_args);
                if let Some(f) = class_ctor(c) {
                    let mut visiting = HashSet::default();
                    visiting.insert(name.clone());
                    let super_ports = base_name
                        .as_deref()
                        .map_or_else(Vec::new, |b| {
                            effective_with_owners(b, &ctors, &bases, &mut visiting)
                        });
                    if let Err(e) = apply(
                        &name,
                        f,
                        &super_ports,
                        ext_default,
                        has_base,
                        &local_members,
                    ) {
                        err = Some(e);
                    }
                }
            }
            Site::OutOfBody { class, func } => {
                let (base, ext_default) = bases.get(&class).cloned().unwrap_or((None, false));
                let mut visiting = HashSet::default();
                visiting.insert(class.clone());
                let super_ports = base
                    .as_deref()
                    .map_or_else(Vec::new, |b| {
                        effective_with_owners(b, &ctors, &bases, &mut visiting)
                    });
                if let Err(e) = apply(
                    &class,
                    func,
                    &super_ports,
                    ext_default,
                    base.is_some(),
                    &local_members,
                ) {
                    err = Some(e);
                }
            }
        }
    });
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}
