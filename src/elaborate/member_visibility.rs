use super::*;
use crate::ast::decl::{ConstraintItem, ConstraintRange, DistWeight};

/// Resolve the DECLARED (static) class type name of an expression, if it can
/// be determined from elaboration-time type information alone.
///
/// `current_class` is `Some(C)` while inside a method of class `C`;
/// `locals` maps a method-local variable (or `this`-member) name to its
/// declared `DataType`. Returns `None` (leave unchecked) when the class type
/// cannot be statically pinned, so the member-visibility pass never rejects a
/// legal access it cannot prove illegal.
fn static_base_class(
    e: &Expression,
    current_class: Option<&str>,
    locals: &HashMap<String, crate::ast::types::DataType>,
    elab: &ElaboratedModule,
) -> Option<String> {
    match &e.kind {
        ExprKind::This => current_class.map(|c| c.to_string()),
        ExprKind::Specialization(bx_specialization) => {let base = &bx_specialization.base;
            static_base_class(base, current_class, locals, elab)
        }
        ExprKind::Ident(bx_ident) if (&**bx_ident).path.len() == 1 => { let h = &**bx_ident;
            let name = crate::sv_parser::strip_unit_scope_name(&h.path[0].name.name)
                .unwrap_or(&h.path[0].name.name);
            resolve_name_class(name, current_class, locals, elab)
                .or_else(|| resolve_known_class(elab, name))
        }
        ExprKind::MemberAccess(bx_member_access) => {let (base, member) = (&bx_member_access.expr, &bx_member_access.member);
            let base_cls = static_base_class(base, current_class, locals, elab)?;
            let nested = format!("{}::{}", base_cls, member.name);
            if elab.classes.contains_key(&nested) {
                return Some(nested);
            }
            let cd = elab.classes.get(&base_cls)?;
            // A collection property is not a handle of its element class.
            if is_collection_property(cd, &member.name) {
                return None;
            }
            // A property of a class-typed base with a declared class type.
            let dt = cd.property_types.get(&member.name)?;
            let tn = get_type_name(dt)?;
            if elab
                .typedef_unpacked_dims
                .get(&tn)
                .is_some_and(|d| !d.is_empty())
                || is_type_param_name(elab, &base_cls, &tn)
                || current_class.is_some_and(|cc| is_type_param_name(elab, cc, &tn))
            {
                return None;
            }
            resolve_known_class(elab, &tn)
        }
        // §13.4/§8.14: a call receiver's static class is the callee's
        // DECLARED return type, never the returned object's dynamic class.
        ExprKind::Call(bx_call) => {
            let (dt, callee_class) =
                call_declared_return_type(&bx_call.func, current_class, locals, elab)?;
            let tn = get_type_name(&dt)?;
            if callee_class
                .as_deref()
                .is_some_and(|cc| is_type_param_name(elab, cc, &tn))
                || current_class.is_some_and(|cc| is_type_param_name(elab, cc, &tn))
                || elab
                    .typedef_unpacked_dims
                    .get(&tn)
                    .is_some_and(|d| !d.is_empty())
            {
                return None;
            }
            resolve_known_class(elab, &tn)
        }
        ExprKind::Paren(inner) => static_base_class(inner, current_class, locals, elab),
        // §7.4/§8.18: an indexed collection element carries the
        // collection's element class, so `h.items[0].secret` is checked
        // against the element class like `h.item.secret` is.
        ExprKind::Index { expr, .. } => {
            static_element_class(expr, current_class, locals, elab)
        }
        _ => None,
    }
}

/// The declared element class of a collection expression being indexed:
/// a collection property of a class-typed base, or a module collection
/// variable. `None` for anything else (a packed-vector index, a local
/// collection whose element type was not recorded).
/// The element class of a one-dimensional collection property, or
/// `None` when one index still leaves a collection (§7.4.5: `qq[0]`
/// of `fifo qq[$][$]` is a queue, not a fifo) or the element type is
/// a type parameter of the declaring/current class (§8.25: `T` must
/// not resolve to a global class named `T`).
fn element_class_of_property(
    cd: &crate::elaborate::ElaboratedClass,
    declaring: &str,
    member: &str,
    current_class: Option<&str>,
    elab: &ElaboratedModule,
) -> Option<String> {
    if cd.prop_coll_shapes.contains_key(member)
        || cd.array_nd_properties.contains_key(member)
        || cd.static_nd_arrays.contains_key(member)
        || cd.array_of_coll_properties.contains_key(member)
        || cd.dynamic_assoc_properties.contains_key(member)
        || cd.dynamic_tail_properties.contains_key(member)
    {
        return None;
    }
    let dt = cd.property_types.get(member)?;
    let tn = get_type_name(dt)?;
    if elab
        .typedef_unpacked_dims
        .get(&tn)
        .is_some_and(|d| !d.is_empty())
        || cd
            .typedef_unpacked_dims
            .get(&tn)
            .is_some_and(|d| !d.is_empty())
        || is_type_param_name(elab, declaring, &tn)
        || current_class.is_some_and(|cc| is_type_param_name(elab, cc, &tn))
    {
        return None;
    }
    resolve_known_class(elab, &tn)
}

/// The class a declared type names, or `None` when it cannot be
/// pinned: a collection typedef (unpacked dimensions remain) or a
/// type parameter of the declaring/current class (§8.25 — `T` must
/// not resolve to a global class named `T`).
fn declared_type_class(
    elab: &ElaboratedModule,
    dt: &crate::ast::types::DataType,
    declaring: Option<&str>,
    current_class: Option<&str>,
) -> Option<String> {
    let tn = get_type_name(dt)?;
    if elab
        .typedef_unpacked_dims
        .get(&tn)
        .is_some_and(|d| !d.is_empty())
        || declaring.is_some_and(|d| {
            elab.classes
                .get(d)
                .is_some_and(|cd| {
                    cd.typedef_unpacked_dims
                        .get(&tn)
                        .is_some_and(|dims| !dims.is_empty())
                })
                || is_type_param_name(elab, d, &tn)
        })
        || current_class.is_some_and(|cc| is_type_param_name(elab, cc, &tn))
    {
        return None;
    }
    resolve_known_class(elab, &tn)
}

fn static_element_class(
    e: &Expression,
    current_class: Option<&str>,
    locals: &HashMap<String, crate::ast::types::DataType>,
    elab: &ElaboratedModule,
) -> Option<String> {
    match &e.kind {
        ExprKind::Paren(inner) => static_element_class(inner, current_class, locals, elab),
        ExprKind::MemberAccess(bx_member_access) => {
            let (base, member) = (&bx_member_access.expr, &bx_member_access.member);
            let base_cls = static_base_class(base, current_class, locals, elab)?;
            // Walk the extends chain: an inherited collection property
            // is still a member of the derived class (§8.14).
            let mut cur = Some(base_cls);
            let mut guard = 0;
            while let Some(cname) = cur {
                guard += 1;
                if guard > 64 {
                    return None;
                }
                let cd = elab.classes.get(&cname)?;
                if is_collection_property(cd, &member.name) {
                    return element_class_of_property(
                        cd,
                        &cname,
                        &member.name,
                        current_class,
                        elab,
                    );
                }
                if cd.property_types.contains_key(&member.name) {
                    return None;
                }
                cur = cd.extends.clone();
            }
            None
        }
        ExprKind::Ident(h) if h.path.len() >= 2 => {
            // `h.items[0]`: the flattened path's last segment is the
            // collection property; earlier segments are class-typed
            // properties.
            let mut cls = resolve_name_class(&h.path[0].name.name, current_class, locals, elab)
                .or_else(|| resolve_known_class(elab, &h.path[0].name.name))?;
            for seg in &h.path[1..h.path.len() - 1] {
                let cd = elab.classes.get(&cls)?;
                if is_collection_property(cd, &seg.name.name) {
                    return None;
                }
                let dt = cd.property_types.get(&seg.name.name)?;
                cls = declared_type_class(elab, dt, Some(&cls), current_class)?;
            }
            let member = &h.path.last()?.name.name;
            let mut cur = Some(cls);
            let mut guard = 0;
            while let Some(cname) = cur {
                guard += 1;
                if guard > 64 {
                    return None;
                }
                let cd = elab.classes.get(&cname)?;
                if is_collection_property(cd, member) {
                    return element_class_of_property(cd, &cname, member, current_class, elab);
                }
                if cd.property_types.contains_key(member) {
                    return None;
                }
                cur = cd.extends.clone();
            }
            None
        }
        ExprKind::Ident(h) if h.path.len() == 1 => {
            let name = &h.path[0].name.name;
            if locals.contains_key(name) {
                let dt = locals.get(&format!("{name}[]"))?;
                return declared_type_class(elab, dt, None, current_class);
            }
            // A collection property of `this` shadows a same-name
            // module collection (§8.14): walk the extends chain first.
            if let Some(cc) = current_class {
                let mut cur = Some(cc.to_string());
                let mut guard = 0;
                while let Some(cname) = cur {
                    guard += 1;
                    if guard > 64 {
                        return None;
                    }
                    let Some(cd) = elab.classes.get(&cname) else {
                        break;
                    };
                    if is_collection_property(cd, name) {
                        return element_class_of_property(
                            cd,
                            &cname,
                            name,
                            current_class,
                            elab,
                        );
                    }
                    if cd.property_types.contains_key(name) {
                        return None;
                    }
                    cur = cd.extends.clone();
                }
            }
            if elab.coll_shapes.contains_key(name)
                || elab.arrays_2d.contains_key(name)
                || elab.arrays_nd.contains_key(name)
            {
                // One index into a multi-dimensional collection still
                // leaves a collection (§7.4.5).
                return None;
            }
            if !(elab.queue_vars.contains(name)
                || elab.dynamic_arrays.contains(name)
                || elab.arrays.contains_key(name)
                || elab.associative_arrays.contains_key(name))
            {
                return None;
            }
            if let Some(tn) = elab
                .signals
                .get(name)
                .and_then(|sig| sig.type_name.clone())
            {
                return resolve_known_class(elab, &tn);
            }
            let dt = elab.var_decl_types.get(name)?;
            let tn = get_type_name(dt)?;
            resolve_known_class(elab, &tn)
        }
        _ => None,
    }
}

/// Return the class name if `name` (possibly a parameterized specialization
/// like `foo#(bar)` or a type parameter) maps to a real class in `elab.classes`
/// or a real base-class chain root. Only such names are safe to enforce on.
fn resolve_known_class(elab: &ElaboratedModule, name: &str) -> Option<String> {
    if elab.classes.contains_key(name) {
        return Some(name.to_string());
    }
    let base = name.split('#').next().unwrap_or(name);
    if elab.classes.contains_key(base) {
        return Some(base.to_string());
    }
    None
}

/// True when property `name` of class `cd` is a collection (queue,
/// associative, dynamic or fixed array, static or instance), so it is
/// not a handle of its element class.
fn is_collection_property(cd: &crate::elaborate::ElaboratedClass, name: &str) -> bool {
    cd.queue_properties.contains_key(name)
        || cd.assoc_properties.contains_key(name)
        || cd.array_properties.contains_key(name)
        || cd.array_nd_properties.contains_key(name)
        || cd.static_collections.iter().any(|(n, _, _)| n == name)
        || cd.static_fixed_arrays.iter().any(|(n, _, _, _)| n == name)
        || cd.static_nd_arrays.contains_key(name)
}

/// Span-free identity of a declared type, for telling whether two
/// declarations of one name agree.
fn type_identity(dt: &crate::ast::types::DataType) -> String {
    use crate::ast::types::DataType as D;
    match dt {
        D::TypeReference { name, .. } => {
            let scopes: Vec<&str> = name.scopes.iter().map(|s| s.name.name.as_str()).collect();
            format!("ref:{}::{}", scopes.join("::"), name.name.name)
        }
        D::IntegerAtom { kind, .. } => format!("atom:{kind:?}"),
        D::IntegerVector { kind, .. } => format!("vec:{kind:?}"),
        D::Real { kind, .. } => format!("real:{kind:?}"),
        D::Void(_) => "void".to_string(),
        D::Implicit { .. } => "implicit".to_string(),
        D::Simple { kind, .. } => format!("simple:{kind:?}"),
        other => format!("other:{}", std::mem::discriminant(other).hash_value()),
    }
}

trait HashValue {
    fn hash_value(&self) -> u64;
}
impl HashValue for std::mem::Discriminant<crate::ast::types::DataType> {
    fn hash_value(&self) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        self.hash(&mut h);
        h.finish()
    }
}

/// Search up the `extends` chain from `start` for the class that declares a
/// member named `mname` (a property OR a method). Returns the declaring
/// class's name. LRM §8.2 visibility is declared-type-based, so inherited
/// `local`/`protected` members keep the declaring class's visibility.
fn member_declaring_class(elab: &ElaboratedModule, start: &str, mname: &str) -> Option<String> {
    let mut cur = Some(start.to_string());
    let mut guard = 0;
    while let Some(cname) = cur {
        guard += 1;
        if guard > 64 {
            break;
        }
        let cd = elab.classes.get(&cname)?;
        if cd.properties.contains_key(mname) || cd.methods.contains_key(mname) {
            return Some(cname);
        }
        cur = cd.extends.clone();
    }
    None
}

/// True if `candidate` is `base` or derives from it (walks `extends` up).
pub(super) fn class_is_or_extends(elab: &ElaboratedModule, candidate: &str, base: &str) -> bool {
    let mut cur = Some(candidate.to_string());
    let mut guard = 0;
    while let Some(c) = cur {
        guard += 1;
        if guard > 64 {
            break;
        }
        if c == base {
            return true;
        }
        cur = elab.classes.get(&c).and_then(|cd| cd.extends.clone());
    }
    false
}

/// True if `inner` is lexically nested inside `outer` (§8.23).
pub(super) fn class_is_nested_inside(
    elab: &ElaboratedModule,
    inner: &str,
    outer: &str,
) -> bool {
    let mut cur = elab
        .classes
        .get(inner)
        .and_then(|cd| cd.enclosing.clone())
        .or_else(|| inner.rsplit_once("::").map(|(p, _)| p.to_string()));
    let mut guard = 0;
    while let Some(enc) = cur {
        guard += 1;
        if guard > 32 {
            break;
        }
        if enc == outer {
            return true;
        }
        cur = elab
            .classes
            .get(&enc)
            .and_then(|cd| cd.enclosing.clone())
            .or_else(|| enc.rsplit_once("::").map(|(p, _)| p.to_string()));
    }
    false
}

/// The `local`/`protected` member-visibility check for a single
/// `base.member` access.
///
/// `access_scope` is `None` for module-level (top / procedural / continuous
/// assign) code — which can never sit inside a class and therefore can never
/// legally reach a `local`/`protected` member — and `Some(C)` inside a method
/// of class `C`.
fn check_member_visibility(
    elab: &ElaboratedModule,
    base_class: Option<String>,
    member_name: &str,
    access_scope: Option<&str>,
    span: Span,
) -> Result<(), String> {
    use crate::ast::decl::ClassQualifier;
    // We only reject accesses we can prove are on a real class's member.
    let Some(base_class) = base_class else {
        return Ok(());
    };
    let Some(declaring) = member_declaring_class(elab, &base_class, member_name) else {
        return Ok(());
    };
    let Some(cd) = elab.classes.get(&declaring) else {
        return Ok(());
    };

    let method_quals = cd.methods.get(member_name).map(|m| &m.qualifiers);
    let is_local = cd.local_properties.contains(member_name)
        || method_quals.is_some_and(|q| q.contains(&ClassQualifier::Local));
    let is_protected = cd.protected_properties.contains(member_name)
        || method_quals.is_some_and(|q| q.contains(&ClassQualifier::Protected));

    if is_local || is_protected {
        let allowed = match access_scope {
            None => false,
            Some(cc) => {
                if is_local {
                    cc == declaring || class_is_nested_inside(elab, cc, &declaring)
                } else if is_protected {
                    class_is_or_extends(elab, cc, &declaring)
                        || class_is_nested_inside(elab, cc, &declaring)
                } else {
                    false
                }
            }
        };
        if !allowed {
            let kw = if is_local { "local" } else { "protected" };
            let loc = span_location(elab, span)
                .map(|l| format!(" at {}", l))
                .unwrap_or_default();
            return Err(format!(
                "Illegal access to {} member '{}'{} (member of class '{}')",
                kw, member_name, loc, declaring
            ));
        }
    }
    Ok(())
}

/// The declared return type of the method `mname` as seen from class
/// `start`, walking the `extends` and `implements` chains, with the class
/// that declares it (for resolving type parameters and class-local
/// typedefs in the return type). `None` when the method is not found or
/// is a task (tasks return no value).
fn method_declared_return_type(
    elab: &ElaboratedModule,
    start: &str,
    mname: &str,
) -> Option<(crate::ast::types::DataType, String)> {
    let mut queue = vec![start.to_string()];
    let mut seen: HashSet<String> = HashSet::default();
    while let Some(cname) = queue.pop() {
        if !seen.insert(cname.clone()) {
            continue;
        }
        let Some(cd) = elab.classes.get(&cname) else {
            continue;
        };
        if let Some(m) = cd.methods.get(mname) {
            return match &m.kind {
                ClassMethodKind::Function(f)
                | ClassMethodKind::PureVirtual(f)
                | ClassMethodKind::Extern(f) => Some((f.return_type.clone(), cname)),
                ClassMethodKind::Task(_) => None,
            };
        }
        // Extends before implements: an inherited concrete method
        // (possibly covariant) wins over an interface prototype.
        queue.extend(cd.implements.iter().cloned());
        if let Some(ext) = &cd.extends {
            queue.push(ext.clone());
        }
    }
    None
}

/// Whether a handle of class `start` may legally select `member`.
/// Three-valued: `Unknown` whenever the member could arrive through a
/// base this pass cannot resolve (a type-parameter base such as UVM's
/// `uvm_reg_sequence #(type BASE) extends BASE`, a scoped name), so only
/// a definite `Absent` is ever rejected.
#[derive(PartialEq)]
enum MemberVerdict {
    Present,
    Absent,
    Unknown,
}

fn class_member_verdict(elab: &ElaboratedModule, start: &str, member: &str) -> MemberVerdict {
    let mut queue = vec![start.to_string()];
    let mut seen: HashSet<String> = HashSet::default();
    let mut unknown = false;
    while let Some(cname) = queue.pop() {
        if !seen.insert(cname.clone()) {
            continue;
        }
        let Some(cd) = elab.classes.get(&cname) else {
            // An unresolvable base may declare the member.
            unknown = true;
            continue;
        };
        if cd.properties.contains_key(member)
            || cd.methods.contains_key(member)
            || cd.static_methods.contains(member)
            || cd.static_properties.contains(member)
            || cd.constraints.contains_key(member)
            || cd.typedef_names.iter().any(|t| t == member)
            // §8.25: a class header parameter is selectable through a
            // handle; it deliberately has no `properties` entry.
            || cd.param_order.iter().any(|t| t == member)
            || cd.param_defaults.iter().any(|(t, _)| t == member)
            || elab
                .covergroups
                .contains_key(&format!("{}::{}", cname, member))
            // §6.19/§8.6: an enum literal declared in the class (typedef'd
            // or anonymous) is selectable through a handle; literals are
            // registered as `Class::LITERAL` parameters and under the
            // enum's `Class::enum_t` member list, not in `properties`.
            || elab.parameters.contains_key(&format!("{}::{}", cname, member))
            || elab.enum_members.iter().any(|(k, members)| {
                k.starts_with(&format!("{}::", cname))
                    && members.iter().any(|(n, _)| n == member)
            })
        {
            return MemberVerdict::Present;
        }
        // Extends before implements: an inherited concrete method
        // (possibly covariant) wins over an interface prototype.
        queue.extend(cd.implements.iter().cloned());
        if let Some(ext) = &cd.extends {
            queue.push(ext.clone());
        }
    }
    if unknown {
        MemberVerdict::Unknown
    } else {
        MemberVerdict::Absent
    }
}

/// True when `name` is a type parameter of class `start` or an ancestor:
/// its binding is the specialization's, not any global class or typedef
/// that happens to share the name.
fn is_type_param_name(elab: &ElaboratedModule, start: &str, name: &str) -> bool {
    let mut queue = vec![start.to_string()];
    let mut seen: HashSet<String> = HashSet::default();
    while let Some(cname) = queue.pop() {
        if !seen.insert(cname.clone()) {
            continue;
        }
        let Some(cd) = elab.classes.get(&cname) else {
            continue;
        };
        if cd.type_param_names.iter().any(|t| t == name) {
            return true;
        }
        // Extends before implements: an inherited concrete method
        // (possibly covariant) wins over an interface prototype.
        queue.extend(cd.implements.iter().cloned());
        if let Some(ext) = &cd.extends {
            queue.push(ext.clone());
        }
    }
    false
}

/// The DECLARED return type of a call's callee (§13.4), when it can be
/// pinned from elaboration-time information alone: a method of a
/// statically-known receiver class, a method of the enclosing class, or a
/// free function. The second element is the class declaring the callee,
/// when there is one. `None` leaves the call unchecked.
fn call_declared_return_type(
    func: &Expression,
    current_class: Option<&str>,
    locals: &HashMap<String, crate::ast::types::DataType>,
    elab: &ElaboratedModule,
) -> Option<(crate::ast::types::DataType, Option<String>)> {
    match &func.kind {
        ExprKind::Paren(inner) => call_declared_return_type(inner, current_class, locals, elab),
        ExprKind::MemberAccess(bx_member_access) => {
            let (base, member) = (&bx_member_access.expr, &bx_member_access.member);
            let base_cls = static_base_class(base, current_class, locals, elab)?;
            method_declared_return_type(elab, &base_cls, &member.name)
                .map(|(dt, decl)| (dt, Some(decl)))
        }
        ExprKind::Ident(h) if h.path.len() == 1 => {
            let name = &h.path[0].name.name;
            if let Some(cc) = current_class {
                if let Some((dt, decl)) = method_declared_return_type(elab, cc, name) {
                    return Some((dt, Some(decl)));
                }
            }
            elab.functions
                .get(name)
                .map(|f| (f.return_type.clone(), None))
        }
        ExprKind::Ident(h) if h.path.len() >= 2 => {
            let method = &h.path.last()?.name.name;
            // Walk the receiver segments to the class that owns the method:
            // the head names a variable, `this`/`super`, or a class (static
            // call); intermediate segments are class-typed properties.
            let mut cls = resolve_name_class(&h.path[0].name.name, current_class, locals, elab)
                .or_else(|| resolve_known_class(elab, &h.path[0].name.name))?;
            for seg in &h.path[1..h.path.len() - 1] {
                let cd = elab.classes.get(&cls)?;
                if is_collection_property(cd, &seg.name.name) {
                    return None;
                }
                let dt = cd.property_types.get(&seg.name.name)?;
                cls = declared_type_class(elab, dt, Some(&cls), current_class)?;
            }
            method_declared_return_type(elab, &cls, method).map(|(dt, decl)| (dt, Some(decl)))
        }
        _ => None,
    }
}

/// A class-local typedef target, searched up the extends/implements
/// chain (§8.14: an inherited typedef is a member of the derived class).
fn class_typedef_target(
    elab: &ElaboratedModule,
    start: &str,
    name: &str,
) -> Option<crate::ast::types::DataType> {
    let mut queue = vec![start.to_string()];
    let mut seen: HashSet<String> = HashSet::default();
    while let Some(cname) = queue.pop() {
        if !seen.insert(cname.clone()) {
            continue;
        }
        let cd = elab.classes.get(&cname)?;
        if let Some(dt) = cd.typedef_targets.get(name) {
            return Some(dt.clone());
        }
        // Extends before implements: an inherited concrete method
        // (possibly covariant) wins over an interface prototype.
        queue.extend(cd.implements.iter().cloned());
        if let Some(ext) = &cd.extends {
            queue.push(ext.clone());
        }
    }
    None
}

/// §8.14/§8.16/§6.13: a member selected on a CALL result resolves against
/// the callee's declared return type, not the returned object's dynamic
/// class. Reject the selections that type cannot support: any member of a
/// `void` result (void is nonexistent data, §6.13), a member of a scalar
/// result (scalars have no members), and a member the returned class
/// definitely does not declare (a subclass-only name needs a `$cast`,
/// §8.16). Conservative: type parameters, scoped or ambiguous names,
/// typedefs with unpacked dimensions, strings, enums and structs are
/// left unchecked, and an unresolvable base makes the verdict Unknown.
fn check_call_result_member(
    base: &Expression,
    member_name: &str,
    span: Span,
    elab: &ElaboratedModule,
    current_class: Option<&str>,
    locals: &HashMap<String, crate::ast::types::DataType>,
    err: &mut Option<String>,
) {
    if err.is_some() {
        return;
    }
    let mut inner = base;
    while let ExprKind::Paren(p) = &inner.kind {
        inner = p;
    }
    let ExprKind::Call(bx_call) = &inner.kind else {
        return;
    };
    let Some((mut dt, callee_class)) =
        call_declared_return_type(&bx_call.func, current_class, locals, elab)
    else {
        return;
    };
    let loc = span_location(elab, span)
        .map(|l| format!(" at {}", l))
        .unwrap_or_default();
    // Follow typedefs to the type they name (`typedef int word_t;`), a
    // class-local typedef of the callee's class first. A typedef with
    // unpacked dimensions names a collection (`typedef int q_t[$];`),
    // whose element type is all `typedef_types` stores — leave it alone.
    for _ in 0..8 {
        let crate::ast::types::DataType::TypeReference { name, .. } = &dt else {
            break;
        };
        if !name.scopes.is_empty() {
            break;
        }
        // A type parameter shadows a global typedef/class of the same
        // name, so this guard precedes every lookup below.
        let is_param = callee_class
            .as_deref()
            .is_some_and(|cc| is_type_param_name(elab, cc, &name.name.name))
            || current_class.is_some_and(|cc| is_type_param_name(elab, cc, &name.name.name));
        if is_param {
            return;
        }
        let tname = name.name.name.clone();
        // §8.14/§23.9: a class-local typedef shadows a global class or
        // typedef of the same name, so it is consulted first; only a
        // name no enclosing class typedefs can be the global class.
        let local_target = callee_class
            .as_deref()
            .and_then(|cc| class_typedef_target(elab, cc, &tname))
            .or_else(|| {
                current_class.and_then(|cc| class_typedef_target(elab, cc, &tname))
            });
        if local_target.is_none() && resolve_known_class(elab, &tname).is_some() {
            break;
        }
        if elab
            .typedef_unpacked_dims
            .get(&tname)
            .is_some_and(|d| !d.is_empty())
        {
            return;
        }
        match local_target.or_else(|| elab.typedef_types.get(&tname).cloned()) {
            Some(target) => dt = target,
            None => break,
        }
    }
    match &dt {
        crate::ast::types::DataType::Void(_) => {
            *err = Some(format!(
                "member '{}' selected on the void result of a call{} \
                 (IEEE 1800-2023 §6.13, §13.4.1)",
                member_name, loc
            ));
        }
        crate::ast::types::DataType::IntegerAtom { .. }
        | crate::ast::types::DataType::IntegerVector { .. }
        | crate::ast::types::DataType::Real { .. }
        | crate::ast::types::DataType::Implicit { .. } => {
            *err = Some(format!(
                "member '{}' selected on a scalar call result, which has no \
                 members{} (IEEE 1800-2023 §8.14)",
                member_name, loc
            ));
        }
        crate::ast::types::DataType::TypeReference { name, .. } => {
            // A scoped name (`pkg::cls`) resolves only as the full key;
            // anything else is ambiguous from here and stays unchecked.
            let cls = if name.scopes.is_empty() {
                // A type parameter of the callee's or the enclosing class
                // binds per specialization, whatever global name collides.
                let is_param = callee_class
                    .as_deref()
                    .is_some_and(|cc| is_type_param_name(elab, cc, &name.name.name))
                    || current_class
                        .is_some_and(|cc| is_type_param_name(elab, cc, &name.name.name));
                if is_param {
                    return;
                }
                resolve_known_class(elab, &name.name.name)
            } else {
                let key = name
                    .scopes
                    .iter()
                    .map(|s| s.name.name.as_str())
                    .chain(std::iter::once(name.name.name.as_str()))
                    .collect::<Vec<_>>()
                    .join("::");
                elab.classes.contains_key(&key).then_some(key)
            };
            let Some(cls) = cls else {
                return;
            };
            // Built-in methods every class object carries (§18.11, §18.13).
            if matches!(
                member_name,
                "pre_randomize"
                    | "post_randomize"
                    | "randomize"
                    | "rand_mode"
                    | "constraint_mode"
                    | "srandom"
                    | "get_randstate"
                    | "set_randstate"
            ) {
                return;
            }
            if class_member_verdict(elab, &cls, member_name) == MemberVerdict::Absent {
                *err = Some(format!(
                    "no member '{}' in class '{}', the declared return type \
                     of the receiver call{} (IEEE 1800-2023 §8.14, §8.16)",
                    member_name, cls, loc
                ));
            }
        }
        _ => {}
    }
}

/// Record one declared type in the body-flat locals map. One name
/// declared with two different types in sibling blocks is ambiguous:
/// mark it unknown rather than letting the last declaration type
/// every use.
fn insert_declared_type(
    out: &mut HashMap<String, crate::ast::types::DataType>,
    name: &str,
    entry: crate::ast::types::DataType,
) {
    match out.get(name) {
        Some(prev) if type_identity(prev) != type_identity(&entry) => {
            out.insert(
                name.to_string(),
                crate::ast::types::DataType::Implicit {
                    signing: None,
                    dimensions: Vec::new(),
                    span: crate::ast::Span::dummy(),
                },
            );
        }
        _ => {
            out.insert(name.to_string(), entry);
        }
    }
}

/// Collect the declared `DataType` of every variable declared in a statement
/// subtree (a method body or a module block). Local class-typed variables are
/// how a method names an instance of another class; knowing their declared
/// type is what lets the member-visibility pass resolve `other.local_member`.
pub(super) fn collect_stmt_declared_types(
    stmt: &Statement,
    out: &mut HashMap<String, crate::ast::types::DataType>,
) {
    for_each_declaration(stmt, &mut |name, dt| {
        if let Some(dt) = dt {
            insert_declared_type(out, name, dt);
        }
    });
}

/// Call `each` with the name and the type of each variable declared in a
/// statement subtree, in source order; the type of an index of a `foreach`
/// loop, an `int` (§12.7.3), is `None`.
pub(super) fn for_each_declaration(
    stmt: &Statement,
    each: &mut dyn FnMut(&str, Option<crate::ast::types::DataType>),
) {
    match &stmt.kind {
        StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
            for s in stmts {
                for_each_declaration(s, each);
            }
        }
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
            let dt = data_type.clone();
            for d in declarators {
                // A collection declarator (`fifo q[$];`) is not a handle
                // of the element class; record it as an unresolvable type
                // so receiver resolution stays unknown instead of
                // treating `q.pop_front()` as a fifo method call.
                let entry = if d.dimensions.is_empty() {
                    dt.clone()
                } else {
                    crate::ast::types::DataType::Implicit {
                        signing: None,
                        dimensions: Vec::new(),
                        span: crate::ast::Span::dummy(),
                    }
                };
                each(&d.name.name, Some(entry));
            }
        }
        StatementKind::If {
            then_stmt,
            else_stmt,
            ..
        } => {
            for_each_declaration(then_stmt, each);
            if let Some(e) = else_stmt {
                for_each_declaration(e, each);
            }
        }
        StatementKind::Case { items, .. } => {
            for it in items {
                for_each_declaration(&it.stmt, each);
            }
        }
        StatementKind::For { init, body, .. } => {
            // §12.7.1: a for-loop init declaration is scoped to the loop;
            // record its type so the loop variable is not typed by an
            // outer name it shadows.
            for i in init {
                if let crate::ast::stmt::ForInit::VarDecl {
                    data_type, name, ..
                } = i
                {
                    each(&name.name, Some(data_type.clone()));
                }
            }
            for_each_declaration(body, each);
        }
        StatementKind::Foreach { vars, body, .. } => {
            for v in vars.iter().flatten() {
                each(&v.name, None);
            }
            for_each_declaration(body, each)
        }
        StatementKind::While { body, .. }
        | StatementKind::DoWhile { body, .. }
        | StatementKind::Repeat { body, .. }
        | StatementKind::Forever { body }
        | StatementKind::ForeverTail { body }
        | StatementKind::RsAction { body } => for_each_declaration(body, each),
        StatementKind::TimingControl { stmt, .. } | StatementKind::Wait { stmt, .. } => {
            for_each_declaration(stmt, each)
        }
        StatementKind::RandCase { items } => {
            for (_, s) in items {
                for_each_declaration(s, each);
            }
        }
        StatementKind::WaitOrder { pass, fail, .. } => {
            if let Some(p) = pass {
                for_each_declaration(p, each);
            }
            if let Some(f) = fail {
                for_each_declaration(f, each);
            }
        }
        // §16.3: an immediate assertion's pass and fail statements may
        // declare block-locals, as `collect_stmt_declared_names` collects;
        // without their types a member access through one escaped the
        // §8.18 visibility check.
        StatementKind::Assertion(a) => {
            if let Some(s) = &a.action {
                for_each_declaration(s, each);
            }
            if let Some(s) = &a.else_action {
                for_each_declaration(s, each);
            }
        }
        _ => {}
    }
}

fn collect_stmt_loop_vars(stmt: &Statement, out: &mut HashSet<String>) {
    match &stmt.kind {
        StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
            for s in stmts {
                collect_stmt_loop_vars(s, out);
            }
        }
        StatementKind::If {
            then_stmt,
            else_stmt,
            ..
        } => {
            collect_stmt_loop_vars(then_stmt, out);
            if let Some(e) = else_stmt {
                collect_stmt_loop_vars(e, out);
            }
        }
        StatementKind::Case { items, .. } => {
            for it in items {
                collect_stmt_loop_vars(&it.stmt, out);
            }
        }
        StatementKind::For { init, body, .. } => {
            for i in init {
                if let crate::ast::stmt::ForInit::VarDecl { name, .. } = i {
                    out.insert(name.name.clone());
                }
            }
            collect_stmt_loop_vars(body, out);
        }
        StatementKind::Foreach { vars, body, .. } => {
            for v in vars.iter().flatten() {
                out.insert(v.name.clone());
            }
            collect_stmt_loop_vars(body, out);
        }
        StatementKind::While { body, .. }
        | StatementKind::DoWhile { body, .. }
        | StatementKind::Repeat { body, .. }
        | StatementKind::Forever { body }
        | StatementKind::ForeverTail { body }
        | StatementKind::RsAction { body } => collect_stmt_loop_vars(body, out),
        StatementKind::TimingControl { stmt, .. } | StatementKind::Wait { stmt, .. } => {
            collect_stmt_loop_vars(stmt, out);
        }
        StatementKind::RandCase { items } => {
            for (_, s) in items {
                collect_stmt_loop_vars(s, out);
            }
        }
        StatementKind::WaitOrder { pass, fail, .. } => {
            if let Some(p) = pass {
                collect_stmt_loop_vars(p, out);
            }
            if let Some(f) = fail {
                collect_stmt_loop_vars(f, out);
            }
        }
        StatementKind::Assertion(a) => {
            if let Some(s) = &a.action {
                collect_stmt_loop_vars(s, out);
            }
            if let Some(s) = &a.else_action {
                collect_stmt_loop_vars(s, out);
            }
        }
        _ => {}
    }
}

/// The methods of all classes, each once.
fn class_methods(
    elab: &ElaboratedModule,
) -> impl Iterator<Item = (&crate::elaborate::ElaboratedClass, &crate::ast::decl::ClassMethod)> {
    elab.classes.values().flat_map(|cd| cd.methods.values().map(move |m| (&**cd, m)))
}

/// Whether the body of `m` was written outside its class (§8.24).
fn is_out_of_block(m: &crate::ast::decl::ClassMethod) -> bool {
    match &m.kind {
        ClassMethodKind::Function(f) => f.name.has_scope(),
        ClassMethodKind::Task(t) => t.name.has_scope(),
        _ => false,
    }
}

/// §8.18, §8.24: the bodies written outside their class, which are in the class
/// only once they are linked.
pub fn validate_out_of_block_visibility(elab: &ElaboratedModule) -> Result<(), String> {
    class_methods(elab)
        .filter(|(_, m)| is_out_of_block(m))
        .try_for_each(|(cd, m)| check_method_visibility(cd, m, elab))
}

fn check_method_visibility(
    cd: &crate::elaborate::ElaboratedClass,
    m: &crate::ast::decl::ClassMethod,
    elab: &ElaboratedModule,
) -> Result<(), String> {
    let (ports, items, in_ctor) = match &m.kind {
        ClassMethodKind::Function(f) => (&f.ports, &f.items, f.name.name.name == "new"),
        ClassMethodKind::Task(t) => (&t.ports, &t.items, false),
        _ => return Ok(()),
    };
    let mut locals = HashMap::default();
    let mut loop_vars = HashSet::default();
    for p in ports {
        declare(&mut locals, &p.name.name, &p.data_type, &p.dimensions);
    }
    for s in items {
        collect_stmt_loop_vars(s, &mut loop_vars);
    }
    items.iter().try_for_each(|s| {
        walk_stmt_member_visibility_inner(s, elab, Some(&cd.name), in_ctor, &mut locals, &loop_vars)
    })?;
    if in_ctor {
        check_ctor_const_assigned_once(cd, items, &locals, elab)?;
    }
    Ok(())
}

/// Enter a variable into `locals`. A collection is no handle of its elements'
/// class; `name[]` has the type of an element.
fn declare(
    locals: &mut HashMap<String, crate::ast::types::DataType>,
    name: &str,
    dt: &crate::ast::types::DataType,
    dimensions: &[UnpackedDimension],
) {
    let element = format!("{name}[]");
    match dimensions {
        [] => {
            locals.insert(name.to_string(), dt.clone());
            locals.remove(&element);
        }
        [_] => {
            locals.insert(name.to_string(), implicit_type());
            locals.insert(element, dt.clone());
        }
        _ => {
            locals.insert(name.to_string(), implicit_type());
            locals.remove(&element);
        }
    }
}

/// The compiler-time member-visibility pass. Rejects `local`/`protected` member
/// access from outside the declaring class, exactly where the reference
/// simulators report `Illegal access to local/protected member`.
pub(super) fn validate_member_visibility(elab: &ElaboratedModule) -> Result<(), String> {
    let mut first: Option<String> = None;
    let mut record = |e: Result<(), String>| {
        if first.is_none() {
            if let Err(msg) = e {
                first = Some(msg);
            }
        }
    };

    // --- class method bodies (access_scope = the owning class) ---
    for (cd, m) in class_methods(elab) {
        if !is_out_of_block(m) {
            record(check_method_visibility(cd, m, elab));
        }
    }

    // --- constraints and initial values of a class ---
    let no_locals = HashMap::default();
    for cd in elab.classes.values() {
        let mut names = HashSet::default();
        let mut exprs: Vec<&Expression> = cd.property_inits.values().collect();
        for c in cd.constraints.values() {
            for i in &c.items {
                for_each_constraint_expr(i, &mut |e| exprs.push(e), &mut |v| {
                    names.insert(v.name.clone());
                });
            }
        }
        for e in &exprs {
            collect_own_names(e, &mut names);
        }
        for e in exprs {
            record(check_assign_member_visibility(e, elab, Some(&cd.name), &no_locals, &names));
        }
    }

    // --- module-level procedural, subroutine, and continuous-assign bodies (scope: None) ---
    // Module scope can never sit inside a class or a subclass, so any
    // `local`/`protected` access found here is illegal. `locals` is empty
    // for CROSS-block resolution; each block's own local declarations are
    // collected so class-typed block vars (the `t.events` case) resolve.
    let mod_scope: Option<&str> = None;
    let empty_loop_vars: HashSet<String> = HashSet::default();
    for f in elab.functions.values() {
        let mut locals = HashMap::default();
        let mut loop_vars = HashSet::default();
        for p in &f.ports {
            declare(&mut locals, &p.name.name, &p.data_type, &p.dimensions);
        }
        for s in &f.items {
            collect_stmt_loop_vars(s, &mut loop_vars);
        }
        for s in &f.items {
            record(walk_stmt_member_visibility_inner(
                s,
                elab,
                mod_scope,
                false,
                &mut locals,
                &loop_vars,
            ));
        }
    }
    for t in elab.tasks.values() {
        let mut locals = HashMap::default();
        let mut loop_vars = HashSet::default();
        for p in &t.ports {
            declare(&mut locals, &p.name.name, &p.data_type, &p.dimensions);
        }
        for s in &t.items {
            collect_stmt_loop_vars(s, &mut loop_vars);
        }
        for s in &t.items {
            record(walk_stmt_member_visibility_inner(
                s,
                elab,
                mod_scope,
                false,
                &mut locals,
                &loop_vars,
            ));
        }
    }
    // `final` blocks (§9.2.3) are procedures outside every class too.
    for ib in elab
        .initial_blocks
        .iter()
        .chain(&elab.program_initial_blocks)
        .chain(&elab.final_blocks)
    {
        let mut locals: HashMap<String, crate::ast::types::DataType> = HashMap::default();
        let mut loop_vars = HashSet::default();
        collect_stmt_loop_vars(&ib.stmt, &mut loop_vars);
        record(walk_stmt_member_visibility_inner(
            &ib.stmt,
            elab,
            mod_scope,
            false,
            &mut locals,
            &loop_vars,
        ));
    }
    for ab in &elab.always_blocks {
        let mut locals: HashMap<String, crate::ast::types::DataType> = HashMap::default();
        let mut loop_vars = HashSet::default();
        collect_stmt_loop_vars(&ab.stmt, &mut loop_vars);
        record(walk_stmt_member_visibility_inner(
            &ab.stmt,
            elab,
            mod_scope,
            false,
            &mut locals,
            &loop_vars,
        ));
    }
    let empty_locals: HashMap<String, crate::ast::types::DataType> = HashMap::default();
    for ca in &elab.continuous_assigns {
        let Some(f) = ca.as_full() else {
            continue;
        };
        record(check_assign_member_visibility(
            &f.lhs,
            elab,
            mod_scope,
            &empty_locals,
            &empty_loop_vars,
        ));
        record(check_assign_member_visibility(
            &f.rhs,
            elab,
            mod_scope,
            &empty_locals,
            &empty_loop_vars,
        ));
    }
    let mut instances = InstanceNames::default();
    for p in &elab.pending_initial {
        let mut locals = instances.names(elab, &p.ctx);
        let mut loop_vars = HashSet::default();
        collect_stmt_loop_vars(&p.source, &mut loop_vars);
        record(walk_stmt_member_visibility_inner(
            &p.source,
            elab,
            mod_scope,
            false,
            &mut locals,
            &loop_vars,
        ));
    }
    for p in &elab.pending_always {
        let mut locals = instances.names(elab, &p.ctx);
        let mut loop_vars = HashSet::default();
        collect_stmt_loop_vars(&p.source, &mut loop_vars);
        record(walk_stmt_member_visibility_inner(
            &p.source,
            elab,
            mod_scope,
            false,
            &mut locals,
            &loop_vars,
        ));
    }
    for p in &elab.pending_cont_assign {
        let locals = instances.names(elab, &p.ctx);
        record(check_assign_member_visibility(
            &p.source_lhs(),
            elab,
            mod_scope,
            &locals,
            &empty_loop_vars,
        ));
        record(check_assign_member_visibility(
            &p.rhs_source,
            elab,
            mod_scope,
            &locals,
            &empty_loop_vars,
        ));
    }

    if let Some(msg) = first {
        return Err(msg);
    }
    Ok(())
}

/// The names that an instance declares, for the bodies that are not renamed for
/// it yet: `c` in instance `u` is the signal `u.c`, not a `c` of the top.
#[derive(Default)]
struct InstanceNames {
    /// The instance asked for last; its processes follow each other.
    last: Option<(*const RewriteCtx, HashMap<String, crate::ast::types::DataType>)>,
    /// Whether a class has a member that is not public.
    hidden: Option<bool>,
}

impl InstanceNames {
    fn names(
        &mut self,
        elab: &ElaboratedModule,
        ctx: &std::rc::Rc<RewriteCtx>,
    ) -> HashMap<String, crate::ast::types::DataType> {
        use crate::ast::decl::ClassQualifier;
        let hidden = *self.hidden.get_or_insert_with(|| {
            elab.classes.values().any(|cd| {
                !cd.local_properties.is_empty()
                    || !cd.protected_properties.is_empty()
                    || cd.methods.values().any(|m| {
                        m.qualifiers.iter().any(|q| {
                            matches!(q, ClassQualifier::Local | ClassQualifier::Protected)
                        })
                    })
            })
        });
        if !hidden {
            return HashMap::default();
        }
        let id = std::rc::Rc::as_ptr(ctx);
        if let Some((last, names)) = &self.last
            && *last == id
        {
            return names.clone();
        }
        let mut names = HashMap::default();
        for n in ctx.local_names.iter().chain(ctx.port_map.keys()) {
            let full = format!("{}{n}", ctx.prefix);
            let class = resolve_name_class(&full, None, &names, elab);
            let element = static_element_class(&make_ident_expr(&full), None, &names, elab);
            names.insert(n.clone(), class.map_or_else(implicit_type, |c| class_type(&c)));
            if let Some(c) = element {
                names.insert(format!("{n}[]"), class_type(&c));
            }
        }
        self.last = Some((id, names.clone()));
        names
    }
}

/// A reference to the class `name`.
fn class_type(name: &str) -> crate::ast::types::DataType {
    crate::ast::types::DataType::TypeReference {
        name: Box::new(crate::ast::types::TypeName {
            scopes: Vec::new(),
            name: crate::ast::Identifier {
                name: name.into(),
                span: crate::ast::Span::dummy(),
            },
            span: crate::ast::Span::dummy(),
            bound: Default::default(),
        }),
        dimensions: Vec::new(),
        type_args: Vec::new(),
        span: crate::ast::Span::dummy(),
    }
}

/// Walk a continuous-assign side expression for illegal member accesses.
fn check_assign_member_visibility(
    expr: &crate::ast::expr::Expression,
    elab: &ElaboratedModule,
    access_scope: Option<&str>,
    locals: &HashMap<String, crate::ast::types::DataType>,
    loop_vars: &HashSet<String>,
) -> Result<(), String> {
    let mut err: Option<String> = None;
    for_each_sub_expr(expr, &mut |x| {
        check_expr_member_access(
            x,
            elab,
            access_scope,
            false,
            locals,
            loop_vars,
            &mut err,
        );
    });
    match err {
        Some(m) => Err(m),
        None => Ok(()),
    }
}

/// Check constructor visibility for bare `new` / `new(...)` RHS assigned to `target_cls`.
fn check_bare_new_rhs(
    target_cls: Option<String>,
    rvalue: &Expression,
    elab: &ElaboratedModule,
    access_scope: Option<&str>,
    err: &mut Option<String>,
) {
    if err.is_some() {
        return;
    }
    let is_bare_new = match &rvalue.kind {
        ExprKind::Ident(bx_ident1) => { let h = &**bx_ident1;
            h.path.len() == 1 && h.root.is_none() && h.path[0].name.name == "new"
        }
        ExprKind::Call(bx_call) => { let func = &bx_call.func; matches!(
            &func.kind,
            ExprKind::Ident(h) if h.path.len() == 1 && h.root.is_none() && h.path[0].name.name == "new"
        ) },
        _ => false,
    };
    if is_bare_new {
        if let Err(m) =
            check_member_visibility(elab, target_cls, "new", access_scope, rvalue.span)
        {
            *err = Some(m);
        }
    }
}

/// The variables one assignment target writes: each operand of a
/// concatenation or streaming concatenation (§11.4.12, §11.4.14), and, with
/// `parts`, the variable a bit, part or element select belongs to.
fn written_variables<'a>(lvalue: &'a Expression, parts: bool, out: &mut Vec<&'a Expression>) {
    match &lvalue.kind {
        ExprKind::Paren(inner) => written_variables(inner, parts, out),
        ExprKind::Concatenation(items) => {
            for e in items {
                written_variables(e, parts, out);
            }
        }
        ExprKind::StreamOp(s) => {
            for e in &s.exprs {
                written_variables(e, parts, out);
            }
        }
        ExprKind::Index { expr, .. } if parts => written_variables(expr, parts, out),
        ExprKind::RangeSelect(r) if parts => written_variables(&r.expr, parts, out),
        _ => out.push(lvalue),
    }
}

/// Reject writes to `const` class properties except single-assignment initialization
/// of an instance constant inside its declaring class constructor (§8.19). A
/// write to a part of the constant, or to it as an operand of a concatenation,
/// is a write to it.
fn check_const_write(
    lvalue: &Expression,
    elab: &ElaboratedModule,
    access_scope: Option<&str>,
    in_ctor: bool,
    locals: &HashMap<String, crate::ast::types::DataType>,
    err: &mut Option<String>,
) {
    let mut written = Vec::new();
    written_variables(lvalue, true, &mut written);
    for v in written {
        check_const_variable_write(v, elab, access_scope, in_ctor, locals, err);
    }
}

fn check_const_variable_write(
    lvalue: &Expression,
    elab: &ElaboratedModule,
    access_scope: Option<&str>,
    in_ctor: bool,
    locals: &HashMap<String, crate::ast::types::DataType>,
    err: &mut Option<String>,
) {
    if err.is_some() {
        return;
    }
    let resolved: Option<(String, String, bool)> = match &lvalue.kind {
        ExprKind::Ident(bx_ident2)
            if (&**bx_ident2).path.len() == 1 && (&**bx_ident2).root.is_none() =>
        { let h = &**bx_ident2;
            let name = &h.path[0].name.name;
            if let Some(cc) = access_scope {
                if !locals.contains_key(name) {
                    Some((cc.to_string(), name.clone(), true))
                } else {
                    None
                }
            } else {
                None
            }
        }
        ExprKind::MemberAccess(bx_member_access1) => {let (base, member) = (&bx_member_access1.expr, &bx_member_access1.member);
            static_base_class(base, access_scope, locals, elab).map(|bc| {
                let is_this = matches!(base.kind, ExprKind::This)
                    || matches!(
                        &base.kind,
                        ExprKind::Ident(h)
                            if h.path.len() == 1
                                && h.root.is_none()
                                && h.path[0].name.name == "this"
                    );
                (bc, member.name.clone(), is_this)
            })
        }
        ExprKind::Ident(bx_ident3)
            if (&**bx_ident3).path.len() >= 2
                && (&**bx_ident3).root.is_none() =>
        { let h = &**bx_ident3;
            let mut obj_class =
                resolve_name_class(&h.path[0].name.name, access_scope, locals, elab)
                    .or_else(|| resolve_known_class(elab, &h.path[0].name.name));
            for i in 1..(h.path.len() - 1) {
                let member = &h.path[i].name.name;
                obj_class = obj_class.and_then(|oc| {
                    let nested = format!("{}::{}", oc, member);
                    if elab.classes.contains_key(&nested) {
                        return Some(nested);
                    }
                    elab.classes
                        .get(&oc)
                        .filter(|cd| !is_collection_property(cd, member))
                        .and_then(|cd| cd.property_types.get(member))
                        .and_then(|dt| declared_type_class(elab, dt, Some(&oc), access_scope))
                });
                if obj_class.is_none() {
                    break;
                }
            }
            let prop = h.path.last().unwrap().name.name.clone();
            let is_this = h.path.len() == 2 && h.path[0].name.name == "this";
            obj_class.map(|oc| (oc, prop, is_this))
        }
        _ => None,
    };

    let Some((owner_class, prop_name, is_this_or_bare)) = resolved else {
        return;
    };
    let Some(declaring) = member_declaring_class(elab, &owner_class, &prop_name) else {
        return;
    };
    let Some(cd) = elab.classes.get(&declaring) else {
        return;
    };
    if !cd.properties.get(&prop_name).is_some_and(|s| s.is_const) {
        return;
    }

    let allowed = in_ctor
        && access_scope == Some(declaring.as_str())
        && is_this_or_bare
        && cd.property_types.contains_key(&prop_name)
        && !cd.static_properties.contains(&prop_name)
        && !cd.property_inits.contains_key(&prop_name);
    if !allowed {
        let loc = span_location(elab, lvalue.span)
            .map(|l| format!(" at {}", l))
            .unwrap_or_default();
        *err = Some(format!(
            "Cannot assign to const property '{}::{}'{} (IEEE 1800-2023 §8.19)",
            declaring, prop_name, loc
        ));
    }
}

/// Inspect ONE statement for constructor visibility and `const` write
/// targets; the scoped walk drives recursion with lexically correct
/// locals, so this does not descend into child statements.
/// §8.19: an instance constant (a `const` property with no initial value)
/// "can only be assigned once in the corresponding class constructor".
/// Counts the writes the constructor body always runs: its straight-line
/// statements, through nested `begin`-`end` blocks but not into branches,
/// loops or forks, so one write in each arm of an `if` is one assignment.
/// A second such write is an error. `check_const_write` covers every other
/// illegal write.
fn check_ctor_const_assigned_once(
    cd: &ElaboratedClass,
    items: &[Statement],
    locals: &HashMap<String, crate::ast::types::DataType>,
    elab: &ElaboratedModule,
) -> Result<(), String> {
    fn writes<'a>(stmt: &'a Statement, out: &mut Vec<&'a Expression>) {
        match &stmt.kind {
            StatementKind::SeqBlock { stmts, .. } => {
                for s in stmts {
                    writes(s, out);
                }
            }
            StatementKind::BlockingAssign { lvalue, .. }
            | StatementKind::NonblockingAssign { lvalue, .. } => {
                written_variables(lvalue, false, out);
            }
            StatementKind::Expr(e) => match &e.kind {
                ExprKind::AssignExpr { lvalue, .. } => written_variables(lvalue, false, out),
                ExprKind::Unary {
                    op: UnaryOp::PreIncr | UnaryOp::PreDecr | UnaryOp::PostIncr | UnaryOp::PostDecr,
                    operand,
                } => out.push(operand),
                _ => {}
            },
            _ => {}
        }
    }
    // `i` (not a local of the constructor) or `this.i`.
    let target = |lv: &Expression| -> Option<String> {
        match &lv.kind {
            ExprKind::Ident(h) if h.root.is_none() && h.path.iter().all(|s| s.selects.is_empty()) => {
                match h.path.as_slice() {
                    [one] if !locals.contains_key(&one.name.name) => Some(one.name.name.clone()),
                    [this, one] if this.name.name == "this" => Some(one.name.name.clone()),
                    _ => None,
                }
            }
            ExprKind::MemberAccess(ma) if matches!(ma.expr.kind, ExprKind::This) => {
                Some(ma.member.name.clone())
            }
            _ => None,
        }
    };
    let mut lvalues = Vec::new();
    for s in items {
        writes(s, &mut lvalues);
    }
    let mut seen: HashSet<String> = HashSet::default();
    for lv in lvalues {
        let Some(name) = target(lv) else { continue };
        let instance_const = cd.properties.get(&name).is_some_and(|p| p.is_const)
            && cd.property_types.contains_key(&name)
            && !cd.static_properties.contains(&name)
            && !cd.property_inits.contains_key(&name);
        if instance_const && !seen.insert(name.clone()) {
            let loc = span_location(elab, lv.span).map(|l| format!(" at {}", l)).unwrap_or_default();
            return Err(format!(
                "Cannot assign to const property '{}::{}'{}: it is already assigned in the \
                 constructor (IEEE 1800-2023 §8.19)",
                cd.name, name, loc
            ));
        }
    }
    Ok(())
}

/// Recursively inspect statements for constructor visibility and `const` write targets.
fn check_stmt_ctors_and_consts(
    stmt: &Statement,
    elab: &ElaboratedModule,
    access_scope: Option<&str>,
    in_ctor: bool,
    locals: &HashMap<String, crate::ast::types::DataType>,
    err: &mut Option<String>,
) {
    if err.is_some() {
        return;
    }
    match &stmt.kind {
        StatementKind::BlockingAssign { lvalue, rvalue }
        | StatementKind::NonblockingAssign { lvalue, rvalue, .. } => {
            check_const_write(lvalue, elab, access_scope, in_ctor, locals, err);
            if err.is_none() {
                let target_cls = static_base_class(lvalue, access_scope, locals, elab);
                check_bare_new_rhs(target_cls, rvalue, elab, access_scope, err);
            }
        }
        StatementKind::VarDecl {
            data_type,
            declarators,
            ..
        } => {
            let target_cls =
                get_type_name(data_type).and_then(|tn| resolve_known_class(elab, &tn));
            for d in declarators {
                if let Some(init) = &d.init {
                    check_bare_new_rhs(target_cls.clone(), init, elab, access_scope, err);
                }
            }
        }
        StatementKind::For { init, .. } => {
            for i in init {
                if let crate::ast::stmt::ForInit::Assign { lvalue, rvalue } = i {
                    check_const_write(lvalue, elab, access_scope, in_ctor, locals, err);
                    if err.is_none() {
                        let target_cls = static_base_class(lvalue, access_scope, locals, elab);
                        check_bare_new_rhs(target_cls, rvalue, elab, access_scope, err);
                    }
                }
            }
        }
        _ => {}
    }
}

/// The sub-expression walk for `validate_member_visibility`, with real
/// lexical scoping: `locals` holds the declarations in scope at `stmt`
/// (formals plus enclosing blocks), a block's declarations are added as
/// they appear and dropped at block end, and a for-init declaration is
/// scoped to its loop. A use is therefore typed by the innermost
/// declaration that lexically encloses it (§12.7.1, §23.9) — never by a
/// sibling block's declaration or an outer name the use shadows.
fn walk_stmt_member_visibility_inner(
    stmt: &Statement,
    elab: &ElaboratedModule,
    access_scope: Option<&str>,
    in_ctor: bool,
    locals: &mut HashMap<String, crate::ast::types::DataType>,
    loop_vars: &HashSet<String>,
) -> Result<(), String> {
    fn implicit() -> crate::ast::types::DataType {
        crate::ast::types::DataType::Implicit {
            signing: None,
            dimensions: Vec::new(),
            span: crate::ast::Span::dummy(),
        }
    }
    fn check_own_exprs(
        stmt: &Statement,
        elab: &ElaboratedModule,
        access_scope: Option<&str>,
        in_ctor: bool,
        locals: &HashMap<String, crate::ast::types::DataType>,
        loop_vars: &HashSet<String>,
        err: &mut Option<String>,
    ) -> Vec<Statement> {
        check_stmt_ctors_and_consts(stmt, elab, access_scope, in_ctor, locals, err);
        let mut children: Vec<Statement> = Vec::new();
        if err.is_none() {
            super::walkers::for_each_stmt_expr_with_children(
                stmt,
                &mut |e| {
                    let mut own = loop_vars.clone();
                    collect_own_names(e, &mut own);
                    let loop_vars = &own;
                    for_each_sub_expr(e, &mut |x| {
                        if err.is_none() {
                            check_expr_member_access(
                                x,
                                elab,
                                access_scope,
                                in_ctor,
                                locals,
                                loop_vars,
                                err,
                            );
                        }
                    });
                },
                &mut |child, _f| children.push(child.clone()),
            );
        }
        children
    }
    fn walk_scoped(
        stmt: &Statement,
        elab: &ElaboratedModule,
        access_scope: Option<&str>,
        in_ctor: bool,
        locals: &mut HashMap<String, crate::ast::types::DataType>,
        loop_vars: &HashSet<String>,
        err: &mut Option<String>,
    ) {
        if err.is_some() {
            return;
        }
        match &stmt.kind {
            StatementKind::SeqBlock { stmts, .. }
            | StatementKind::ParBlock { stmts, .. } => {
                let mut scoped = locals.clone();
                for s in stmts {
                    walk_scoped(s, elab, access_scope, in_ctor, &mut scoped, loop_vars, err);
                    if err.is_some() {
                        return;
                    }
                }
            }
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
                for d in declarators {
                    declare(locals, &d.name.name, data_type, &d.dimensions);
                }
                let children =
                    check_own_exprs(stmt, elab, access_scope, in_ctor, locals, loop_vars, err);
                for c in &children {
                    walk_scoped(c, elab, access_scope, in_ctor, locals, loop_vars, err);
                }
            }
            StatementKind::For { init, body, .. } => {
                let mut scoped = locals.clone();
                for i in init {
                    if let crate::ast::stmt::ForInit::VarDecl {
                        data_type, name, ..
                    } = i
                    {
                        scoped.insert(name.name.clone(), data_type.clone());
                    }
                }
                let children = check_own_exprs(
                    stmt,
                    elab,
                    access_scope,
                    in_ctor,
                    &scoped,
                    loop_vars,
                    err,
                );
                for c in &children {
                    let _ = body;
                    walk_scoped(c, elab, access_scope, in_ctor, &mut scoped, loop_vars, err);
                }
            }
            StatementKind::Foreach { vars, .. } => {
                let mut scoped = locals.clone();
                for v in vars.iter().flatten() {
                    scoped.insert(v.name.clone(), implicit());
                }
                let children = check_own_exprs(
                    stmt,
                    elab,
                    access_scope,
                    in_ctor,
                    &scoped,
                    loop_vars,
                    err,
                );
                for c in &children {
                    walk_scoped(c, elab, access_scope, in_ctor, &mut scoped, loop_vars, err);
                }
            }
            _ => {
                let children =
                    check_own_exprs(stmt, elab, access_scope, in_ctor, locals, loop_vars, err);
                for c in &children {
                    walk_scoped(c, elab, access_scope, in_ctor, locals, loop_vars, err);
                }
            }
        }
    }
    let mut err: Option<String> = None;
    walk_scoped(stmt, elab, access_scope, in_ctor, locals, loop_vars, &mut err);
    match err {
        Some(m) => Err(m),
        None => Ok(()),
    }
}

/// Reject unqualified bare identifier references inside a nested class method
/// when they resolve to a non-static property or method of an enclosing class
/// (§8.23).
fn check_nested_outer_nonstatic_access(
    name: &str,
    span: Span,
    elab: &ElaboratedModule,
    access_scope: Option<&str>,
    locals: &HashMap<String, crate::ast::types::DataType>,
    loop_vars: &HashSet<String>,
    err: &mut Option<String>,
) {
    if err.is_some() {
        return;
    }
    let Some(cc) = access_scope else {
        return;
    };
    if matches!(name, "this" | "super" | "new" | "null" | "local")
        || locals.contains_key(name)
        || loop_vars.contains(name)
    {
        return;
    }
    let Some(inner_cd) = elab.classes.get(cc) else {
        return;
    };
    let first_outer = inner_cd
        .enclosing
        .clone()
        .or_else(|| cc.rsplit_once("::").map(|(p, _)| p.to_string()));
    if first_outer.is_none() {
        return;
    }
    if inner_cd.properties.contains_key(name)
        || inner_cd.typedef_names.iter().any(|t| t == name)
        || member_declaring_class(elab, cc, name).is_some()
    {
        return;
    }
    let mut cur = first_outer;
    let mut guard = 0;
    while let Some(outer) = cur {
        guard += 1;
        if guard > 32 {
            break;
        }
        if let Some(decl_cls) = member_declaring_class(elab, &outer, name) {
            if let Some(outer_cd) = elab.classes.get(&decl_cls) {
                let nonstatic_prop = outer_cd.property_types.contains_key(name)
                    && !outer_cd.static_properties.contains(name);
                let nonstatic_meth = name != "new"
                    && outer_cd.methods.contains_key(name)
                    && !outer_cd.static_methods.contains(name);
                if nonstatic_prop || nonstatic_meth {
                    let loc = span_location(elab, span)
                        .map(|l| format!(" at {}", l))
                        .unwrap_or_default();
                    *err = Some(format!(
                        "Illegal unqualified reference to non-static member '{}' of enclosing class '{}' from nested class '{}'{} (IEEE 1800-2023 §8.23)",
                        name, outer, cc, loc
                    ));
                    return;
                }
            }
        }
        cur = elab
            .classes
            .get(&outer)
            .and_then(|cd| cd.enclosing.clone())
            .or_else(|| outer.rsplit_once("::").map(|(p, _)| p.to_string()));
    }
}

/// Inspect one expression for any member access (an explicit
/// `MemberAccess` node OR a hierarchical `Ident` like `a.b.c`) and reject
/// illegal `local`/`protected` accesses on ANY segment of its chain, as well
/// as inline `const` mutations and unqualified outer non-static references
/// from nested classes. Errors are written into `err` (first wins).
fn check_expr_member_access(
    x: &Expression,
    elab: &ElaboratedModule,
    access_scope: Option<&str>,
    in_ctor: bool,
    locals: &HashMap<String, crate::ast::types::DataType>,
    loop_vars: &HashSet<String>,
    err: &mut Option<String>,
) {
    use crate::ast::expr::UnaryOp;
    match &x.kind {
        ExprKind::MemberAccess(bx_member_access2) => {let (base, member) = (&bx_member_access2.expr, &bx_member_access2.member);
            check_call_result_member(
                base,
                &member.name,
                x.span,
                elab,
                access_scope,
                locals,
                err,
            );
            if err.is_none() {
                let bc = static_base_class(base, access_scope, locals, elab);
                if let Err(m) =
                    check_member_visibility(elab, bc, &member.name, access_scope, x.span)
                {
                    *err = Some(m);
                }
            }
        }
        ExprKind::Ident(bx_ident4) if (&**bx_ident4).path.len() == 1 && (&**bx_ident4).root.is_none() => { let h = &**bx_ident4;
            let name = &h.path[0].name.name;
            check_nested_outer_nonstatic_access(
                name,
                x.span,
                elab,
                access_scope,
                locals,
                loop_vars,
                err,
            );
            check_name_alone(name, x.span, elab, access_scope, locals, loop_vars, err);
        }
        ExprKind::RandomizeWith(r) => {
            check_inline_constraint(r, elab, access_scope, in_ctor, locals, loop_vars, err);
        }
        ExprKind::Ident(bx_ident5) if (&**bx_ident5).path.len() >= 2 => { let h = &**bx_ident5;
            // `a.b.c` — resolve each segment's object class, checking every
            // intermediate member too (`a.b` first, then `b.c`).
            let seg_err = |locals: &HashMap<String, crate::ast::types::DataType>| {
                let mut obj_class =
                    resolve_name_class(&h.path[0].name.name, access_scope, locals, elab)
                        .or_else(|| resolve_known_class(elab, &h.path[0].name.name));
                let mut first_err: Option<String> = None;
                for i in 1..h.path.len() {
                    let member = &h.path[i].name.name;
                    if first_err.is_none() {
                        if let Err(m) = check_member_visibility(
                            elab,
                            obj_class.clone(),
                            member,
                            access_scope,
                            x.span,
                        ) {
                            first_err = Some(m);
                        }
                    }
                    obj_class = obj_class.and_then(|oc| {
                        let nested = format!("{}::{}", oc, member);
                        if elab.classes.contains_key(&nested) {
                            return Some(nested);
                        }
                        elab.classes
                            .get(&oc)
                            .and_then(|cd| cd.property_types.get(member))
                            .and_then(|dt| {
                                declared_type_class(elab, dt, Some(&oc), access_scope)
                            })
                    });
                    if obj_class.is_none() {
                        break;
                    }
                }
                first_err
            };
            if err.is_none() {
                if let Some(m) = seg_err(locals) {
                    *err = Some(m);
                }
            }
        }
        ExprKind::AssignExpr { lvalue, .. } => {
            check_const_write(lvalue, elab, access_scope, in_ctor, locals, err);
        }
        ExprKind::Unary {
            op: UnaryOp::PreIncr | UnaryOp::PreDecr | UnaryOp::PostIncr | UnaryOp::PostDecr,
            operand,
        } => {
            check_const_write(operand, elab, access_scope, in_ctor, locals, err);
        }
        ExprKind::Call(call) => {
            check_const_actuals(&call.func, &call.args, elab, access_scope, in_ctor, locals, err);
        }
        _ => {}
    }
}

/// §13.5, §8.19: the subroutine writes the actual of an `output` or `inout`
/// argument when it returns, so a class constant cannot be one. Checks a
/// call whose declaration is certain: a method found through its object's or
/// its own class, or a subroutine of the design named from module code. A
/// `ref` formal is not checked: the syntax tree does not say whether it is
/// `const ref`, which a constant may be passed to (§13.5.2).
fn check_const_actuals(
    func: &Expression,
    args: &[Expression],
    elab: &ElaboratedModule,
    access_scope: Option<&str>,
    in_ctor: bool,
    locals: &HashMap<String, crate::ast::types::DataType>,
    err: &mut Option<String>,
) {
    use crate::ast::types::PortDirection;
    if args.is_empty() || err.is_some() {
        return;
    }
    let (class, name) = match &func.kind {
        ExprKind::Ident(h) if h.root.is_none() && h.path.iter().all(|s| s.selects.is_empty()) => {
            match h.path.as_slice() {
                [name] => (access_scope.map(str::to_string), &name.name.name),
                [object, name] => {
                    let n = &object.name.name;
                    let class = resolve_name_class(n, access_scope, locals, elab)
                        .or_else(|| resolve_known_class(elab, n));
                    if class.is_none() {
                        return;
                    }
                    (class, &name.name.name)
                }
                _ => return,
            }
        }
        ExprKind::MemberAccess(ma) => {
            let class = static_base_class(&ma.expr, access_scope, locals, elab);
            if class.is_none() {
                return;
            }
            (class, &ma.member.name)
        }
        _ => return,
    };
    let ports = match &class {
        Some(c) => member_declaring_class(elab, c, name)
            .and_then(|d| elab.classes.get(&d))
            .and_then(|cd| cd.methods.get(name))
            .map(|m| match &m.kind {
                ClassMethodKind::Function(f)
                | ClassMethodKind::PureVirtual(f)
                | ClassMethodKind::Extern(f) => &f.ports,
                ClassMethodKind::Task(t) => &t.ports,
            }),
        None => elab
            .tasks
            .get(name)
            .map(|t| &t.ports)
            .or_else(|| elab.functions.get(name).map(|f| &f.ports)),
    };
    let Some(ports) = ports else { return };
    for (i, a) in args.iter().enumerate() {
        let (formal, actual) = match &a.kind {
            ExprKind::NamedArg(n) => {
                (ports.iter().find(|p| p.name.name == n.name.name), n.expr.as_deref())
            }
            _ => (ports.get(i), Some(a)),
        };
        if let (Some(p), Some(actual)) = (formal, actual)
            && matches!(p.direction, PortDirection::Output | PortDirection::Inout)
        {
            check_const_write(actual, elab, access_scope, in_ctor, locals, err);
        }
    }
}

/// Whether `class` or a base class, ahead of any property or method `name`,
/// has the name for something else: a type, a parameter, an enumeration label
/// or a constraint.
fn class_declares_other(elab: &ElaboratedModule, class: &str, name: &str) -> bool {
    let mut cur = Some(class.to_string());
    for _ in 0..64 {
        let Some(cd) = cur.and_then(|c| elab.classes.get(&c)) else {
            return false;
        };
        if cd.typedef_names.iter().any(|t| t == name)
            || cd.type_param_names.iter().any(|t| t == name)
            || cd.param_defaults.iter().any(|(p, _)| p == name)
            || cd.constraints.contains_key(name)
            || elab.classes.contains_key(&format!("{}::{name}", cd.name))
            || cd.typedef_targets.values().any(|t| {
                matches!(t, crate::ast::types::DataType::Enum(e)
                    if e.members.iter().any(|m| m.name.name == name))
            })
        {
            return true;
        }
        if cd.properties.contains_key(name) || cd.methods.contains_key(name) {
            return false;
        }
        cur = cd.extends.clone();
    }
    false
}

/// The names in `e` that are no variables around it: the iterators of array
/// methods (§7.12.4), and the keys of assignment patterns (§10.9.2).
fn collect_own_names(e: &Expression, out: &mut HashSet<String>) {
    let ident = |e: &Expression| match &e.kind {
        ExprKind::Ident(h) if h.path.len() == 1 => Some(h.path[0].name.name.clone()),
        _ => None,
    };
    for_each_sub_expr(e, &mut |x| match &x.kind {
        ExprKind::WithClause { expr, .. } => {
            out.insert("item".to_string());
            if let ExprKind::Call(c) = &expr.kind {
                out.extend(c.args.iter().filter_map(ident));
            }
        }
        ExprKind::AssignmentPattern(items) => {
            out.extend(items.iter().filter_map(|it| match it {
                AssignmentPatternItem::Keyed(key, _) => ident(key),
                AssignmentPatternItem::Named(key, _) => Some(key.ident.name.clone()),
                _ => None,
            }));
        }
        _ => {}
    });
}

/// §18.7: the constraints of `obj.randomize() with { ... }`. A name in them is
/// a member of the object first; when the class of the object is not known,
/// nothing is checked.
fn check_inline_constraint(
    r: &crate::ast::expr::RandomizeWithData,
    elab: &ElaboratedModule,
    access_scope: Option<&str>,
    in_ctor: bool,
    locals: &HashMap<String, crate::ast::types::DataType>,
    loop_vars: &HashSet<String>,
    err: &mut Option<String>,
) {
    let Some(class) = randomized_class(&r.call, elab, access_scope, locals) else {
        return;
    };
    let mut exprs: Vec<&Expression> = Vec::new();
    let mut indices: HashSet<String> = loop_vars.clone();
    for c in &r.constraints {
        for_each_constraint_expr(c, &mut |e| exprs.push(e), &mut |v| {
            indices.insert(v.name.clone());
        });
    }
    for e in &exprs {
        collect_own_names(e, &mut indices);
    }
    // `m`, `m.x` and `this.m` start at a member of the object, if it has one.
    let member = |name: &str| {
        let class = class.as_deref()?;
        if class_declares_other(elab, class, name) {
            return None;
        }
        member_declaring_class(elab, class, name)
    };
    for e in exprs {
        for_each_sub_expr(e, &mut |x| {
            if err.is_some() {
                return;
            }
            let mut names = std::borrow::Cow::Borrowed(locals);
            match chain_head(x) {
                Some(Head::This(name)) if class.is_some() => {
                    if let Err(m) = check_member_visibility(
                        elab,
                        class.clone(),
                        &name.name,
                        access_scope,
                        x.span,
                    ) {
                        *err = Some(m);
                    }
                    return;
                }
                Some(Head::Name(name)) if !indices.contains(&name.name) => {
                    if let Some(declaring) = member(&name.name) {
                        if let Err(m) = check_member_visibility(
                            elab,
                            Some(declaring.clone()),
                            &name.name,
                            access_scope,
                            x.span,
                        ) {
                            *err = Some(m);
                            return;
                        }
                        let cd = &elab.classes[&declaring];
                        let dt = cd
                            .property_types
                            .get(&name.name)
                            .filter(|_| !is_collection_property(cd, &name.name));
                        let names = names.to_mut();
                        names.remove(&format!("{}[]", name.name));
                        names.insert(name.name.clone(), dt.cloned().unwrap_or_else(implicit_type));
                    }
                }
                Some(Head::Local(name)) => {
                    check_name_alone(&name.name, x.span, elab, access_scope, locals, loop_vars, err);
                    return;
                }
                _ => {}
            }
            check_expr_member_access(x, elab, access_scope, in_ctor, &names, &indices, err);
        });
    }
}

/// Where the names in a constraint start.
enum Head<'a> {
    /// `this.m`
    This(&'a crate::ast::Identifier),
    /// `m` or `m.x`
    Name(&'a crate::ast::Identifier),
    /// `local::m` alone (§18.7.1)
    Local(&'a crate::ast::Identifier),
}

fn chain_head(e: &Expression) -> Option<Head<'_>> {
    let (mut cur, mut first) = (e, None);
    loop {
        cur = match &cur.kind {
            ExprKind::MemberAccess(m) => {
                first = Some(&m.member);
                &m.expr
            }
            ExprKind::Index { expr, .. } | ExprKind::Paren(expr) => expr,
            ExprKind::This => return first.map(Head::This),
            ExprKind::Ident(h) => {
                return match (&h.path[..], &h.root) {
                    ([this, m, ..], None) if this.name.name == "this" => Some(Head::This(&m.name)),
                    ([this], None) if this.name.name == "this" => first.map(Head::This),
                    ([m, ..], None) => Some(Head::Name(&m.name)),
                    ([m], Some(crate::ast::expr::HierRoot::Local)) if first.is_none() => {
                        Some(Head::Local(&m.name))
                    }
                    _ => None,
                };
            }
            _ => return None,
        };
    }
}

/// §8.18: a name alone in a class is a member of it, one that a base class
/// keeps `local` too.
fn check_name_alone(
    name: &str,
    span: Span,
    elab: &ElaboratedModule,
    access_scope: Option<&str>,
    locals: &HashMap<String, crate::ast::types::DataType>,
    loop_vars: &HashSet<String>,
    err: &mut Option<String>,
) {
    if err.is_none()
        && !locals.contains_key(name)
        && !loop_vars.contains(name)
        && let Some(cc) = access_scope
        && !class_declares_other(elab, cc, name)
        && let Err(m) = check_member_visibility(elab, Some(cc.to_string()), name, access_scope, span)
    {
        *err = Some(m);
    }
}

/// The class of the object that the call `obj.randomize(...)` randomizes, none
/// for `std::randomize`. `None` when it is not known.
fn randomized_class(
    call: &Expression,
    elab: &ElaboratedModule,
    access_scope: Option<&str>,
    locals: &HashMap<String, crate::ast::types::DataType>,
) -> Option<Option<String>> {
    let func = match &call.kind {
        ExprKind::Call(c) => &c.func,
        _ => call,
    };
    match &func.kind {
        ExprKind::MemberAccess(m) if m.member.name == "randomize" => {
            if matches!(&m.expr.kind, ExprKind::Ident(h) if h.path[0].name.name == "std") {
                return Some(None);
            }
            static_base_class(&m.expr, access_scope, locals, elab).map(Some)
        }
        ExprKind::Ident(h) if h.root.is_none() => match &h.path[..] {
            [f] if f.name.name == "randomize" => Some(access_scope.map(str::to_string)),
            [std, f] if f.name.name == "randomize" && std.name.name == "std" => Some(None),
            [obj, f] if f.name.name == "randomize" && obj.selects.is_empty() => {
                resolve_name_class(&obj.name.name, access_scope, locals, elab).map(Some)
            }
            _ => None,
        },
        _ => None,
    }
}

fn implicit_type() -> crate::ast::types::DataType {
    crate::ast::types::DataType::Implicit {
        signing: None,
        dimensions: Vec::new(),
        span: crate::ast::Span::dummy(),
    }
}

/// The expressions of a constraint, and the variables its `foreach`s declare.
fn for_each_constraint_expr<'a>(
    c: &'a ConstraintItem,
    f: &mut dyn FnMut(&'a Expression),
    index: &mut dyn FnMut(&'a crate::ast::Identifier),
) {
    match c {
        ConstraintItem::Expr(e) | ConstraintItem::DisableSoft { expr: e, .. } => f(e),
        ConstraintItem::Inside { expr, range, dist_weights, .. } => {
            f(expr);
            for r in range {
                match r {
                    ConstraintRange::Value(e) => f(e),
                    ConstraintRange::Range { lo, hi } => {
                        f(lo);
                        f(hi);
                    }
                }
            }
            for w in dist_weights.iter().flatten() {
                let (DistWeight::Each(e) | DistWeight::Total(e) | DistWeight::Default(e)) = w;
                f(e);
            }
        }
        ConstraintItem::Implication { condition, constraint, .. } => {
            f(condition);
            for_each_constraint_expr(constraint, f, index);
        }
        ConstraintItem::IfElse { condition, then_item, else_item, .. } => {
            f(condition);
            for_each_constraint_expr(then_item, f, index);
            if let Some(e) = else_item {
                for_each_constraint_expr(e, f, index);
            }
        }
        ConstraintItem::Foreach { array, vars, item, .. } => {
            f(array);
            vars.iter().flatten().for_each(&mut *index);
            for_each_constraint_expr(item, f, index);
        }
        ConstraintItem::Solve { before_paths, after_paths, .. } => {
            before_paths.iter().chain(after_paths).for_each(f);
        }
        ConstraintItem::Soft(item) => for_each_constraint_expr(item, f, index),
        ConstraintItem::Block(items) => {
            items.iter().for_each(|i| for_each_constraint_expr(i, f, index));
        }
        ConstraintItem::Unique { exprs, .. } => exprs.iter().for_each(f),
    }
}

/// Resolve the declared class of a simple identifier inside a scope:
/// a method-local/port, a class property of `this`, or a module signal.
fn resolve_name_class(
    name: &str,
    access_scope: Option<&str>,
    locals: &HashMap<String, crate::ast::types::DataType>,
    elab: &ElaboratedModule,
) -> Option<String> {
    match name {
        "this" => access_scope.map(|c| c.to_string()),
        "super" => {
            let cc = access_scope?;
            elab.classes.get(cc).and_then(|cd| cd.extends.clone())
        }
        _ => {
            if let Some(dt) = locals.get(name) {
                // A local shadows any outer name: if its type is not a
                // known class (a type parameter, a collection), the
                // receiver class is unknown, never an outer signal's or
                // property's class.
                return declared_type_class(elab, dt, None, access_scope);
            }
            if let Some(cc) = access_scope {
                // §8.14: an inherited property is a member of the derived
                // class too, and shadows a module signal of the same name
                // just as an own property does — walk the extends chain
                // before falling back to signals.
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
                    if is_collection_property(cd, name) {
                        return None;
                    }
                    if let Some(dt) = cd.property_types.get(name) {
                        let tn = get_type_name(dt)?;
                        if elab
                            .typedef_unpacked_dims
                            .get(&tn)
                            .is_some_and(|d| !d.is_empty())
                            || is_type_param_name(elab, &cname, &tn)
                            || is_type_param_name(elab, cc, &tn)
                        {
                            return None;
                        }
                        return resolve_known_class(elab, &tn);
                    }
                    cur = cd.extends.clone();
                }
            }
            // A module-level collection is not a handle of its element.
            if elab.queue_vars.contains(name)
                || elab.dynamic_arrays.contains(name)
                || elab.arrays.contains_key(name)
                || elab.associative_arrays.contains_key(name)
                || elab.arrays_2d.contains_key(name)
                || elab.arrays_nd.contains_key(name)
            {
                return None;
            }
            if let Some(sig) = elab.signals.get(name) {
                if let Some(tn) = sig.type_name.clone() {
                    if let Some(r) = resolve_known_class(elab, &tn) {
                        return Some(r);
                    }
                }
            }
            None
        }
    }
}

/// §23.9, §23.8.1, §27.6: what the binding of a name's head says to the
/// undeclared-name checks.
pub(super) enum HeadVerdict {
    /// Not bound (a synthesized or unanalysed position), or the head of an
    /// upward path: the name tables decide.
    Unbound,
    Declared,
    /// A bare call nothing declares lexically: legal if found upward.
    UpwardCall,
    Undeclared,
}

/// Where a single-segment head is written.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum HeadRole {
    Value,
    Callee,
    /// The base of a member select, `a.b` or `a[i].b`.
    Path,
    /// A scope argument of a system task that takes scopes, `$asserton(0, u1)`
    /// or `$dumpvars(0, u1)` (§20.12, §21.7.1.2): the name of an instance or
    /// a block, which a `bind` may add to the module (§23.11).
    Scope,
}

/// Whether the arguments of system task `name` name scopes, modules or
/// instances, not values.
pub(super) fn system_task_takes_scope_args(name: &str) -> bool {
    matches!(
        name,
        "$dumpvars" | "$dumpfile" | "$dumpports" | "$dumpportsoff"
            | "$dumpportson" | "$dumpportsflush" | "$dumpportsall"
            | "$dumpportslimit" | "$printtimescale" | "$timeformat"
            | "$coverage_control" | "$coverage_get" | "$coverage_get_max"
            | "$coverage_merge" | "$coverage_save" | "$get_coverage"
            | "$set_coverage_db_name" | "$load_coverage_db"
            // FSDB/VPD waveform tasks: scope args like $dumpvars.
            | "$fsdbDumpvars" | "$fsdbDumpfile" | "$vcdpluson" | "$vcdplusoff"
            // SHM + SST2 waveform tasks: the first
            // argument of $shm_probe/$recordvars/$probe is a SCOPE
            // (`$shm_probe(testbench, "AC")`), so validating it as a
            // value lookup failed whole-testbench elaboration with
            // "Undeclared identifier '<top>'".
            | "$shm_open" | "$shm_probe" | "$shm_close" | "$shm_save"
            | "$recordfile" | "$recordvars" | "$recordon" | "$recordoff"
            | "$recordsetup" | "$recordclose"
            | "$probe" | "$probe_close" | "$probe_off" | "$probe_on"
            // §20.16: second argument is an instance scope.
            | "$sdf_annotate"
            // §20.12 assertion controls: `$assertoff(0, testbench)`
            // during reset is a staple of vendor testbenches — the
            // trailing args are scopes/hierarchical refs, not values.
            | "$assertoff" | "$asserton" | "$assertkill" | "$assertcontrol"
            | "$assertpasson" | "$assertpassoff" | "$assertfailon"
            | "$assertfailoff" | "$assertnonvacuouson" | "$assertvacuousoff"
            // Legacy scope/listing tasks (§21 of 1364): scope args too.
            | "$scope" | "$list" | "$showvars" | "$showscopes"
    )
    // Vendor debug/waveform families take scope args throughout and
    // are runtime-ignored anyway; match by PREFIX so each vendor's
    // next task name ($xm* Verisium/vwdb dumping, $indago*, ...)
    // doesn't re-break elaboration one name at a time. None collide
    // with an LRM-defined task name.
    || ["$shm", "$xm", "$fsdb", "$vcdplus", "$vwdb", "$indago", "$record", "$probe"]
        .iter()
        .any(|p| name.starts_with(p))
}

pub(super) fn head_verdict(h: &HierarchicalIdentifier, role: HeadRole) -> HeadVerdict {
    if h.root.is_some() || h.path.is_empty() {
        return HeadVerdict::Declared;
    }
    if h.bound.is_unset() {
        return HeadVerdict::Unbound;
    }
    if !h.bound.is_upward() {
        return HeadVerdict::Declared;
    }
    let path = h.path.len() > 1 || matches!(role, HeadRole::Path | HeadRole::Scope);
    match role {
        // §27.6: an implicit block name is a name of its own scope only.
        _ if path && is_implicit_block_name(&h.path[0].name.name) => HeadVerdict::Undeclared,
        // §23.8: a hierarchical path, for the hierarchical-reference lint.
        _ if h.path.len() > 1 => HeadVerdict::Declared,
        // The name tables decide: they hold the instances binds add.
        HeadRole::Path | HeadRole::Scope => HeadVerdict::Unbound,
        HeadRole::Callee => HeadVerdict::UpwardCall,
        HeadRole::Value => HeadVerdict::Undeclared,
    }
}

/// The role of each head `for_each_sub_expr` visits, which sees a call or
/// a member select before its callee or base.
pub(super) struct HeadRoles {
    callee: *const Expression,
    base: *const Expression,
    /// The arguments of the last scope-taking system task visited.
    scope_args: Vec<*const Expression>,
}

impl HeadRoles {
    pub(super) fn new() -> Self {
        HeadRoles {
            callee: std::ptr::null(),
            base: std::ptr::null(),
            scope_args: Vec::new(),
        }
    }

    pub(super) fn note(&mut self, x: &Expression) {
        match &x.kind {
            ExprKind::Call(bx_call1) => { let func = &bx_call1.func; self.callee = &**func },
            ExprKind::MemberAccess(bx_member_access3) => {let expr = &bx_member_access3.expr;
                let mut b = &**expr;
                while let ExprKind::Index { expr, .. } = &b.kind {
                    b = expr;
                }
                self.base = b;
            }
            ExprKind::SystemCall(bx_system_call) if system_task_takes_scope_args(&bx_system_call.name) => {let (_name, args) = (&bx_system_call.name, &bx_system_call.args);
                self.scope_args.clear();
                self.scope_args.extend(args.iter().map(|a| a as *const Expression));
            }
            _ => {}
        }
    }

    pub(super) fn role(&self, x: &Expression) -> HeadRole {
        if std::ptr::eq(x, self.callee) {
            HeadRole::Callee
        } else if std::ptr::eq(x, self.base) {
            HeadRole::Path
        } else if self.scope_args.iter().any(|a| std::ptr::eq(x, *a)) {
            HeadRole::Scope
        } else {
            HeadRole::Value
        }
    }
}

/// §27.6 `genblk<n>`.
fn is_implicit_block_name(name: &str) -> bool {
    name.strip_prefix("genblk")
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|c| c.is_ascii_digit()))
}

/// Add flattened declaration aliases without retaining a second owned set.
pub(super) fn extend_elaborated_decl_leaves(elab: &ElaboratedModule, names: &mut HashSet<String>) {
    // Leaf of every scoped elaboration key: `c.x`, `top.u.arr[3]` → `x`, `arr`.
    let mut add_key = |k: &str| {
        let leaf = k.rsplit('.').next().unwrap_or(k);
        let base = leaf.split('[').next().unwrap_or(leaf);
        if !names.contains(base) {
            names.insert(base.to_string());
        }
    };
    for k in elab.signals.keys() {
        add_key(k);
    }
    for k in elab.parameters.keys() {
        add_key(k);
    }
    for k in elab.arrays.keys() {
        add_key(k);
    }
    for k in elab.associative_arrays.keys() {
        add_key(k);
    }
    for k in elab.arrays_2d.keys() {
        add_key(k);
    }
    for k in elab.arrays_nd.keys() {
        add_key(k);
    }
    for k in elab.dynamic_arrays.iter() {
        add_key(k);
    }
    for k in elab.functions.keys() {
        add_key(k);
    }
    for k in elab.tasks.keys() {
        add_key(k);
    }
    for k in elab.dpi_imports.keys() {
        add_key(k);
    }
    for k in elab.classes.keys() {
        add_key(k);
    }
    for k in elab.typedefs.keys() {
        add_key(k);
    }
    for k in elab.typedef_types.keys() {
        add_key(k);
    }
    for k in elab.lets.keys() {
        add_key(k);
    }
    for k in elab.sequences.iter().chain(elab.property_decls.keys()) {
        add_key(k);
    }
    for k in elab.clocking_blocks.keys() {
        add_key(k);
    }
    for k in elab.interfaces.iter() {
        add_key(k);
    }
    for ms in elab.enum_members.values() {
        for (n, _) in ms {
            add_key(n);
        }
    }
    for m in elab.package_enum_members.values() {
        for n in m.keys() {
            add_key(n);
        }
    }
}
