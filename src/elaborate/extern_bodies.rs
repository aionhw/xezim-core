//! §8.24: the out-of-block method bodies (`function C::f(); ...`) of classes
//! declared in a module, interface, program or generate block.
//!
//! Each instance of the module has its own copy of the class (§8.3, §23.6),
//! whose types and names are rewritten into that instance. A body written out
//! of the class is completed into the declaration first, so the copy takes it
//! through the same rewrite as a body written in the class. Packages, `$unit`
//! and the top module have one copy, linked by `link_extern_methods`.

use super::*;

use crate::ast::decl::ClassMethod;

/// The method a class item or an out-of-block body declares, as written
/// (`C::Inner::f`).
fn method_type_name(kind: &ClassMethodKind) -> &crate::ast::types::TypeName {
    match kind {
        ClassMethodKind::Function(f)
        | ClassMethodKind::Extern(f)
        | ClassMethodKind::PureVirtual(f) => &f.name,
        ClassMethodKind::Task(t) => &t.name,
    }
}

/// The class scopes an item's out-of-block body names; empty for any other item.
fn body_scopes(item: &ModuleItem) -> &[crate::ast::types::TypeScope] {
    match item {
        ModuleItem::FunctionDeclaration(f) => &f.name.scopes,
        ModuleItem::TaskDeclaration(t) => &t.name.scopes,
        _ => &[],
    }
}

/// A body still to be attached: the nested classes left to enter, and the
/// method under its own unscoped name, as a body in the class declares it.
struct PendingBody {
    path: std::collections::VecDeque<String>,
    kind: ClassMethodKind,
}

impl PendingBody {
    fn new(mut kind: ClassMethodKind) -> Self {
        let scopes = match &mut kind {
            ClassMethodKind::Function(f)
            | ClassMethodKind::Extern(f)
            | ClassMethodKind::PureVirtual(f) => &mut f.name.scopes,
            ClassMethodKind::Task(t) => &mut t.name.scopes,
        };
        let path = std::mem::take(scopes).into_iter().map(|s| s.name.name).collect();
        PendingBody { path, kind }
    }
}

/// The out-of-block bodies among a scope's items, by the class each completes.
#[derive(Default)]
pub(crate) struct ExternBodies<'a> {
    /// Class item position -> its bodies, in source order.
    by_class: HashMap<usize, Vec<&'a ModuleItem>>,
    /// The positions of those bodies.
    owned: HashSet<usize>,
    /// The scope's typedefs, for the headers' types.
    typedefs: HashMap<&'a str, &'a DataType>,
    /// §8.24: out-of-block method body written before its class declaration.
    early_error: Option<String>,
}

impl<'a> ExternBodies<'a> {
    /// §8.24: a body is written in the scope of its class and follows it, so
    /// it completes the nearest class of that name before it. A compilation-
    /// unit body (the driver puts those first) has no such class here.
    pub(crate) fn of(items: &'a [ModuleItem]) -> Self {
        let mut bodies = ExternBodies::default();
        // Runs per instance; most modules declare no class.
        if !items.iter().any(|i| matches!(i, ModuleItem::ClassDeclaration(_))) {
            return bodies;
        }
        let mut classes: HashMap<&str, usize> = HashMap::default();
        for (at, item) in items.iter().enumerate() {
            match item {
                ModuleItem::ClassDeclaration(c) => {
                    classes.insert(&c.name.name, at);
                }
                ModuleItem::TypedefDeclaration(t) => {
                    bodies.typedefs.insert(&t.name.name, &t.data_type);
                }
                _ => {
                    if let Some(head) = body_scopes(item).first() {
                        if let Some(&class) = classes.get(head.name.name.as_str()) {
                            bodies.by_class.entry(class).or_default().push(item);
                            bodies.owned.insert(at);
                        } else if bodies.early_error.is_none()
                            && items[at + 1..].iter().any(|later| {
                                matches!(
                                    later,
                                    ModuleItem::ClassDeclaration(c)
                                        if c.name.name == head.name.name
                                )
                            })
                        {
                            let mname = match item {
                                ModuleItem::FunctionDeclaration(f) => f.name.name.name.as_str(),
                                ModuleItem::TaskDeclaration(t) => t.name.name.name.as_str(),
                                _ => "",
                            };
                            bodies.early_error = Some(format!(
                                "Out-of-block method '{}::{}' appears before class '{}' is declared (IEEE 1800-2023 §8.24)",
                                head.name.name, mname, head.name.name
                            ));
                        }
                    }
                }
            }
        }
        bodies
    }

    /// Whether the item at `at` is a body of one of these items' classes.
    pub(crate) fn owns(&self, at: usize) -> bool {
        self.owned.contains(&at)
    }

    /// The class at position `at` with its out-of-block bodies in place of
    /// their prototypes. `outer_types` holds the typedefs visible around the
    /// items.
    pub(crate) fn complete(
        &self,
        at: usize,
        class: &'a ClassDeclaration,
        outer_types: &HashMap<String, DataType>,
    ) -> Result<std::borrow::Cow<'a, ClassDeclaration>, String> {
        if let Some(err) = &self.early_error {
            return Err(err.clone());
        }
        let bodies = self.by_class.get(&at).map(Vec::as_slice).unwrap_or_default();
        if bodies.is_empty() && !holds_nested_bodies(class) {
            return Ok(std::borrow::Cow::Borrowed(class));
        }
        let pending = bodies
            .iter()
            .filter_map(|item| match item {
                ModuleItem::FunctionDeclaration(f) => {
                    Some(ClassMethodKind::Function(f.as_ref().clone()))
                }
                ModuleItem::TaskDeclaration(t) => Some(ClassMethodKind::Task(t.as_ref().clone())),
                _ => None,
            })
            .map(|kind| {
                let mut body = PendingBody::new(kind);
                body.path.pop_front();
                body
            })
            .collect();
        let mut class = class.clone();
        let owner = class.name.name.clone();
        let types = SignatureTypes { module: &self.typedefs, outer: outer_types, classes: Vec::new() };
        attach_bodies(&mut class, &owner, pending, &types)?;
        Ok(std::borrow::Cow::Owned(class))
    }
}

/// §8.24 (#842): whether a class body writes a nested class's methods.
fn holds_nested_bodies(class: &ClassDeclaration) -> bool {
    class.items.iter().any(|item| match item {
        ClassItem::Method(m) => method_type_name(&m.kind).has_scope(),
        ClassItem::Class(inner) => holds_nested_bodies(inner),
        _ => false,
    })
}

fn attach_bodies(
    class: &mut ClassDeclaration,
    owner: &str,
    mut pending: Vec<PendingBody>,
    outer: &SignatureTypes,
) -> Result<(), String> {
    let is_nested = |items: &[ClassItem], name: &str| {
        items.iter().any(|i| matches!(i, ClassItem::Class(c) if names_class(name, &c.name.name)))
    };
    // §8.24 (#842): the class body is the scope of its nested classes' bodies.
    let mut written_here = Vec::new();
    class.items.retain(|item| match item {
        ClassItem::Method(m) if method_type_name(&m.kind).has_scope() => {
            written_here.push(PendingBody::new(m.kind.clone()));
            false
        }
        _ => true,
    });
    for body in &mut written_here {
        // The body may repeat the enclosing class (`Outer::Inner::f`).
        if body.path.len() > 1
            && names_class(&body.path[0], &class.name.name)
            && !is_nested(&class.items, &body.path[0])
        {
            body.path.pop_front();
        }
    }
    pending.extend(written_here);

    let types = outer.enter(class);
    let mut nested: Vec<PendingBody> = Vec::new();
    for body in pending {
        if !body.path.is_empty() {
            nested.push(body);
            continue;
        }
        // §8.24 diagnostics name the out-of-block body; render them at its
        // declared name's own span (TLS sources are published before this).
        let body_span = method_type_name(&body.kind).span;
        let body_err = |m: String| {
            Err(crate::elaborate::tls_span_error(body_span, &m))
        };
        let name = method_type_name(&body.kind).name.name.clone();
        // §8.24: if the out-of-block function's return type is an unscoped
        // type defined inside this class (typedef or nested class), it must be
        // prefixed with `Class::`.
        if let ClassMethodKind::Function(f) = &body.kind
            && let DataType::TypeReference { name: rt_name, .. } = &f.return_type
            && !rt_name.has_scope()
            && !rt_name.name.name.contains("::")
            && class.items.iter().any(|it| match it {
                ClassItem::Typedef(td) => td.name.name == rt_name.name.name,
                ClassItem::Class(nc) => nc.name.name == rt_name.name.name,
                _ => false,
            })
        {
            return body_err(format!(
                "Return type '{}' of out-of-block method '{owner}::{name}' must be prefixed with '{owner}::' (IEEE 1800-2023 §8.24)",
                rt_name.name.name
            ));
        }
        // §8.24: if an unscoped return type in the body resolves in the
        // enclosing scope to a different type than in the class prototype,
        // reject the mismatch.
        if let ClassMethodKind::Function(f) = &body.kind
            && let DataType::TypeReference { name: rt_name, .. } = &f.return_type
            && !rt_name.has_scope()
            && let Some(outer_dt) = outer
                .module
                .get(rt_name.name.name.as_str())
                .copied()
                .or_else(|| outer.outer.get(&rt_name.name.name))
            && let Some(proto_m) = class.items.iter().find_map(|item| match item {
                ClassItem::Method(m) if method_type_name(&m.kind).name.name == name => {
                    if let ClassMethodKind::Function(pf)
                    | ClassMethodKind::Extern(pf)
                    | ClassMethodKind::PureVirtual(pf) = &m.kind
                    {
                        Some(&pf.return_type)
                    } else {
                        None
                    }
                }
                _ => None,
            })
        {
            let proto_resolved = types.resolve(proto_m);
            let body_resolved = outer.resolve(outer_dt);
            if format!("{proto_resolved:?}") != format!("{body_resolved:?}")
                && let DataType::TypeReference { name: pn, .. } = proto_m
                && !pn.has_scope()
                && pn.name.name == rt_name.name.name
            {
                return body_err(format!(
                    "Return type '{}' of out-of-block method '{owner}::{name}' resolves to a different declaration than in its prototype (IEEE 1800-2023 §8.24)",
                    rt_name.name.name
                ));
            }
        }
        let prototype = class.items.iter_mut().find_map(|item| match item {
            ClassItem::Method(m) if method_type_name(&m.kind).name.name == name => {
                Some::<&mut ClassMethod>(m)
            }
            _ => None,
        });
        let Some(method) = prototype else {
            return Err(crate::elaborate::tls_span_error(
                body_span,
                &missing_prototype(owner, &name),
            ));
        };
        method.kind = complete_prototype(&name, owner, &method.kind, body.kind, &|dt| {
            types.resolve(dt)
        }, body_span)?;
    }
    for item in &mut class.items {
        let ClassItem::Class(inner) = item else {
            continue;
        };
        let (mut own, rest): (Vec<_>, Vec<_>) =
            nested.into_iter().partition(|b| names_class(&b.path[0], &inner.name.name));
        nested = rest;
        if own.is_empty() && !holds_nested_bodies(inner) {
            continue;
        }
        for body in &mut own {
            body.path.pop_front();
        }
        let owner = format!("{owner}::{}", inner.name.name);
        attach_bodies(inner, &owner, own, &types)?;
    }
    match nested.first() {
        Some(body) => {
            let path: Vec<&str> = body.path.iter().map(String::as_str).collect();
            Err(crate::elaborate::tls_span_error(
                method_type_name(&body.kind).span,
                &missing_prototype(&format!("{owner}::{}", path.join("::")), &method_type_name(&body.kind).name.name),
            ))
        }
        None => Ok(()),
    }
}

/// Whether a path's `written` names `class`. A class whose name another scope
/// also declares is renamed (`Outer::Inner`, `child::C`), but not in every
/// path that names it.
fn names_class(written: &str, class: &str) -> bool {
    written == class || class.rsplit_once("::").is_some_and(|(_, own)| own == written)
}

/// The types a class of the items sees, by the names written there: its own
/// and its enclosing classes' (§8.23), then the items', then the surrounding
/// scope's. An instance's copy has other names for them.
struct SignatureTypes<'a> {
    module: &'a HashMap<&'a str, &'a DataType>,
    outer: &'a HashMap<String, DataType>,
    /// Enclosing classes, outermost first: the name and, per type it
    /// declares, the type, or none for a type parameter or a nested class.
    classes: Vec<(String, HashMap<String, Option<DataType>>)>,
}

impl SignatureTypes<'_> {
    fn enter(&self, class: &ClassDeclaration) -> Self {
        let mut own = HashMap::default();
        for p in &class.params {
            if let ParameterKind::Type { assignments } = &p.kind {
                own.extend(assignments.iter().map(|a| (a.name.name.clone(), None)));
            }
        }
        for item in &class.items {
            match item {
                ClassItem::Typedef(t) => {
                    own.insert(t.name.name.clone(), Some(t.data_type.clone()));
                }
                ClassItem::Class(c) => {
                    own.insert(c.name.name.clone(), None);
                }
                _ => {}
            }
        }
        let mut classes = self.classes.clone();
        classes.push((class.name.name.clone(), own));
        SignatureTypes { module: self.module, outer: self.outer, classes }
    }

    /// The type `dt` names, through its typedefs. §8.24: an out-of-block
    /// return type names a class type through the class (`C::key_t`).
    fn resolve(&self, dt: &DataType) -> DataType {
        let mut current = dt.clone();
        for _ in 0..64 {
            let DataType::TypeReference { name, .. } = &mut current else {
                break;
            };
            while let Some(scope) = name.scopes.first()
                && self.classes.iter().any(|(class, _)| names_class(&scope.name.name, class))
            {
                name.scopes.remove(0);
            }
            let next = if name.has_scope() {
                lookup_scoped_type(name, self.outer)
            } else {
                let bare = name.name.name.as_str();
                match self.classes.iter().rev().find_map(|(_, own)| own.get(bare)) {
                    Some(own) => own.as_ref(),
                    None => self.module.get(bare).copied().or_else(|| self.outer.get(bare)),
                }
            };
            // §6.18: a forward typedef holds `void` until the name is declared.
            let Some(next) = next.filter(|t| !matches!(t, DataType::Void(_))).cloned() else {
                break;
            };
            current = next;
        }
        current
    }
}
