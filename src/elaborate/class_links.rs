use super::*;

use crate::ast::Span;
use crate::ast::decl::ClassMethodKind;
use crate::ast::expr::Expression;

/// §8.24: "A default argument value specified in the prototype may be
/// omitted in the out-of-block declaration." When linking an out-of-block
/// method body, carry the extern/pure prototype's per-port default
/// expressions over to any port in the definition that omits it. Ports are
/// matched by name (ANSI header).
fn merge_extern_defaults(proto: &ClassMethodKind, def: &mut ClassMethodKind) {
    let proto_ports = match proto {
        ClassMethodKind::Function(f) | ClassMethodKind::Extern(f) | ClassMethodKind::PureVirtual(f) => {
            Some(&f.ports)
        }
        ClassMethodKind::Task(_) => None,
    };
    let def_ports = match def {
        ClassMethodKind::Function(f) | ClassMethodKind::Extern(f) | ClassMethodKind::PureVirtual(f) => {
            Some(&mut f.ports)
        }
        ClassMethodKind::Task(_) => None,
    };
    let (Some(proto_ports), Some(def_ports)) = (proto_ports, def_ports) else {
        return;
    };
    // Build a map from prototype port name -> its default.
    let proto_defaults: std::collections::HashMap<&str, &Option<Box<Expression>>> = proto_ports
        .iter()
        .map(|p| (p.name.name.as_str(), &p.default))
        .collect();
    for port in def_ports.iter_mut() {
        if port.default.is_none()
            && let Some(Some(proto_default)) = proto_defaults.get(port.name.name.as_str())
        {
            port.default = Some(proto_default.clone());
        }
    }
}

/// §6.18/§8.24: a span-free canonical descriptor of a data type, used to
/// compare an `extern` prototype's signature against its out-of-block
/// definition. Whole-type equivalence is what matters (`int` vs `bit`, a
/// `typedef` alias of `int`), not object identity, so every compatible way
/// of spelling one type must yield the same `.strip()` result.
fn extern_type_shape(dt: &DataType, resolve: &dyn Fn(&DataType) -> DataType) -> String {
    // Follow a typedef alias to its root type before comparing, so `T` (a
    // renamed `int`) and a literal `int` match, and `int` vs `bit` do not.
    let root = resolve(dt);
    match &root {
        DataType::IntegerVector { kind, signing, dimensions, .. } => format!(
            "v{:?}{}{}",
            kind,
            vector_signing(*kind, signing),
            ext_dims(dimensions)
        ),
        DataType::IntegerAtom { kind, signing, .. } => {
            format!("a{:?}{}", kind, atom_signing(*kind, signing))
        }
        DataType::Real { kind, .. } => format!("r{:?}", kind),
        DataType::Simple { kind, .. } => format!("s{:?}", kind),
        DataType::Void(_) => "void".to_string(),
        DataType::Implicit { signing, .. } => format!("i{}", ext_signing(signing)),
        DataType::TypeReference { name, dimensions, .. } => {
            // A class handle type (or a class type parameter such as `KEY_T`)
            // is a TypeReference the chain could not reduce further. Compare
            // by its base name: a prototype written inside the class spells a
            // local type parameter bare (`KEY_T`), while the out-of-block body
            // qualifying it with the class name (`uvm_lru_cache::KEY_T`) names
            // the same parameter (§8.24).
            let base = name
                .qualified()
                .rsplit("::")
                .next()
                .unwrap_or_default()
                .to_string();
            let mut shape = format!("t{}", base);
            if !dimensions.is_empty() {
                shape.push_str(&ext_dims(dimensions));
            }
            shape
        }
        DataType::Interface { name, .. } => format!("u{}", name.name),
        DataType::Struct(s) => format!("st{}{}", s.kind == crate::ast::types::StructUnionKind::Struct, ext_dims(&s.dimensions)),
        DataType::Enum(e) => format!("en{}", ext_dims(&e.dimensions)),
    }
}

/// Effective sign of a 2-state `bit` / 4-state `logic`/`reg` carrier (§6.12):
/// `bit` is inherently unsigned (an explicit `signed` there is contrary to
/// the LRM), and `logic`/`reg` are unsigned unless explicitly `signed`. This
/// normalises away the redundant spelling `bit unsigned` ≡ `bit`, matching
/// how reference simulators accept them interchangeably.
fn vector_signing(kind: crate::ast::types::IntegerVectorType, signing: &Option<Signing>) -> &'static str {
    use crate::ast::types::IntegerVectorType::*;
    match kind {
        Bit => "u",
        Logic | Reg => {
            if matches!(signing, Some(Signing::Signed)) { "s" } else { "u" }
        }
    }
}

/// Effective sign of an integer atom (`byte`,`shortint`,`int`,`longint`,
/// `integer`,`time`): signed unless explicitly `unsigned` (§6.12).
fn atom_signing(_kind: crate::ast::types::IntegerAtomType, signing: &Option<Signing>) -> &'static str {
    if matches!(signing, Some(Signing::Unsigned)) {
        return "u";
    }
    "s"
}

fn ext_signing(signing: &Option<Signing>) -> &'static str {
    match signing {
        Some(Signing::Signed) => "s",
        Some(Signing::Unsigned) => "u",
        None => "",
    }
}

fn ext_dims(dimensions: &[PackedDimension]) -> String {
    let mut out = String::new();
    for d in dimensions {
        match d {
            PackedDimension::Range { .. } => out.push('R'),
            PackedDimension::Unsized(_) => out.push('U'),
        }
    }
    out
}

/// §8.24: validate that an out-of-block method body matches its `extern` /
/// `pure virtual` prototype in the class. Returns Err on the first mismatch:
/// return type, argument count, argument type (including the §8.24 type-
/// resolution mismatch), argument name, or argument direction. A default that
/// appears only in the definition (against §8.24) is also rejected.
fn validate_extern_definition(
    method_name: &str,
    class_name: &str,
    proto: &ClassMethodKind,
    def: &ClassMethodKind,
    resolve: &dyn Fn(&DataType) -> DataType,
    span: Span,
) -> Result<(), String> {
    let def_err = |m: String| Err(crate::elaborate::tls_span_error(span, &m));
    let (proto_ret, proto_ps) = proto_ports(proto);
    let (def_ret, def_ps) = proto_ports(def);

    // Return type: functions only (tasks have none).
    match (proto_ret, def_ret) {
        (Some(a), Some(b))
            if extern_type_shape(a, resolve) != extern_type_shape(b, resolve) =>
        {
            return def_err(format!(
                "Return type of extern method '{class_name}::{method_name}' does not match its prototype"
            ));
        }
        _ => {}
    }

    // Argument count.
    if proto_ps.len() != def_ps.len() {
        let extra = if def_ps.len() > proto_ps.len() {
            &def_ps[proto_ps.len()..]
        } else {
            &[]
        };
        let msg = if !extra.is_empty() {
            format!(
                "Out-of-block method '{class_name}::{method_name}' declares argument '{}' not in its prototype",
                extra[0].name.name
            )
        } else {
            format!(
                "Out-of-block method '{class_name}::{method_name}' omits argument(s) declared in its prototype"
            )
        };
        return def_err(msg);
    }

    for (p, d) in proto_ps.iter().zip(def_ps.iter()) {
        // Names must match positionally. An anonymous prototype formal gets a
        // synthesised `__arg<N>` placeholder name (#655); the out-of-block
        // body may give it a real name, so skip those.
        if !p.name.name.starts_with("__arg") && p.name.name != d.name.name {
            return def_err(format!(
                "Name of argument '{}' for extern method '{class_name}::{method_name}' does not match its prototype",
                d.name.name
            ));
        }
        // Types must match (after typedef resolution).
        if extern_type_shape(&p.data_type, resolve) != extern_type_shape(&d.data_type, resolve) {
            return def_err(format!(
                "Type of argument '{}' for extern method '{class_name}::{method_name}' does not match its prototype",
                d.name.name
            ));
        }
        // Directions must match.
        if p.direction != d.direction {
            return def_err(format!(
                "Mode of argument '{}' for extern method '{class_name}::{method_name}' does not match its prototype",
                d.name.name
            ));
        }
        // §8.24: a default may be omitted in the definition (the prototype's
        // applies), but a default must not appear ONLY in the definition, and
        // a repeated default must match the prototype's value.
        if d.default.is_some() && p.default.is_none() {
            return def_err(format!(
                "Default value for argument '{}' not allowed in out-of-block method '{class_name}::{method_name}' when not specified in its class",
                d.name.name
            ));
        }
        if let (Some(pd), Some(dd)) = (&p.default, &d.default) {
            let pv = super::const_values::eval_const_expr_val(pd, &HashMap::default());
            let dv = super::const_values::eval_const_expr_val(dd, &HashMap::default());
            if !pv.has_xz() && !dv.has_xz() && pv != dv {
                return def_err(format!(
                    "Default value for argument '{}' in out-of-block method '{class_name}::{method_name}' differs from its prototype (IEEE 1800-2023 §8.24)",
                    d.name.name
                ));
            }
        }
    }
    Ok(())
}

/// Whether the given method kind is a body-less prototype (`extern` /
/// `pure virtual`) rather than a defined method. Functions are `Extern`/
/// `PureVirtual`; tasks are `Task` with no body statements.
fn is_extern_prototype(kind: &ClassMethodKind) -> bool {
    use crate::ast::decl::ClassMethodKind as K;
    match kind {
        K::Extern(_) | K::PureVirtual(_) => true,
        K::Task(t) => t.items.is_empty(),
        K::Function(_) => false,
    }
}

/// §8.24: a body for a method its class does not declare.
pub(super) fn missing_prototype(class_name: &str, method_name: &str) -> String {
    format!(
        "Class '{class_name}' does not declare a prototype for out-of-block method '{method_name}' (IEEE 1800-2017 §8.24)"
    )
}

/// §8.24: the method that `def`, an out-of-block body, makes of the prototype
/// `proto` of its class. `resolve` follows a type of either header through
/// the typedefs visible where they are written.
pub(super) fn complete_prototype(
    method_name: &str,
    class_name: &str,
    proto: &ClassMethodKind,
    mut def: ClassMethodKind,
    resolve: &dyn Fn(&DataType) -> DataType,
    span: Span,
) -> Result<ClassMethodKind, String> {
    // Attaching a second body (or a body for a method already defined with a
    // body in the class) is a duplicate/illegal redefinition, not a valid
    // prototype completion.
    if !is_extern_prototype(proto) {
        return Err(crate::elaborate::tls_span_error(
            span,
            &format!(
                "Out-of-block method '{class_name}::{method_name}' would re-define a method that already has a body in its class (IEEE 1800-2017 §8.24)"
            ),
        ));
    }
    // Validate the body's header against the prototype before linking
    // (return type, args, direction, defaults).
    validate_extern_definition(method_name, class_name, proto, &def, resolve, span)?;
    // §8.24/§8.23: the out-of-block body replaces the prototype; default
    // values live on the prototype, so the class keeps the prototype's
    // defaults when the body omits them.
    merge_extern_defaults(proto, &mut def);
    // §8.24: the body's header must name a class's own return type through the
    // class (`C::t`). It is the same type, so keep the name the class resolves.
    if let (ClassMethodKind::Function(f), (Some(ret), _)) = (&mut def, proto_ports(proto)) {
        f.return_type = ret.clone();
    }
    Ok(def)
}

/// Extract (return_type, &ports) for a function-kind method; `None` return
/// for tasks.
fn proto_ports(kind: &ClassMethodKind) -> (Option<&DataType>, &[FunctionPort]) {
    use crate::ast::decl::ClassMethodKind as K;
    match kind {
        K::Function(f) | K::Extern(f) | K::PureVirtual(f) => (Some(&f.return_type), &f.ports),
        K::Task(t) => (None, &t.ports),
    }
}

/// LRM §6.20.3 / §8.4: any signal whose declared `type_name` resolves to a
/// known class default-initialises to 0 (the null handle) rather than X.
/// Without this, untouched class handle declarations read as X, defeating
/// `if (h == null)` and similar guards. Runs for the root module and again
/// after inlining, which is where instance-scoped handles appear.
pub fn null_init_class_handles(elab: &mut ElaboratedModule) {
    let cls_names: std::collections::HashSet<String> = elab.classes.keys().cloned().collect();
    for sig in elab.signals.values_mut() {
        if let Some(tn) = &sig.type_name {
            if cls_names.contains(tn.as_str()) {
                sig.value = Value::zero(sig.width).into();
            }
        }
    }
}

/// Link out-of-class method bodies (`function ClassName::m(); ... endfunction`)
/// into their classes, replacing the `extern` prototype with the real body.
/// Run after `inline_instantiations`, which (re)populates `elab.classes` from
/// the AST and would otherwise clobber any earlier linking. A class of an
/// instantiated module took its bodies where its copies were made
/// (`ExternBodies`).
pub fn link_extern_methods(
    elab: &mut ElaboratedModule,
    definitions: &HashMap<String, Definition>,
    unit_functions: &[crate::ast::decl::FunctionDeclaration],
    unit_tasks: &[crate::ast::decl::TaskDeclaration],
) -> Result<(), String> {
    use crate::ast::decl::{ClassMethodKind, PackageItem};
    let top = elab.name.clone();
    // Attach a single out-of-body method body to its class, replacing the
    // `extern`/`pure virtual` prototype after validating the body's header
    // against it (§8.24).
    let mut attach = |class_name: String, method_name: String, kind: ClassMethodKind, span: Span| -> Result<(), String> {
        let link_err = |m: String| Err(crate::elaborate::tls_span_error(span, &m));
        // §8.24/§8.23: `outer::inner::m` names the nested class, which is
        // registered both under its chain and its own name: attach to each.
        // The bare key may hold another class — a top-level `class inner`
        // (`pkg_scope` then renames this one `outer::inner`) or a `B::inner`
        // registered first — so attach there only when it is enclosed by
        // the same class as the chained one.
        let mut keys: Vec<String> = vec![class_name.clone()];
        if let Some((_, last)) = class_name.rsplit_once("::") {
            let enclosing = |key: &str| elab.classes.get(key).map(|c| c.enclosing.clone());
            if let Some(Some(outer)) = enclosing(&class_name)
                && enclosing(last) == Some(Some(outer))
            {
                keys.push(last.to_string());
            }
        }
        // A chained key and its bare alias (e.g. `outer::inner` and `inner`)
        // resolve to the same class when the bare name is not a separate
        // top-level class. The first key already attaches the body (and no
        // longer re-declares the prototype); skip the alias on a later key so
        // its now-bodied method is not mistaken for an illegal redefinition.
        let mut handled: std::collections::HashSet<usize> = std::collections::HashSet::new();
        for key in keys {
            let Some(shared) = elab.classes.get(&key) else {
                continue;
            };
            if !handled.insert(std::sync::Arc::as_ptr(shared) as usize) {
                continue;
            }
            // §8.24 / §26.3: imported and package-qualified spellings name
            // the same class. Preserve that identity when attaching an extern
            // body: mutating only one Arc entry leaves the other spelling's
            // prototype unlinked (including constructors reached via aliases).
            let aliases: Vec<String> = elab
                .classes
                .iter()
                .filter(|(_, cls)| std::sync::Arc::ptr_eq(cls, shared))
                .map(|(name, _)| name.clone())
                .collect();
            // Take every alias entry out first, so the class's Arc is unique
            // and `make_mut` edits it in place: cloning it per extern body
            // deep-copied the class and its methods for every body.
            let mut linked = elab.classes.remove(&key).expect("present");
            // If `make_mut` later deep-copies this Arc, the re-inserted
            // aliases point at the new allocation; remember it so a sibling
            // key sharing this class is still skipped.
            handled.insert(std::sync::Arc::as_ptr(&linked) as usize);
            for alias in aliases.iter().filter(|a| **a != key) {
                elab.classes.remove(alias);
            }
            let cls = std::sync::Arc::make_mut(&mut linked);
            let methods = std::sync::Arc::make_mut(&mut cls.methods);
            // §8.24: an out-of-block method body must complete an `extern` /
            // `pure virtual` prototype declared in the class.
            let existing = methods.get(&method_name).map(|m| m.kind.clone());
            if let Some(proto) = existing {
                let linked_kind =
                    complete_prototype(&method_name, &key, &proto, kind.clone(), &|dt| {
                        super::collections::resolve_typedef_chain(dt, &elab.typedef_types).clone()
                    }, span)?;
                if let ClassMethodKind::Function(f) = &kind
                    && let DataType::TypeReference { name: rt_name, .. } = &f.return_type
                    && !rt_name.has_scope()
                    && !rt_name.name.name.contains("::")
                    && cls.typedef_names.contains(&rt_name.name.name)
                {
                    return link_err(format!(
                        "Return type '{}' of out-of-block method '{key}::{method_name}' must be prefixed with '{key}::' (IEEE 1800-2023 §8.24)",
                        rt_name.name.name
                    ));
                }
                methods.get_mut(&method_name).expect("present").kind = linked_kind;
            } else {
                // §8.24: an out-of-block method body must have a matching
                // `extern`/`pure virtual` prototype in the class; attaching a
                // body for a method the class never declared (extern or not)
                // is an error.
                return link_err(missing_prototype(&key, &method_name));
            }
            for alias in aliases {
                elab.classes.insert(alias, linked.clone());
            }
        }
        Ok(())
    };
    for def in definitions.values() {
        // Out-of-body method definitions (`function Class::m(); ...`) appear
        // in these places depending on where the source wrote them:
        //   * `Definition::Package` items (a function inside a `package ... endpackage`),
        //   * `Definition::Module/Interface/Program` items — compilation-unit-
        //     scope (`$unit`) functions are injected into EVERY module by the
        //     driver (see lib.rs), and UVM's `uvm_sequencer::new` etc. are
        //     written this way. Scanning only packages (the old behaviour)
        //     left `$unit` out-of-body bodies unlinked, so `new`/methods kept
        //     their empty `extern` prototype and field initializers like
        //     `seq_item_export = new(...)` never ran — every handle field
        //     stayed null, surfacing as "Cannot connect to null port handle".
        //   * class bodies: the declaration scope of nested classes (#842).
        match def {
            Definition::Package(p) => {
                for item in &p.items {
                    match item {
                        PackageItem::Function(f) if f.name.has_scope() => {
                            let scope = f
                                .name
                                .scopes
                                .iter()
                                .map(|s| s.name.name.as_str())
                                .collect::<Vec<_>>()
                                .join("::");
                            attach(
                                scope,
                                f.name.name.name.clone(),
                                ClassMethodKind::Function(f.as_ref().clone()),
                                f.span,
                            )?;
                        }
                        PackageItem::Task(t) if t.name.has_scope() => {
                            let scope = t
                                .name
                                .scopes
                                .iter()
                                .map(|s| s.name.name.as_str())
                                .collect::<Vec<_>>()
                                .join("::");
                            attach(
                                scope,
                                t.name.name.name.clone(),
                                ClassMethodKind::Task(t.as_ref().clone()),
                                t.span,
                            )?;
                        }
                        PackageItem::Class(c) => {
                            let owner = nested_class_owner(Some(&p.name.name), c);
                            link_class_items(c, &owner, &mut attach)?;
                        }
                        _ => {}
                    }
                }
            }
            Definition::Module(m) => {
                link_module_items(&m.items, m.name.name == top, &mut attach)?
            }
            Definition::Interface(i) => {
                link_module_items(&i.items, i.name.name == top, &mut attach)?
            }
            Definition::Program(p) => {
                link_module_items(&p.items, p.name.name == top, &mut attach)?
            }
            Definition::Class(c) => link_class_items(c, &c.name.name, &mut attach)?,
            _ => {}
        }
    }
    // §8.24/§3.12.1: compilation-unit out-of-block definitions
    // (`function int C::foo(...); ... endfunction` at $unit scope) are
    // normally injected into a module/interface/program carrier, whose
    // items the loop above scans. In a class-only file there is no
    // carrier, so the caller passes those bodies here directly;
    // without this they were silently dropped — never linked, never
    // header-checked against the prototype.
    for f in unit_functions.iter().filter(|f| f.name.has_scope()) {
        attach(
            f.name.scope_prefix(),
            f.name.name.name.clone(),
            ClassMethodKind::Function(f.clone()),
            f.span,
        )?;
    }
    for t in unit_tasks.iter().filter(|t| t.name.has_scope()) {
        attach(
            t.name.scope_prefix(),
            t.name.name.name.clone(),
            ClassMethodKind::Task(t.clone()),
            t.span,
        )?;
    }
    Ok(())
}

/// §8.24: an `extern` method prototype must be completed by an
/// out-of-block definition in the compilation. One left unlinked after
/// [`link_extern_methods`] silently no-oped at every call (returning 0);
/// report it at elaboration instead. `pure virtual` prototypes are a
/// different kind and are not affected.
pub fn validate_extern_methods_linked(elab: &ElaboratedModule) -> Result<(), String> {
    let mut unlinked: Vec<(String, Span)> = Vec::new();
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    for (cname, cd) in &elab.classes {
        if !seen.insert(std::sync::Arc::as_ptr(cd) as usize) {
            continue;
        }
        for (mname, m) in cd.methods.iter() {
            if let ClassMethodKind::Extern(fd) = &m.kind {
                // §18.11: an invalid randomization-callback profile is
                // diagnosed by that check, which runs after elaboration;
                // reporting the missing definition first would mask it.
                let invalid_hook = matches!(mname.as_str(), "pre_randomize" | "post_randomize")
                    && !(matches!(fd.return_type, crate::ast::types::DataType::Void(_))
                        && fd.ports.is_empty()
                        && fd.strict_body_ports.is_empty());
                if !invalid_hook {
                    unlinked.push((format!("{cname}::{mname}"), fd.name.span));
                }
            }
        }
    }
    unlinked.sort_by(|a, b| a.0.cmp(&b.0));
    match unlinked.first() {
        Some((first, span)) => Err(span_error(
            elab,
            *span,
            &format!("Extern method '{first}' has no out-of-block definition (IEEE 1800-2017 §8.24)"),
        )),
        None => Ok(()),
    }
}

/// §8.23/§26.3: colliding class names have already been qualified by
/// `pkg_scope`; otherwise extend the lexical enclosing class/package.
pub(super) fn nested_class_owner(enclosing: Option<&str>, c: &ClassDeclaration) -> String {
    let name = &c.name.name;
    match enclosing {
        Some(outer) => nested_scope_name(outer, name),
        _ => name.clone(),
    }
}

/// A class-scoped name may already include its enclosing class chain but
/// omit the package prefix (`Outer::Inner` inside `pkg::Outer`). Retain the
/// longest existing overlap instead of repeating that chain.
pub(super) fn nested_scope_name(enclosing: &str, name: &str) -> String {
    let matches = |scope: &str| name == scope || name.starts_with(&format!("{scope}::"));
    if matches(enclosing) {
        return name.to_string();
    }
    for (at, _) in enclosing.match_indices("::") {
        if matches(&enclosing[at + 2..]) {
            return format!("{}::{name}", &enclosing[..at]);
        }
    }
    format!("{enclosing}::{name}")
}

/// §8.24 (#842): the enclosing class body is the declaration scope of a
/// nested class's out-of-block methods. Reuse the ordinary extern linker
/// so constructors, qualifiers and the class table's aliases stay intact.
fn link_class_items<F>(class: &ClassDeclaration, owner: &str, attach: &mut F) -> Result<(), String>
where
    F: FnMut(
        String,
        String,
        crate::ast::decl::ClassMethodKind,
        crate::ast::Span,
    ) -> Result<(), String>,
{
    let target =
        |name: &crate::ast::types::TypeName| nested_scope_name(owner, &name.scope_prefix());
    for item in &class.items {
        match item {
            ClassItem::Method(method) => match &method.kind {
                ClassMethodKind::Function(f) if f.name.has_scope() => attach(
                    target(&f.name),
                    f.name.name.name.clone(),
                    ClassMethodKind::Function(f.clone()),
                    f.span,
                )?,
                ClassMethodKind::Task(t) if t.name.has_scope() => attach(
                    target(&t.name),
                    t.name.name.name.clone(),
                    ClassMethodKind::Task(t.clone()),
                    t.span,
                )?,
                _ => {}
            },
            ClassItem::Class(inner) => {
                let inner_owner = nested_class_owner(Some(owner), inner);
                link_class_items(inner, &inner_owner, attach)?;
            }
            _ => {}
        }
    }
    Ok(())
}

/// Helper for `link_extern_methods`: scan a module/interface/program body's
/// items for out-of-body class method definitions (`ModuleItem::Function` /
/// `Task` whose name carries a `ClassName::` scope) and attach each to its
/// class. Mirrors the package-item path; `ModuleItem` and `PackageItem` wrap
/// the same `FunctionDeclaration`/`TaskDeclaration` types. Only the top's own
/// classes are linked here: those of any other definition have a copy per
/// instance, complete since it was made, and the bare name may be another's.
fn link_module_items<F>(
    items: &[crate::ast::decl::ModuleItem],
    is_top: bool,
    attach: &mut F,
) -> Result<(), String>
where
    F: FnMut(
        String,
        String,
        crate::ast::decl::ClassMethodKind,
        crate::ast::Span,
    ) -> Result<(), String>,
{
    use crate::ast::decl::{ClassMethodKind, ModuleItem};
    let own = (!is_top).then(|| ExternBodies::of(items));
    let mut seen_classes: std::collections::HashSet<&str> = std::collections::HashSet::default();
    for (at, item) in items.iter().enumerate() {
        if own.as_ref().is_some_and(|own| own.owns(at)) {
            continue;
        }
        match item {
            ModuleItem::ClassDeclaration(c) => {
                seen_classes.insert(c.name.name.as_str());
                if is_top {
                    link_class_items(c, &c.name.name, attach)?;
                }
            }
            ModuleItem::FunctionDeclaration(f) if f.name.has_scope() => {
                if is_top
                    && let Some(head) = f.name.scopes.first()
                    && !seen_classes.contains(head.name.name.as_str())
                    && items[at + 1..].iter().any(|later| {
                        matches!(
                            later,
                            ModuleItem::ClassDeclaration(c) if c.name.name == head.name.name
                        )
                    })
                {
                    return Err(crate::elaborate::tls_span_error(
                        f.span,
                        &format!(
                            "Out-of-block method '{}::{}' appears before class '{}' is declared (IEEE 1800-2023 §8.24)",
                            head.name.name, f.name.name.name, head.name.name
                        ),
                    ));
                }
                let scope = f
                    .name
                    .scopes
                    .iter()
                    .map(|s| s.name.name.as_str())
                    .collect::<Vec<_>>()
                    .join("::");
                attach(
                    scope,
                    f.name.name.name.clone(),
                    ClassMethodKind::Function(f.as_ref().clone()),
                    f.span,
                )?;
            }
            ModuleItem::TaskDeclaration(t) if t.name.has_scope() => {
                if is_top
                    && let Some(head) = t.name.scopes.first()
                    && !seen_classes.contains(head.name.name.as_str())
                    && items[at + 1..].iter().any(|later| {
                        matches!(
                            later,
                            ModuleItem::ClassDeclaration(c) if c.name.name == head.name.name
                        )
                    })
                {
                    return Err(crate::elaborate::tls_span_error(
                        t.span,
                        &format!(
                            "Out-of-block method '{}::{}' appears before class '{}' is declared (IEEE 1800-2023 §8.24)",
                            head.name.name, t.name.name.name, head.name.name
                        ),
                    ));
                }
                let scope = t
                    .name
                    .scopes
                    .iter()
                    .map(|s| s.name.name.as_str())
                    .collect::<Vec<_>>()
                    .join("::");
                attach(
                    scope,
                    t.name.name.name.clone(),
                    ClassMethodKind::Task(t.as_ref().clone()),
                    t.span,
                )?;
            }
            _ => {}
        }
    }
    Ok(())
}
