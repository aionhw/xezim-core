//! §8.3 / §23.6: module-instance class names belong to their lexical scope.

use super::*;

/// Retain scoped-member shape while rebasing the owner of `C#(...)`.
/// Flattening only the owner produces a hybrid package path that the
/// specialization value reader cannot interpret as a static property.
pub(super) fn specialized_receiver(
    e: &Expression,
    prefix: &str,
    bindings: &HashMap<String, Expression>,
    local_names: &std::collections::HashSet<String>,
    interfaces: &HashMap<String, String>,
) -> Expression {
    if let ExprKind::MemberAccess(bx_member_access) = &e.kind {let (expr, member) = (&bx_member_access.expr, &bx_member_access.member);
        Expression::new(
            ExprKind::MemberAccess(Box::new(MemberAccessData {
                scoped: bx_member_access.scoped,
                expr: Box::new(specialized_receiver(
                    expr,
                    prefix,
                    bindings,
                    local_names,
                    interfaces,
                )),
                member: member.clone(),
            })),
            e.span,
        )
    } else {
        rewrite_expr_impl(e, prefix, bindings, local_names, interfaces).into_owned()
    }
}

/// §8.25, §23.10: the arguments of a `C#(...)` written in a module instance
/// name that instance's parameters. Qualify each name the instance declares
/// as an expression reference to it is qualified, so instances with
/// different parameter values name different specializations (a bare `W`
/// resolved to one instance's value for every instance). Named-argument
/// labels (`.W(`), scoped names (`p::N`, `C::N`), literals and strings keep
/// their spelling.
/// The instance's type parameters and typedefs are replaced by the types they
/// are bound to (`type_arg_key`): their names mean nothing outside it.
pub(super) fn spec_args_text(
    text: &str,
    prefix: &str,
    bindings: &HashMap<String, Expression>,
    local_names: &std::collections::HashSet<String>,
) -> String {
    let qualifies = !prefix.is_empty() && !local_names.is_empty();
    if !qualifies && bindings.is_empty() {
        return text.to_string();
    }
    let b = text.as_bytes();
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'$';
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    let mut virtual_type = false;
    while i < b.len() {
        let c = b[i];
        let start = i;
        if c == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' {
                i += if b[i] == b'\\' { 2 } else { 1 };
            }
            i = (i + 1).min(b.len());
        } else if c == b'\'' || c.is_ascii_digit() || c == b'$' {
            // A based literal (`8'hFF`, `'1`), a number, a system name.
            i += 1;
            while i < b.len() && (ident(b[i]) || b[i] == b'\'') {
                i += 1;
            }
        } else if c.is_ascii_alphabetic() || c == b'_' {
            while i < b.len() && ident(b[i]) {
                i += 1;
            }
            let tok = &text[start..i];
            let before = text[..start].trim_end();
            let after = text[i..].trim_start();
            // §25.9 / §3.13: the name after `virtual [interface]` is
            // an interface TYPE, even when an instance has the same name.
            // Its parameter expressions still refer to the module scope.
            let interface_type = virtual_type && tok != "interface";
            virtual_type = tok == "virtual" || (virtual_type && tok == "interface");
            let own_name = !interface_type
                && !before.ends_with('.')
                && !before.ends_with("::")
                && !after.starts_with("::");
            if own_name
                && let Some(bound) = bindings.get(&type_arg_key(tok))
            {
                out.push_str(&argument_text(bound));
                continue;
            }
            if own_name && qualifies && local_names.contains(tok) {
                out.push_str(prefix);
                out.push_str(tok);
                continue;
            }
        } else {
            i += text[i..].chars().next().map_or(1, char::len_utf8);
        }
        out.push_str(&text[start..i]);
    }
    out
}

/// The key that binds the type name `name` of an instance to its type, as a
/// `TypeLiteral`, where the name is an argument of a class specialization.
fn type_arg_key(name: &str) -> String {
    format!("\0type\0{name}")
}

/// §6.20.3, §8.25, §23.10: the types that the type parameters and typedefs
/// `names` of the instance `prefix` are bound to, under `type_arg_key`. A
/// specialization is named by its arguments, and two instances of a module
/// bind one name to two types. A built-in type is spelled out, so that every
/// spelling of it names one specialization; any other keeps the name of its
/// declaration.
pub(super) fn instance_type_args<'a>(
    names: impl Iterator<Item = &'a String>,
    prefix: &str,
    params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
) -> HashMap<String, Expression> {
    let mut found = HashMap::default();
    for name in names {
        let key = cat2(prefix, name);
        // A type parameter is bound to its bare name while the instance is
        // elaborated, and to its scoped one after.
        let Some(bound) = [&key, name].into_iter().find(|k| elab.typedef_types.contains_key(*k))
        else {
            continue;
        };
        if elab.typedef_unpacked_dims.get(bound).is_some_and(|d| !d.is_empty()) {
            continue;
        }
        let mut dt = resolve_typedef_chain_packed(&elab.typedef_types[bound], &elab.typedef_types);
        // `typedef T tt;` names the instance's `T`, bound to its bare name.
        if let DataType::TypeReference { name, dimensions, type_args, .. } = &dt
            && !name.has_scope()
            && dimensions.is_empty()
            && type_args.is_empty()
            && let Some(own) = name.name.name.strip_prefix(prefix)
            && let Some(target) = elab.typedef_types.get(own)
        {
            dt = resolve_typedef_chain_packed(target, &elab.typedef_types);
        }
        lsdd_data_type(&mut dt, params);
        if matches!(dt, DataType::Struct(_) | DataType::Enum(_)) {
            dt = DataType::TypeReference {
                name: Box::new(crate::ast::types::TypeName {
                    scopes: Vec::new(),
                    name: crate::ast::Identifier { name: key, span: Span::dummy() },
                    span: Span::dummy(),
                    bound: Default::default(),
                }),
                dimensions: Vec::new(),
                type_args: Vec::new(),
                span: Span::dummy(),
            };
        }
        if data_type_to_spec_fragment(&dt).is_none() {
            continue;
        }
        let literal = Expression::new(ExprKind::TypeLiteral(Box::new(dt)), Span::dummy());
        found.insert(type_arg_key(name), literal);
    }
    found
}

/// The type of a typedef of the instance `prefix` with the arguments of its
/// class specialization bound; None when it has none to bind.
pub(super) fn bind_typedef_args<'a>(
    dt: &DataType,
    names: impl Iterator<Item = &'a String>,
    prefix: &str,
    params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
) -> Option<DataType> {
    let DataType::TypeReference { type_args, .. } = dt else {
        return None;
    };
    if type_args.is_empty() {
        return None;
    }
    let bindings = instance_type_args(names, prefix, params, elab);
    let args: Vec<_> = type_args
        .iter()
        .map(|a| {
            bind_type_arg(a, &bindings)
                .or_else(|| string_args::literal(a, params, &|_| false))
                .or_else(|| folded_value(a, params))
        })
        .collect();
    if args.iter().all(Option::is_none) {
        return None;
    }
    let mut dt = dt.clone();
    if let DataType::TypeReference { type_args, .. } = &mut dt {
        for (arg, bound) in type_args.iter_mut().zip(args) {
            if let Some(bound) = bound {
                *arg = bound;
            }
        }
    }
    Some(dt)
}

/// The value argument `e` (`W + 1`) as the number it is in the instance whose
/// parameters are `params`; None for a name, which is looked up as it stands,
/// and for a literal or a type.
fn folded_value(e: &Expression, params: &HashMap<String, Value>) -> Option<Expression> {
    let value = match &e.kind {
        ExprKind::NamedArg(named) => named.expr.as_ref()?,
        _ => e,
    };
    matches!(
        value.kind,
        ExprKind::Binary { .. }
            | ExprKind::Unary { .. }
            | ExprKind::Paren(_)
            | ExprKind::Conditional { .. }
            | ExprKind::SystemCall(_)
            | ExprKind::Call(_)
    )
    .then(|| fold_class_param_arg(e, params))
}

/// The type argument `e` of a specialization with the names that `bindings`
/// binds replaced by their types; see `instance_type_args`.
pub(super) fn bind_type_arg(
    e: &Expression,
    bindings: &HashMap<String, Expression>,
) -> Option<Expression> {
    match &e.kind {
        ExprKind::NamedArg(named) => {
            let bound = bind_type_arg(named.expr.as_ref()?, bindings)?;
            Some(Expression::new(
                ExprKind::NamedArg(Box::new(NamedArgData {
                    name: named.name.clone(),
                    expr: Some(Box::new(bound)),
                })),
                e.span,
            ))
        }
        ExprKind::Paren(inner) => bind_type_arg(inner, bindings),
        ExprKind::Ident(h) if h.root.is_none() => {
            let [segment] = h.path.as_slice() else {
                return None;
            };
            let bound = segment
                .selects
                .is_empty()
                .then(|| bindings.get(&type_arg_key(&segment.name.name)))??;
            Some(type_argument(bound))
        }
        ExprKind::TypeLiteral(dt) => {
            let dt = bind_type(dt, bindings)?;
            Some(type_argument(&Expression::new(ExprKind::TypeLiteral(Box::new(dt)), e.span)))
        }
        _ => None,
    }
}

/// The type `bound` as the parser spells it as an argument: a class is an
/// expression, with its own arguments.
fn type_argument(bound: &Expression) -> Expression {
    match &bound.kind {
        ExprKind::TypeLiteral(dt) => receiver(dt).unwrap_or_else(|| bound.clone()),
        _ => bound.clone(),
    }
}

/// `bind_type_arg` of a type: a name with its packed dimensions in front of
/// those of the type it is bound to.
fn bind_type(dt: &DataType, bindings: &HashMap<String, Expression>) -> Option<DataType> {
    let DataType::TypeReference { name, dimensions, type_args, .. } = dt else {
        return None;
    };
    if name.has_scope() || !type_args.is_empty() {
        return None;
    }
    let ExprKind::TypeLiteral(bound) = &bindings.get(&type_arg_key(&name.name.name))?.kind else {
        return None;
    };
    let mut bound = (**bound).clone();
    if !dimensions.is_empty() {
        match &mut bound {
            DataType::IntegerVector { dimensions: own, .. }
            | DataType::TypeReference { dimensions: own, .. } => {
                own.splice(0..0, dimensions.iter().cloned());
            }
            _ => return None,
        }
    }
    Some(bound)
}

fn receiver_text(e: &Expression) -> Option<String> {
    match &e.kind {
        ExprKind::Ident(bx_ident) if (&**bx_ident).root.is_none() && (&**bx_ident).path.iter().all(|p| p.selects.is_empty()) => { let h = &**bx_ident;
            Some(
                h.path
                    .iter()
                    .map(|p| p.name.name.as_str())
                    .collect::<Vec<_>>()
                    .join("::"),
            )
        }
        ExprKind::MemberAccess(bx_member_access1) => {let (expr, member) = (&bx_member_access1.expr, &bx_member_access1.member);
            Some(format!("{}::{}", receiver_text(expr)?, member.name))
        }
        ExprKind::Specialization(bx_specialization) => { let (base, type_args_text) = (&bx_specialization.base, &bx_specialization.type_args_text); Some(format!("{}#({})", receiver_text(base)?, type_args_text)) },
        _ => None,
    }
}

/// §6.20.3: expression parsing keeps `C#(...)` as a specialization node.
/// Reparse only that uncommon override shape in a type context, preserving
/// builtin type arguments, named arguments and package/nested qualifiers.
pub(super) fn type_override(e: &Expression) -> Option<DataType> {
    let text = receiver_text(e)?;
    if !text.contains("#(") {
        return None;
    }
    let source = format!("module __type_override; typedef {text} __bound_type; endmodule");
    let parsed = crate::parse(&source);
    if !parsed.errors.is_empty() {
        return None;
    }
    let crate::ast::Description::Module(module) = parsed.source.descriptions.into_iter().next()?
    else {
        return None;
    };
    module.items.into_iter().find_map(|item| match item {
        ModuleItem::TypedefDeclaration(t) => Some(t.data_type),
        _ => None,
    })
}

fn argument_text(e: &Expression) -> String {
    if let ExprKind::TypeLiteral(dt) = &e.kind {
        if let Some(receiver) = receiver(dt) {
            if let Some(text) = receiver_text(&receiver) {
                return text;
            }
        }
        if let Some(text) = data_type_to_spec_fragment(dt) {
            return text;
        }
    }
    expr_to_arg_string(e)
}

/// §6.20.3 / §8.23: preserve the class specialization when a module type
/// parameter becomes a scoped receiver in an inlined subroutine or process.
pub(super) fn receiver(dt: &DataType) -> Option<Expression> {
    let DataType::TypeReference {
        name, type_args, ..
    } = dt
    else {
        return None;
    };
    let mut result = None;
    for (name, args) in name
        .scopes
        .iter()
        .map(|s| (&s.name, &s.type_args))
        .chain(std::iter::once((&name.name, type_args)))
    {
        let base = if let Some(expr) = result {
            Expression::new(
                ExprKind::MemberAccess(Box::new(MemberAccessData {
                    expr: Box::new(expr),
                    member: name.clone(),
                    scoped: true,
                })),
                name.span,
            )
        } else {
            make_ident_expr(&name.name)
        };
        result = Some(if args.is_empty() {
            base
        } else {
            Expression::new(
                ExprKind::Specialization(Box::new(SpecializationData {
                    base: Box::new(base),
                    type_args_text: args.iter().map(argument_text).collect::<Vec<_>>().join(","),
                })),
                name.span,
            )
        });
    }
    result
}

fn target<'a>(
    name: &str,
    prefix: &str,
    bindings: &'a HashMap<String, Expression>,
) -> Option<&'a str> {
    let ExprKind::Ident(h) = &bindings.get(name)?.kind else {
        return None;
    };
    let [segment] = h.path.as_slice() else {
        return None;
    };
    (h.root.is_none()
        && segment.selects.is_empty()
        && segment.name.name.strip_prefix(prefix) == Some(name))
    .then_some(segment.name.name.as_str())
}

pub(super) fn data_type(
    dt: &DataType,
    prefix: &str,
    bindings: &HashMap<String, Expression>,
) -> DataType {
    match dt {
        DataType::TypeReference {
            name,
            dimensions,
            type_args,
            span,
        } => {
            let mut name = name.clone();
            if let Some(scope) = name.scopes.first_mut() {
                if let Some(to) = target(&scope.name.name, prefix, bindings) {
                    scope.name.name = to.to_string();
                }
            } else if let Some(to) = target(&name.name.name, prefix, bindings) {
                name.name.name = to.to_string();
            }
            DataType::TypeReference {
                name,
                dimensions: dimensions.clone(),
                type_args: type_args
                    .iter()
                    .map(|a| bind_type_arg(a, bindings).unwrap_or_else(|| a.clone()))
                    .collect(),
                span: *span,
            }
        }
        DataType::Struct(s) => {
            let mut s = s.clone();
            for member in &mut s.members {
                member.data_type = data_type(&member.data_type, prefix, bindings);
            }
            DataType::Struct(s)
        }
        DataType::Enum(e) => {
            let mut e = e.clone();
            if let Some(base) = &e.base_type {
                e.base_type = Some(Box::new(data_type(base, prefix, bindings)));
            }
            DataType::Enum(e)
        }
        _ => dt.clone(),
    }
}

/// §23.9: a nearer declaration of `name` hides it and every block key it
/// heads (`name.k`, `name[0].k`).
fn hide(bindings: &mut HashMap<String, Expression>, name: &str) {
    bindings.retain(|k, _| k.split(['.', '[']).next() != Some(name));
    bindings.remove(&type_arg_key(name));
}

pub(super) fn class(
    cd: &ClassDeclaration,
    prefix: &str,
    bindings: &HashMap<String, Expression>,
) -> ClassDeclaration {
    let mut result = cd.clone();
    result.name.name = cat2(prefix, &cd.name.name);
    // §8.25: a class parameter shadows an enclosing class with the same name.
    let mut bindings = bindings.clone();
    for parameter in &cd.params {
        match &parameter.kind {
            ParameterKind::Type { assignments } => {
                for a in assignments {
                    hide(&mut bindings, &a.name.name);
                }
            }
            ParameterKind::Data { assignments, .. } => {
                for a in assignments {
                    hide(&mut bindings, &a.name.name);
                }
            }
        }
    }
    let bindings = &bindings;
    let empty_names = std::collections::HashSet::new();
    let empty_interfaces = HashMap::default();
    let bind_expr = |e: &Expression, bindings: &HashMap<String, Expression>| {
        rewrite_expr(e, "", bindings, &empty_names, &empty_interfaces)
    };
    // §8.25, §23.9: a default of the header is read where the class is
    // declared, like the arguments of its base.
    let bind_header_type = |dt: &DataType, bindings: &HashMap<String, Expression>| {
        bind_type(dt, bindings).unwrap_or_else(|| data_type(dt, prefix, bindings))
    };
    for parameter in &mut result.params {
        match &mut parameter.kind {
            ParameterKind::Type { assignments } => {
                for a in assignments {
                    a.init = a.init.as_ref().map(|dt| bind_header_type(dt, bindings));
                }
            }
            ParameterKind::Data { data_type: dt, assignments } => {
                *dt = bind_header_type(dt, bindings);
                for a in assignments {
                    a.init = a.init.as_ref().map(|e| bind_expr(e, bindings));
                }
            }
        }
    }
    if let Some(base) = &mut result.extends {
        for arg in &mut base.args {
            *arg = match &*arg {
                ParamValue::Type(dt) => ParamValue::Type(bind_header_type(dt, bindings)),
                ParamValue::Expr(e) => match bind_type_arg(e, bindings) {
                    Some(Expression { kind: ExprKind::TypeLiteral(dt), .. }) => ParamValue::Type(*dt),
                    Some(bound) => ParamValue::Expr(bound),
                    None => ParamValue::Expr(bind_expr(e, bindings)),
                },
            };
        }
        if base.scopes.is_empty() {
            if let Some(to) = target(&base.name.name, prefix, bindings) {
                base.name.name = to.to_string();
            } else if let Some(ExprKind::TypeLiteral(dt)) =
                bindings.get(&type_arg_key(&base.name.name)).map(|e| &e.kind)
            {
                if let DataType::TypeReference { name, type_args, .. } = dt.as_ref() {
                    base.scopes = name.scopes.iter().map(|s| s.name.clone()).collect();
                    base.name = name.name.clone();
                    if base.args.is_empty() && !type_args.is_empty() {
                        base.args = type_args
                            .iter()
                            .map(|a| match &a.kind {
                                ExprKind::TypeLiteral(inner) => ParamValue::Type((**inner).clone()),
                                _ => ParamValue::Expr(a.clone()),
                            })
                            .collect();
                    }
                }
            }
        } else if let Some(scope) = base.scopes.first_mut() {
            if let Some(to) = target(&scope.name, prefix, bindings) {
                scope.name = to.to_string();
            }
        }
    }
    // Body-local types shadow module types, just as class parameters do.
    // Their unqualified spellings are resolved by the class context.
    let outer_bindings = bindings;
    let mut body_bindings = outer_bindings.clone();
    for item in &cd.items {
        match item {
            ClassItem::Typedef(t) => {
                hide(&mut body_bindings, &t.name.name);
            }
            ClassItem::Nettype(t) => {
                hide(&mut body_bindings, &t.name.name);
            }
            ClassItem::Class(c) => {
                hide(&mut body_bindings, &c.name.name);
            }
            // §8.3: a property hides a block's data of its name (`cfg.depth`).
            ClassItem::Property(p) => {
                for d in &p.declarators {
                    hide(&mut body_bindings, &d.name.name);
                }
            }
            _ => {}
        }
    }
    let bindings = &body_bindings;
    for item in &mut result.items {
        match item {
            ClassItem::Parameter(p) => {
                if let ParameterKind::Data { data_type: dt, assignments } = &mut p.kind {
                    *dt = bind_header_type(dt, bindings);
                    for a in assignments {
                        a.init = a.init.as_ref().map(|e| bind_expr(e, bindings));
                    }
                }
            }
            ClassItem::Property(p) => {
                p.data_type = data_type(&p.data_type, prefix, bindings);
                for d in &mut p.declarators {
                    if let Some(e) = &d.init {
                        d.init = Some(Box::new(rewrite_expr(
                            e,
                            "",
                            bindings,
                            &empty_names,
                            &empty_interfaces,
                        )));
                    }
                }
            }
            ClassItem::Typedef(t) => t.data_type = data_type(&t.data_type, prefix, outer_bindings),
            ClassItem::Nettype(n) => n.data_type = data_type(&n.data_type, prefix, outer_bindings),
            ClassItem::Method(m) => {
                let (ports, body) = match &mut m.kind {
                    ClassMethodKind::Function(f)
                    | ClassMethodKind::Extern(f)
                    | ClassMethodKind::PureVirtual(f) => {
                        f.return_type = data_type(&f.return_type, prefix, bindings);
                        (&mut f.ports, &mut f.items)
                    }
                    ClassMethodKind::Task(t) => (&mut t.ports, &mut t.items),
                };
                let mut method_bindings = bindings.clone();
                for port in ports {
                    port.data_type = data_type(&port.data_type, prefix, bindings);
                    hide(&mut method_bindings, &port.name.name);
                    if let Some(e) = &port.default {
                        port.default = Some(Box::new(rewrite_expr(
                            e,
                            "",
                            bindings,
                            &empty_names,
                            &empty_interfaces,
                        )));
                    }
                }
                for name in stmt_list_declared_names(body) {
                    hide(&mut method_bindings, name);
                }
                // §8.3/§13.4: rewrite from the shared source directly. Mutating
                // the cloned body first would copy every statement before the
                // rewriter builds a second copy.
                *body = crate::ast::cache::without_scope_caches(|| body.iter().map(|s| {
                    // Prefix only class aliases, keeping existing ownership
                    // rules for ordinary method locals and module variables.
                    rewrite_stmt(s, prefix, &method_bindings, &empty_names, &empty_interfaces)
                }).collect());
            }
            _ => {}
        }
    }
    result
}

/// §6.20.3, §8.13, §23.10: the base of a class can be a type parameter of the
/// module, whose type in this instance is registered as `prefix` + name.
pub(super) fn bind_base_type_param(
    class: &mut ClassDeclaration,
    prefix: &str,
    typedefs: &HashMap<String, DataType>,
) {
    let Some(base) = &mut class.extends else {
        return;
    };
    let bound = cat2(prefix, &base.name.name);
    if !base.scopes.is_empty() || !typedefs.contains_key(&bound) {
        return;
    }
    // §8.25, §23.9: a parameter of the class hides the module's.
    let mut own = HashSet::default();
    for decl in &class.params {
        decl_param_names(decl, &mut own);
    }
    if !own.contains(&base.name.name) {
        base.name.name = bound;
    }
}

/// §8.3, §23.9: a class declared by an instance sizes its members in
/// that instance's parameter scope. Keep the class's own parameters for
/// specialization while substituting references to the enclosing scope.
pub(super) fn bind_enclosing_dimensions(
    class: &mut ClassDeclaration,
    parameters: &HashMap<String, Value>,
) {
    let mut shadowed = HashSet::default();
    for decl in &class.params {
        decl_param_names(decl, &mut shadowed);
    }
    for item in &class.items {
        match item {
            ClassItem::Parameter(decl) => decl_param_names(decl, &mut shadowed),
            ClassItem::Typedef(decl) => { shadowed.insert(decl.name.name.clone()); }
            _ => {}
        }
    }
    let values: HashMap<_, _> = parameters.iter()
        .filter(|(name, _)| !shadowed.contains(*name))
        .filter_map(|(name, value)| Some((name.clone(), const_value_literal(value, Span::dummy())?)))
        .collect();
    if values.is_empty() {
        return;
    }
    let names = std::collections::HashSet::new();
    let interfaces = HashMap::default();
    let seen: HashMap<String, Value> = parameters
        .iter()
        .filter(|(name, _)| values.contains_key(*name))
        .map(|(name, value)| (name.clone(), value.clone()))
        .collect();
    // A dimension folds to a number, so that `logic [W-1:0]` and the vector
    // it stands for name one specialization.
    let bind_type = |dt: &DataType| {
        let mut dt = dt.clone();
        lsdd_data_type(&mut dt, &seen);
        rewrite_data_type_genvar(&dt, &values, &names, &interfaces)
    };
    // §6.20.2, §8.25: the constants of the class read the enclosing ones; a
    // string keeps its name, whose value alone has a type.
    let bind_param = |decl: &mut ParameterDeclaration| match &mut decl.kind {
        ParameterKind::Data { data_type, assignments } => {
            let string = matches!(data_type, DataType::Simple { kind: SimpleType::String, .. });
            *data_type = bind_type(data_type);
            for a in assignments {
                a.dimensions =
                    rewrite_unpacked_dims_genvar(&a.dimensions, &values, &names, &interfaces);
                if !string {
                    a.init = a.init.as_ref()
                        .map(|e| rewrite_expr(e, "", &values, &names, &interfaces));
                }
            }
        }
        ParameterKind::Type { assignments } => {
            for a in assignments {
                a.init = a.init.as_ref().map(&bind_type);
            }
        }
    };
    class.params.iter_mut().for_each(&bind_param);
    if let Some(base) = &mut class.extends {
        for arg in &mut base.args {
            *arg = match &*arg {
                ParamValue::Type(dt) => ParamValue::Type(bind_type(dt)),
                ParamValue::Expr(e) => {
                    ParamValue::Expr(rewrite_expr(e, "", &values, &names, &interfaces))
                }
            };
        }
    }
    for item in &mut class.items {
        match item {
            ClassItem::Parameter(decl) => bind_param(decl),
            // §8.23: signatures capture the same enclosing parameters as properties.
            ClassItem::Method(method) => {
                let ports = match &mut method.kind {
                    ClassMethodKind::Function(f) | ClassMethodKind::Extern(f)
                    | ClassMethodKind::PureVirtual(f) => {
                        f.return_type = bind_type(&f.return_type);
                        &mut f.ports
                    }
                    ClassMethodKind::Task(t) => &mut t.ports,
                };
                for port in ports {
                    port.data_type = bind_type(&port.data_type);
                    port.dimensions = rewrite_unpacked_dims_genvar(
                        &port.dimensions, &values, &names, &interfaces,
                    );
                }
            }
            ClassItem::Property(prop) => {
                prop.data_type = rewrite_data_type_genvar(&prop.data_type, &values, &names, &interfaces);
                for decl in &mut prop.declarators {
                    decl.dimensions = rewrite_unpacked_dims_genvar(
                        &decl.dimensions, &values, &names, &interfaces,
                    );
                }
            }
            ClassItem::Typedef(decl) => {
                decl.data_type = rewrite_data_type_genvar(&decl.data_type, &values, &names, &interfaces);
                decl.dimensions = rewrite_unpacked_dims_genvar(
                    &decl.dimensions, &values, &names, &interfaces,
                );
            }
            _ => {}
        }
    }
}
