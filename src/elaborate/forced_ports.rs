//! §10.6.2, §23.3.3: an input port that a `force` or `release` names keeps
//! its own storage when a variable is on either side of the connection.
//! Such a connection is a continuous assignment from the actual to the
//! formal (§23.3.3.2), so a force on the formal overrides that assignment
//! alone. Merging the formal into the actual's storage, or reading the
//! actual in its place inside the instance, let the force freeze the actual
//! too. A port that joins two nets may collapse into one net (§23.3.3.7), so
//! it stays merged and a force on it reaches the actual.

use super::*;

/// The names that `force` and `release` statements give, as written.
#[derive(Default)]
pub(super) struct ForcedPorts {
    /// Hierarchical names (`u.c`, `top.u.c`), with selects left out. A flat
    /// name leaves out the top module, so a name matches a formal when either
    /// ends with the other. It may match ports of several instances; keeping a port's
    /// storage that no force reaches only costs a copy.
    dotted: Vec<String>,
    /// Plain names, by the definition that forces them: there they may name
    /// the definition's own port.
    local: HashMap<String, HashSet<String>>,
}

impl ForcedPorts {
    pub(super) fn collect(definitions: &HashMap<String, Definition>) -> Self {
        let mut out = Self::default();
        for (name, def) in definitions {
            match def {
                Definition::Module(_) | Definition::Interface(_) | Definition::Program(_) => {
                    out.items(name, def.items())
                }
                Definition::Class(c) => out.class(name, c),
                Definition::Package(p) => {
                    for it in &p.items {
                        match it {
                            PackageItem::Function(f) => {
                                f.items.iter().for_each(|s| out.stmt(name, s))
                            }
                            PackageItem::Task(t) => t.items.iter().for_each(|s| out.stmt(name, s)),
                            PackageItem::Class(c) => out.class(name, c),
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// The methods of a class, and of the classes nested in it, declared in
    /// `definition`.
    fn class(&mut self, definition: &str, class: &ClassDeclaration) {
        for it in &class.items {
            match it {
                ClassItem::Method(m) => match &m.kind {
                    ClassMethodKind::Function(f) => {
                        f.items.iter().for_each(|s| self.stmt(definition, s))
                    }
                    ClassMethodKind::Task(t) => {
                        t.items.iter().for_each(|s| self.stmt(definition, s))
                    }
                    ClassMethodKind::PureVirtual(_) | ClassMethodKind::Extern(_) => {}
                },
                ClassItem::Class(c) => self.class(definition, c),
                _ => {}
            }
        }
    }

    fn items(&mut self, definition: &str, items: &[ModuleItem]) {
        for it in items {
            match it {
                ModuleItem::InitialConstruct(i) => self.stmt(definition, &i.stmt),
                ModuleItem::AlwaysConstruct(a) => self.stmt(definition, &a.stmt),
                ModuleItem::FinalConstruct(f) => self.stmt(definition, &f.stmt),
                ModuleItem::AssertionItem(a) => [&a.action, &a.else_action]
                    .into_iter()
                    .flatten()
                    .for_each(|s| self.stmt(definition, s)),
                ModuleItem::FunctionDeclaration(f) => {
                    f.items.iter().for_each(|s| self.stmt(definition, s))
                }
                ModuleItem::TaskDeclaration(t) => {
                    t.items.iter().for_each(|s| self.stmt(definition, s))
                }
                ModuleItem::ClassDeclaration(c) => self.class(definition, c),
                ModuleItem::GenerateRegion(g) => self.items(definition, &g.items),
                ModuleItem::GenerateIf(g) => {
                    for (_, items) in &g.branches {
                        self.items(definition, items);
                    }
                }
                ModuleItem::GenerateFor(g) => self.items(definition, &g.items),
                ModuleItem::GenerateCase(g) => {
                    for arm in &g.arms {
                        self.items(definition, &arm.items);
                    }
                }
                _ => {}
            }
        }
    }

    fn stmt(&mut self, definition: &str, stmt: &Statement) {
        use crate::ast::stmt::ProceduralContinuous as PC;
        if let StatementKind::ProceduralContinuous(PC::Force { lvalue: e, .. } | PC::Release(e)) =
            &stmt.kind
        {
            self.target(definition, e);
        }
        super::walkers::for_each_stmt_expr_with_children(stmt, &mut |_| {}, &mut |s, _| {
            self.stmt(definition, s)
        });
    }

    fn target(&mut self, definition: &str, e: &Expression) {
        if let ExprKind::Concatenation(parts) = &e.kind {
            return parts.iter().for_each(|p| self.target(definition, p));
        }
        match dotted_name(e) {
            // Compared with a flat name that has its selects left out, so an
            // escaped segment's brackets (`u.\c[0] `) go too.
            Some(name) if name.contains('.') => {
                // The head may be the module's own aggregate port.
                let name = without_selects(&name).into_owned();
                if let Some((head, _)) = name.split_once('.') {
                    self.local.entry(definition.to_string()).or_default().insert(head.into());
                }
                self.dotted.push(name)
            }
            Some(name) => {
                let ports = self.local.entry(definition.to_string()).or_default();
                ports.insert(name);
            }
            None => {}
        }
    }

    /// Whether a force may name input `port` of an instance of `definition`,
    /// whose flat name is `formal`.
    pub(super) fn names(&self, definition: &str, formal: &str, port: &str) -> bool {
        if self.dotted.is_empty() && self.local.is_empty() {
            return false;
        }
        let ends_with = |name: &str, tail: &str| {
            name.strip_suffix(tail)
                .is_some_and(|head| head.is_empty() || head.ends_with('.'))
        };
        let formal = without_selects(formal);
        let formal = formal.as_ref();
        self.local
            .get(definition)
            .is_some_and(|ports| ports.contains(port))
            || self
                .dotted
                .iter()
                .any(|d| {
                    // A select of a struct member also names the port.
                    let mut target = d.as_str();
                    loop {
                        if ends_with(formal, target) || ends_with(target, formal) {
                            return true;
                        }
                        let Some((base, _)) = target.rsplit_once('.') else { return false };
                        if !base.contains('.') { return false; }
                        target = base;
                    }
                })
    }
}

/// `a.b.c` for an identifier or member chain, with its selects left out:
/// a force through a generate block or an instance array (`g[i].u.c`) may
/// name the port of any of its elements, and one on a select of a port
/// (`u.v[1]`) names the port.
fn dotted_name(e: &Expression) -> Option<String> {
    match &e.kind {
        ExprKind::Ident(h) => Some(
            h.path
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join("."),
        ),
        ExprKind::MemberAccess(access) => Some(format!(
            "{}.{}",
            dotted_name(&access.expr)?,
            access.member.name
        )),
        ExprKind::Index { expr, .. } => dotted_name(expr),
        ExprKind::RangeSelect(sel) => dotted_name(&sel.expr),
        _ => None,
    }
}

/// A name with its brackets left out (`g[1].u.c` is `g.u.c`). Both sides of
/// a comparison go through it, so an escaped name's brackets drop out alike.
fn without_selects(name: &str) -> std::borrow::Cow<'_, str> {
    if !name.contains('[') {
        return std::borrow::Cow::Borrowed(name);
    }
    let mut out = String::with_capacity(name.len());
    let mut depth = 0usize;
    for ch in name.chars() {
        match ch {
            '[' => depth += 1,
            ']' => depth = depth.saturating_sub(1),
            _ if depth == 0 => out.push(ch),
            _ => {}
        }
    }
    std::borrow::Cow::Owned(out)
}

impl InlineCache {
    /// Whether the formal `formal` of `port` on an instance of `definition`,
    /// connected to `actual`, keeps its own storage instead of taking its
    /// actual's: across a UPF isolation boundary, or as an input port that a
    /// force may name, with a variable on either side.
    pub(super) fn own_storage(
        &self,
        elab: &ElaboratedModule,
        definition: &str,
        formal: &str,
        port: &str,
        direction: Option<&PortDirection>,
        actual: &Expression,
    ) -> bool {
        self.isolated_ports.contains(formal)
            || (direction == Some(&PortDirection::Input)
                && self.forced_ports.names(definition, formal, port)
                && !joins_nets(elab, formal, actual))
    }
}

/// §23.3.3.7: only a whole net can share one storage slot with a
/// forced formal. A select or concatenation needs a separate target.
fn joins_nets(elab: &ElaboratedModule, formal: &str, actual: &Expression) -> bool {
    matches!(&actual.kind, ExprKind::Ident(h) if h.path.iter().all(|s| s.selects.is_empty()))
        && is_net_name(elab, formal) && is_net_lvalue(actual, &|n| is_net_name(elab, n))
}
