//! IEEE 1800-2023 §33.4: apply a configuration before elaboration.
//!
//! `-s cfg` names a configuration. Its design statement gives the tops, and
//! its rules rebind instances (`instance top.u1 use alt;`, `cell sub use
//! alt;`) and set their parameters (`use #(.W(8))`, §33.4.3). Every
//! definition lives in the one library `work` (no library map, §33.3), so a
//! library name other than `work` is an error and `liblist` changes nothing.
//!
//! Elaboration reads one definition per name, so the pass rewrites the
//! instantiations of the design. A definition whose instances end up with
//! different bindings is copied under a new name for each other binding.

use crate::ast::config::*;
use crate::ast::decl::{
    ModuleInstantiation, ModuleItem, ParamConnection, ParamValue, ParameterDeclaration,
    ParameterKind,
};
use crate::ast::expr::{ExprKind, Expression};
use crate::ast::{Description, Identifier};
use std::collections::{BTreeSet, HashMap};

/// The only library: every source file maps into it.
const WORK: &str = "work";

/// Apply the configuration that `top` names, if it names one. Returns the
/// top to elaborate in its place: its design cell, or the multi-top
/// wrapper when the design statement names several cells. Configurations
/// are removed from `descs` either way.
pub(crate) fn apply(
    descs: &mut Vec<Description>,
    top: Option<&str>,
) -> Result<Option<String>, String> {
    let mut configs: HashMap<String, ConfigDeclaration> = HashMap::new();
    let mut kept = Vec::with_capacity(descs.len());
    for d in descs.drain(..) {
        match d {
            Description::Config(c) => {
                configs.insert(c.name.name.clone(), c);
            }
            d => kept.push(d),
        }
    }
    *descs = kept;
    if top == Some(crate::MULTI_TOP_WRAPPER) {
        reject_config_among_tops(descs, &configs)?;
    }
    let Some(cfg) = top.and_then(|t| configs.get(t)) else {
        let mut unused: Vec<&String> = configs.keys().collect();
        unused.sort();
        for name in unused {
            eprintln!(
                "[xezim][warning] configuration '{name}' is not applied: name it with -s to \
                 select the design it configures (IEEE 1800-2023 §33.4)"
            );
        }
        return Ok(None);
    };
    let mut ordered: Vec<_> = configs.values().collect();
    ordered.sort_by_key(|c| &c.name.name);
    for c in ordered {
        check(c)?;
    }
    let mut binder = Binder::new(descs, &configs);
    let mut tops = Vec::new();
    for cell in &cfg.design {
        let name = &cell.cell.name;
        if !binder.defs.contains_key(name) {
            let what = if configs.contains_key(name) {
                "is a configuration"
            } else {
                "is not a module"
            };
            return Err(format!(
                "configuration '{}': design cell '{name}' {what} (IEEE 1800-2023 §33.4.1.1)",
                cfg.name.name
            ));
        }
        let scope = Scope {
            cfg,
            offset: 0,
            root: name,
        };
        let top_params = binder.top_params(cfg, name)?;
        let key = binder.plan(name, &[Some(name.clone())], scope, &top_params)?;
        tops.push((name.clone(), key));
    }
    binder.warn_unused(cfg);
    let names = binder.materialize(descs);
    let resolved: Vec<(String, String)> = tops
        .iter()
        .map(|(cell, key)| (cell.clone(), names[&(cell.clone(), key.clone())].clone()))
        .collect();
    if let [(_, only)] = resolved.as_slice() {
        return Ok(Some(only.clone()));
    }
    let cells: Vec<String> = resolved.iter().map(|(cell, _)| cell.clone()).collect();
    let mut wrapper = crate::make_multi_top_wrapper(&cells);
    for item in wrapper.items.iter_mut() {
        if let ModuleItem::ModuleInstantiation(mi) = item
            && let Some((_, def)) = resolved.iter().find(|(c, _)| *c == mi.module_name.name)
        {
            mi.module_name.name = def.clone();
        }
    }
    descs.push(Description::Module(wrapper));
    Ok(Some(crate::MULTI_TOP_WRAPPER.to_string()))
}

/// Several `-s` tops arrive as a wrapper module that instantiates each. A
/// configuration among them is not applied, so say how to name the tops.
fn reject_config_among_tops(
    descs: &[Description],
    configs: &HashMap<String, ConfigDeclaration>,
) -> Result<(), String> {
    let Some((_, items)) = descs
        .iter()
        .find(|d| def_name(d) == Some(crate::MULTI_TOP_WRAPPER))
        .and_then(def_parts)
    else {
        return Ok(());
    };
    let modules: BTreeSet<&str> = descs.iter().filter_map(def_name).collect();
    for item in items {
        if let ModuleItem::ModuleInstantiation(mi) = item
            && configs.contains_key(&mi.module_name.name)
            && !modules.contains(mi.module_name.name.as_str())
        {
            return Err(format!(
                "configuration '{}' is named with other tops; name it alone with -s and list                  the other tops in its design statement (IEEE 1800-2023 §33.4.1.1)",
                mi.module_name.name
            ));
        }
    }
    Ok(())
}

/// The rule checks that need no design (§33.4.1).
fn check(c: &ConfigDeclaration) -> Result<(), String> {
    let cfg = &c.name.name;
    let library = |lib: Option<&Identifier>| -> Result<(), String> {
        match lib {
            Some(l) if l.name != WORK => Err(format!(
                "configuration '{cfg}': library '{}' is not known; xezim maps every source \
                 file into the library 'work' and reads no library map (IEEE 1800-2023 §33.3)",
                l.name
            )),
            _ => Ok(()),
        }
    };
    if c.design.is_empty() {
        return Err(format!(
            "configuration '{cfg}': the design statement names no cell (IEEE 1800-2023 §33.4.1.1)"
        ));
    }
    for cell in &c.design {
        library(cell.library.as_ref())?;
    }
    let mut default_liblists = 0;
    for rule in &c.rules {
        if let ConfigSelector::Cell(cell) = &rule.selector {
            library(cell.library.as_ref())?;
            if cell.library.is_some() && matches!(rule.expansion, ConfigExpansion::Liblist(_)) {
                return Err(format!(
                    "configuration '{cfg}': a cell clause with a library name takes no liblist \
                     (IEEE 1800-2023 §33.4.1.4)"
                ));
            }
        }
        match &rule.expansion {
            ConfigExpansion::Liblist(libs) => {
                for l in libs {
                    library(Some(l))?;
                }
                if matches!(rule.selector, ConfigSelector::Default) {
                    default_liblists += 1;
                }
            }
            ConfigExpansion::Use(u) => {
                if matches!(rule.selector, ConfigSelector::Default) {
                    return Err(format!(
                        "configuration '{cfg}': a default clause takes no use clause \
                         (IEEE 1800-2023 §33.4.1.2)"
                    ));
                }
                if let Some(cell) = &u.cell {
                    library(cell.library.as_ref())?;
                }
                if u.params
                    .iter()
                    .any(|p| matches!(p, ParamConnection::Ordered(_)))
                {
                    return Err(format!(
                        "configuration '{cfg}': a configuration sets parameters by name only \
                         (IEEE 1800-2023 §33.4.3)"
                    ));
                }
            }
        }
    }
    if default_liblists > 1 {
        return Err(format!(
            "configuration '{cfg}': more than one default liblist (IEEE 1800-2023 §33.4.1.2)"
        ));
    }
    Ok(())
}

/// The configuration whose rules apply below an instance: its paths start
/// at `root`, which sits at `offset` in the instance path.
#[derive(Clone, Copy)]
struct Scope<'c> {
    cfg: &'c ConfigDeclaration,
    offset: usize,
    root: &'c str,
}

/// A path segment: an instance or a named generate block; `None` for a
/// generate loop, which an instance clause cannot name.
type Seg = Option<String>;

/// What one instance is bound to.
#[derive(Debug, Clone)]
struct Change {
    ordinal: usize,
    instance: usize,
    cell: String,
    key: String,
    params: Option<Vec<ParamConnection>>,
}

/// A rewritten form of a definition: its instance changes, and the
/// parameter defaults a configuration sets on a design cell.
type Plan = (Vec<Change>, Vec<ParamConnection>);

struct Binder<'c> {
    /// Definition name to its index in the descriptions.
    defs: HashMap<String, usize>,
    originals: Vec<Option<Description>>,
    configs: &'c HashMap<String, ConfigDeclaration>,
    plans: HashMap<(String, String), Plan>,
    keys: HashMap<String, BTreeSet<String>>,
    used_rules: BTreeSet<(String, usize)>,
}

impl<'c> Binder<'c> {
    fn new(descs: &[Description], configs: &'c HashMap<String, ConfigDeclaration>) -> Self {
        let mut defs = HashMap::new();
        let mut originals = Vec::with_capacity(descs.len());
        for (i, d) in descs.iter().enumerate() {
            match def_name(d) {
                Some(name) => {
                    defs.entry(name.to_string()).or_insert(i);
                    originals.push(Some(clone_def(d)));
                }
                None => originals.push(None),
            }
        }
        Binder {
            defs,
            originals,
            configs,
            plans: HashMap::new(),
            keys: HashMap::new(),
            used_rules: BTreeSet::new(),
        }
    }

    fn def(&self, name: &str) -> Option<(&[ParameterDeclaration], &[ModuleItem])> {
        def_parts(self.originals[*self.defs.get(name)?].as_ref()?)
    }

    /// `instance top use #(...)` on a design cell sets its own parameters.
    fn top_params(
        &mut self,
        cfg: &ConfigDeclaration,
        cell: &str,
    ) -> Result<Vec<ParamConnection>, String> {
        let mut out = Vec::new();
        for (i, rule) in cfg.rules.iter().enumerate() {
            if let (ConfigSelector::Instance(path), ConfigExpansion::Use(u)) =
                (&rule.selector, &rule.expansion)
                && path.len() == 1
                && path[0].name == cell
            {
                self.used_rules.insert((cfg.name.name.clone(), i));
                if u.cell.as_ref().is_some_and(|c| c.cell.name != cell) || u.config {
                    return Err(format!(
                        "configuration '{}': a use clause on the design cell '{cell}' can only \
                         set its parameters (IEEE 1800-2023 §33.4.1.1)",
                        cfg.name.name
                    ));
                }
                out.extend(u.params.iter().map(|p| localize(p, cfg, &[])));
            }
        }
        Ok(out)
    }

    /// Plan the bindings below the definition `def` reached at `abs`, and
    /// return the key of its rewritten form ("" when unchanged).
    fn plan(
        &mut self,
        def: &str,
        abs: &[Seg],
        scope: Scope<'c>,
        own: &[ParamConnection],
    ) -> Result<String, String> {
        if abs.len() > 512 {
            return Err(format!(
                "configuration '{}': the hierarchy below '{def}' is too deep",
                scope.cfg.name.name
            ));
        }
        let mut found: Vec<(usize, ModuleInstantiation, Vec<Seg>)> = Vec::new();
        // A skipped subtree still uses the original forms of its
        // descendants. Reserve them before materializing sibling variants.
        if !affects(scope, abs) {
            let mut pending = vec![def.to_owned()];
            while let Some(name) = pending.pop() {
                if !self.keys.entry(name.clone()).or_default().insert(String::new()) {
                    continue;
                }
                if let Some((_, items)) = self.def(&name) {
                    visit(items, &mut Vec::new(), &mut |mi, _| {
                        pending.push(mi.module_name.name.clone());
                    });
                }
            }
        } else if let Some((_, items)) = self.def(def)
        {
            visit(items, &mut Vec::new(), &mut |mi, segs| {
                found.push((found.len(), mi.clone(), segs.to_vec()));
            });
        }
        let mut changes = Vec::new();
        for (ordinal, mi, segs) in found {
            for (j, inst) in mi.instances.iter().enumerate() {
                let mut child: Vec<Seg> = abs.to_vec();
                child.extend(segs.iter().cloned());
                child.push(Some(inst.name.name.clone()));
                let (cell, params, sub) = self.resolve(scope, &child, &mi.module_name.name)?;
                // §33.4.1.6: a use rule may supply a definition even
                // when the cell as written has none. Leave unmatched
                // primitives and unknown cells for ordinary elaboration.
                if cell == mi.module_name.name && !self.defs.contains_key(&cell) && sub.is_none() {
                    continue;
                }
                if !self.defs.contains_key(&cell) {
                    return Err(format!(
                        "configuration '{}': '{cell}' is not a module (IEEE 1800-2023 §33.4.1.6)",
                        scope.cfg.name.name
                    ));
                }
                let child_scope = match sub {
                    Some((c, root)) => {
                        check_nested(scope, &child)?;
                        Scope {
                            cfg: c,
                            offset: child.len() - 1,
                            root,
                        }
                    }
                    None => scope,
                };
                let merged = self.merge(&mi, &cell, &params)?;
                let key = self.plan(&cell, &child, child_scope, &[])?;
                if cell != mi.module_name.name || !key.is_empty() || merged.is_some() {
                    changes.push(Change {
                        ordinal,
                        instance: j,
                        cell,
                        key,
                        params: merged,
                    });
                }
            }
        }
        let key = if changes.is_empty() && own.is_empty() {
            String::new()
        } else {
            format!("{changes:?}{own:?}")
        };
        self.keys
            .entry(def.to_string())
            .or_default()
            .insert(key.clone());
        if !key.is_empty() {
            self.plans
                .entry((def.to_string(), key.clone()))
                .or_insert_with(|| (changes, own.to_vec()));
        }
        Ok(key)
    }

    /// §33.4.1.2 - §33.4.1.6: the cell, parameters and nested configuration
    /// (with its design cell) for the instance at `abs` of definition `cell`.
    #[allow(clippy::type_complexity)]
    fn resolve(
        &mut self,
        scope: Scope<'c>,
        abs: &[Seg],
        cell: &str,
    ) -> Result<
        (
            String,
            Vec<ParamConnection>,
            Option<(&'c ConfigDeclaration, &'c str)>,
        ),
        String,
    > {
        let rel = relative(scope, abs);
        let cfg = scope.cfg;
        let mut chosen = None;
        if let Some(rel) = &rel {
            for (i, rule) in cfg.rules.iter().enumerate() {
                if let (ConfigSelector::Instance(path), ConfigExpansion::Use(u)) =
                    (&rule.selector, &rule.expansion)
                    && same_path(path, rel)
                {
                    self.used_rules.insert((cfg.name.name.clone(), i));
                    chosen = Some(u);
                }
            }
        }
        if chosen.is_none() {
            for (i, rule) in cfg.rules.iter().enumerate() {
                if let (ConfigSelector::Cell(c), ConfigExpansion::Use(u)) =
                    (&rule.selector, &rule.expansion)
                    && c.cell.name == cell
                {
                    self.used_rules.insert((cfg.name.name.clone(), i));
                    chosen = Some(u);
                }
            }
        }
        let Some(u) = chosen else {
            return Ok((cell.to_string(), Vec::new(), None));
        };
        let parent: Vec<String> = rel.map(|r| r[..r.len() - 1].to_vec()).unwrap_or_default();
        let params: Vec<ParamConnection> =
            u.params.iter().map(|p| localize(p, cfg, &parent)).collect();
        let target = u.cell.as_ref().map_or(cell, |c| c.cell.name.as_str());
        let is_config =
            u.config || (!self.defs.contains_key(target) && self.configs.contains_key(target));
        if !is_config {
            return Ok((target.to_string(), params, None));
        }
        let Some(sub) = self.configs.get(target) else {
            return Err(format!(
                "configuration '{}': '{target}' is not a configuration (IEEE 1800-2023 §33.4.2)",
                cfg.name.name
            ));
        };
        let [design] = sub.design.as_slice() else {
            return Err(format!(
                "configuration '{target}' binds an instance, so its design statement names one \
                 cell (IEEE 1800-2023 §33.4.2)"
            ));
        };
        let root = design.cell.name.as_str();
        Ok((root.to_string(), params, Some((sub, root))))
    }

    /// The parameter list of an instance after the configuration's
    /// overrides; `None` when they change nothing. §33.4.3: a named
    /// override replaces the instance's own value, and `.P()` returns it to
    /// its default.
    fn merge(
        &self,
        mi: &ModuleInstantiation,
        cell: &str,
        overrides: &[ParamConnection],
    ) -> Result<Option<Vec<ParamConnection>>, String> {
        if overrides.is_empty() {
            return Ok(None);
        }
        let names = self
            .def(cell)
            .map(|(header, items)| param_names(header, items))
            .unwrap_or_default();
        let mut own: Vec<(String, Option<ParamValue>)> = Vec::new();
        for (i, p) in mi.params.iter().flatten().enumerate() {
            match p {
                ParamConnection::Named { name, value } => {
                    own.push((name.name.clone(), value.clone()))
                }
                ParamConnection::Ordered(value) => {
                    let Some(name) = names.get(i) else {
                        return Err(format!(
                            "configuration: an instance of '{cell}' has more parameter values \
                             than '{cell}' has parameters"
                        ));
                    };
                    own.push((name.clone(), value.clone()));
                }
            }
        }
        for o in overrides {
            let ParamConnection::Named { name, value } = o else {
                continue;
            };
            if !names.contains(&name.name) {
                return Err(format!(
                    "configuration: '{cell}' has no parameter '{}' (IEEE 1800-2023 §33.4.3)",
                    name.name
                ));
            }
            own.retain(|(n, _)| *n != name.name);
            if value.is_some() {
                own.push((name.name.clone(), value.clone()));
            }
        }
        let span = mi.span;
        Ok(Some(
            own.into_iter()
                .map(|(name, value)| ParamConnection::Named {
                    name: Identifier { name, span },
                    value,
                })
                .collect(),
        ))
    }

    fn warn_unused(&self, cfg: &ConfigDeclaration) {
        let mut all = vec![cfg];
        all.extend(
            self.used_rules
                .iter()
                .filter_map(|(c, _)| self.configs.get(c)),
        );
        let mut seen = BTreeSet::new();
        for c in all {
            if !seen.insert(c.name.name.clone()) {
                continue;
            }
            for (i, rule) in c.rules.iter().enumerate() {
                if let ConfigSelector::Instance(path) = &rule.selector
                    && matches!(rule.expansion, ConfigExpansion::Use(_))
                    && !self.used_rules.contains(&(c.name.name.clone(), i))
                {
                    eprintln!(
                        "[xezim][warning] configuration '{}': instance '{}' names no instance \
                         of the design (IEEE 1800-2023 §33.4.1.3)",
                        c.name.name,
                        joined(path)
                    );
                }
            }
        }
    }

    /// Name each planned form and write it into `descs`. A definition with
    /// one rewritten form and no unchanged use keeps its name.
    fn materialize(&self, descs: &mut Vec<Description>) -> HashMap<(String, String), String> {
        let mut names: HashMap<(String, String), String> = HashMap::new();
        let mut taken: BTreeSet<String> = self.defs.keys().cloned().collect();
        let mut sorted: Vec<_> = self.keys.iter().collect();
        sorted.sort_by(|a, b| a.0.cmp(b.0));
        for (def, keys) in sorted {
            let in_place = keys.len() == 1 && !keys.contains("");
            let mut next = 0;
            for key in keys {
                let name = if key.is_empty() || in_place {
                    def.clone()
                } else {
                    loop {
                        let candidate = format!("{def}__cfg{next}");
                        next += 1;
                        if taken.insert(candidate.clone()) {
                            break candidate;
                        }
                    }
                };
                names.insert((def.clone(), key.clone()), name);
            }
        }
        let mut plans: Vec<_> = self.plans.iter().collect();
        plans.sort_by(|a, b| a.0.cmp(b.0));
        for ((def, key), (changes, own)) in plans {
            let name = &names[&(def.clone(), key.clone())];
            let index = self.defs[def];
            let mut d = clone_def(self.originals[index].as_ref().expect("a definition"));
            if let Some((ident, header, items)) = def_parts_mut(&mut d) {
                ident.name = name.clone();
                set_defaults(header, items, own);
                rewrite(items, changes, &names);
            }
            if name == def {
                descs[index] = d;
            } else {
                descs.push(d);
            }
        }
        names
    }
}

/// Whether a rule can change anything below `abs`: a cell rule anywhere,
/// or an instance rule further down this path.
fn affects(scope: Scope<'_>, abs: &[Seg]) -> bool {
    let rel = relative(scope, abs);
    scope.cfg.rules.iter().any(|rule| {
        if !matches!(rule.expansion, ConfigExpansion::Use(_)) {
            return false;
        }
        match &rule.selector {
            ConfigSelector::Cell(_) => true,
            ConfigSelector::Instance(path) => rel.as_ref().is_some_and(|rel| {
                path.len() > rel.len() && path.iter().zip(rel).all(|(a, b)| a.name == *b)
            }),
            ConfigSelector::Default => false,
        }
    })
}

/// §33.4.2: a configuration cannot reach into the hierarchy that a nested
/// configuration specifies.
fn check_nested(scope: Scope<'_>, child: &[Seg]) -> Result<(), String> {
    let Some(rel) = relative(scope, child) else {
        return Ok(());
    };
    for rule in &scope.cfg.rules {
        if let ConfigSelector::Instance(path) = &rule.selector
            && path.len() > rel.len()
            && path.iter().zip(&rel).all(|(a, b)| a.name == *b)
        {
            return Err(format!(
                "configuration '{}': instance '{}' is inside the hierarchy of a nested \
                 configuration (IEEE 1800-2023 §33.4.2)",
                scope.cfg.name.name,
                joined(path)
            ));
        }
    }
    Ok(())
}

fn same_path(path: &[Identifier], rel: &[String]) -> bool {
    path.len() == rel.len() && path.iter().zip(rel).all(|(a, b)| a.name == *b)
}

fn joined(path: &[Identifier]) -> String {
    path.iter()
        .map(|p| p.name.as_str())
        .collect::<Vec<_>>()
        .join(".")
}

/// The instance path relative to the scope's configuration: its design
/// cell, then the instances below. `None` through a generate loop.
fn relative(scope: Scope<'_>, abs: &[Seg]) -> Option<Vec<String>> {
    let mut rel = vec![scope.root.to_string()];
    for seg in abs.get(scope.offset + 1..)? {
        rel.push(seg.clone()?);
    }
    Some(rel)
}

/// §33.4.3: a configuration localparam becomes its literal, and a name
/// through the instance's parent (`top.WIDTH` for `top.a1`) becomes a name
/// in the parent's scope, where instance parameters are evaluated.
fn localize(p: &ParamConnection, cfg: &ConfigDeclaration, parent: &[String]) -> ParamConnection {
    let ParamConnection::Named {
        name,
        value: Some(ParamValue::Expr(e)),
    } = p
    else {
        return p.clone();
    };
    let mut e = e.clone();
    let segs: Vec<Identifier> = name_chain(&e).unwrap_or_default();
    if let [one] = segs.as_slice()
        && let Some(v) = config_localparam(cfg, &one.name)
    {
        e = v;
    } else if !parent.is_empty()
        && segs.len() > parent.len()
        && segs.iter().zip(parent).all(|(a, b)| a.name == *b)
        && let Some(base) = innermost_ident(&e)
    {
        let mut ident = base.clone();
        if let ExprKind::Ident(h) = &mut ident.kind {
            let template = h.path[0].clone();
            h.path = segs[parent.len()..]
                .iter()
                .map(|s| crate::ast::expr::HierPathSegment {
                    name: s.clone(),
                    ..template.clone()
                })
                .collect();
        }
        e = ident;
    }
    ParamConnection::Named {
        name: name.clone(),
        value: Some(ParamValue::Expr(e)),
    }
}

/// The names of a plain dotted name (`top.WIDTH`), which parses as an
/// identifier or as member accesses on one.
fn name_chain(e: &Expression) -> Option<Vec<Identifier>> {
    match &e.kind {
        ExprKind::Ident(h) if h.path.iter().all(|s| s.selects.is_empty() && !s.scoped) => {
            Some(h.path.iter().map(|s| s.name.clone()).collect())
        }
        ExprKind::MemberAccess(m) if !m.scoped => {
            let mut chain = name_chain(&m.expr)?;
            chain.push(m.member.clone());
            Some(chain)
        }
        _ => None,
    }
}

fn innermost_ident(e: &Expression) -> Option<&Expression> {
    match &e.kind {
        ExprKind::Ident(_) => Some(e),
        ExprKind::MemberAccess(m) => innermost_ident(&m.expr),
        _ => None,
    }
}

fn config_localparam(cfg: &ConfigDeclaration, name: &str) -> Option<Expression> {
    cfg.localparams.iter().find_map(|p| match &p.kind {
        ParameterKind::Data { assignments, .. } => assignments
            .iter()
            .find(|a| a.name.name == name)
            .and_then(|a| a.init.clone()),
        ParameterKind::Type { .. } => None,
    })
}

/// The overridable parameters of a definition in order: its header list,
/// or its body `parameter` declarations when it has none (§23.2.3).
fn param_names(header: &[ParameterDeclaration], items: &[ModuleItem]) -> Vec<String> {
    let names = |p: &ParameterDeclaration| -> Vec<String> {
        if p.local {
            return Vec::new();
        }
        match &p.kind {
            ParameterKind::Data { assignments, .. } => {
                assignments.iter().map(|a| a.name.name.clone()).collect()
            }
            ParameterKind::Type { assignments } => {
                assignments.iter().map(|a| a.name.name.clone()).collect()
            }
        }
    };
    if !header.is_empty() {
        return header.iter().flat_map(&names).collect();
    }
    items
        .iter()
        .filter_map(|i| match i {
            ModuleItem::ParameterDeclaration(p) => Some(names(p)),
            _ => None,
        })
        .flatten()
        .collect()
}

/// `instance top use #(.P(v))` on a design cell: the parameter's default.
fn set_defaults(
    header: &mut [ParameterDeclaration],
    items: &mut [ModuleItem],
    own: &[ParamConnection],
) {
    for o in own {
        let ParamConnection::Named {
            name,
            value: Some(ParamValue::Expr(v)),
        } = o
        else {
            continue;
        };
        let set = |p: &mut ParameterDeclaration| {
            if let ParameterKind::Data { assignments, .. } = &mut p.kind {
                for a in assignments.iter_mut().filter(|a| a.name.name == name.name) {
                    a.init = Some(v.clone());
                }
            }
        };
        header.iter_mut().for_each(set);
        for item in items.iter_mut() {
            if let ModuleItem::ParameterDeclaration(p) = item {
                set(p);
            }
        }
    }
}

/// Apply the planned changes to a copy of a definition. An instantiation
/// whose instances bind differently splits into one per instance.
fn rewrite(
    items: &mut Vec<ModuleItem>,
    changes: &[Change],
    names: &HashMap<(String, String), String>,
) {
    let mut ordinal = 0;
    visit_mut(items, &mut |mi| {
        let mine: Vec<&Change> = changes.iter().filter(|c| c.ordinal == ordinal).collect();
        ordinal += 1;
        if mine.is_empty() {
            return None;
        }
        let bound: Vec<(String, Option<Vec<ParamConnection>>)> = (0..mi.instances.len())
            .map(|j| match mine.iter().find(|c| c.instance == j) {
                Some(c) => (
                    names[&(c.cell.clone(), c.key.clone())].clone(),
                    c.params.clone().or_else(|| mi.params.clone()),
                ),
                None => (mi.module_name.name.clone(), mi.params.clone()),
            })
            .collect();
        let shape = |b: &(String, Option<Vec<ParamConnection>>)| format!("{b:?}");
        if bound.iter().all(|b| shape(b) == shape(&bound[0])) {
            let (cell, params) = bound.into_iter().next()?;
            mi.module_name.name = cell;
            mi.params = params;
            return None;
        }
        Some(
            bound
                .into_iter()
                .zip(mi.instances.iter())
                .map(|((cell, params), inst)| {
                    let mut one = mi.clone();
                    one.module_name.name = cell;
                    one.params = params;
                    one.instances = vec![inst.clone()];
                    one
                })
                .collect(),
        )
    });
}

fn def_name(d: &Description) -> Option<&str> {
    match d {
        Description::Module(m) => Some(&m.name.name),
        Description::Interface(m) => Some(&m.name.name),
        Description::Program(m) => Some(&m.name.name),
        _ => None,
    }
}

fn def_parts(d: &Description) -> Option<(&[ParameterDeclaration], &[ModuleItem])> {
    match d {
        Description::Module(m) => Some((&m.params, &m.items)),
        Description::Interface(m) => Some((&m.params, &m.items)),
        Description::Program(m) => Some((&m.params, &m.items)),
        _ => None,
    }
}

#[allow(clippy::type_complexity)]
fn def_parts_mut(
    d: &mut Description,
) -> Option<(
    &mut Identifier,
    &mut Vec<ParameterDeclaration>,
    &mut Vec<ModuleItem>,
)> {
    match d {
        Description::Module(m) => Some((&mut m.name, &mut m.params, &mut m.items)),
        Description::Interface(m) => Some((&mut m.name, &mut m.params, &mut m.items)),
        Description::Program(m) => Some((&mut m.name, &mut m.params, &mut m.items)),
        _ => None,
    }
}

fn clone_def(d: &Description) -> Description {
    match d {
        Description::Module(m) => Description::Module(m.clone()),
        Description::Interface(m) => Description::Interface(m.clone()),
        Description::Program(m) => Description::Program(m.clone()),
        _ => unreachable!("clone_def takes a module, interface or program"),
    }
}

/// The path segment of a conditional generate block: its label, else its
/// implicit `genblkN` name (§27.6).
fn block_seg(label: Option<&String>, implicit: &str) -> Seg {
    label
        .cloned()
        .or_else(|| (!implicit.is_empty()).then(|| implicit.to_string()))
}

/// Every instantiation in source order, with the generate blocks around it.
fn visit(
    items: &[ModuleItem],
    segs: &mut Vec<Seg>,
    f: &mut dyn FnMut(&ModuleInstantiation, &[Seg]),
) {
    for item in items {
        match item {
            ModuleItem::ModuleInstantiation(mi) => f(mi, segs),
            ModuleItem::GenerateRegion(g) => visit(&g.items, segs, f),
            ModuleItem::GenerateIf(g) => {
                for (i, (_, branch)) in g.branches.iter().enumerate() {
                    let label = g.branch_labels.get(i).and_then(|l| l.as_ref());
                    segs.push(block_seg(label, &g.implicit_name));
                    visit(branch, segs, f);
                    segs.pop();
                }
            }
            ModuleItem::GenerateCase(g) => {
                for arm in &g.arms {
                    segs.push(block_seg(arm.label.as_ref(), &g.implicit_name));
                    visit(&arm.items, segs, f);
                    segs.pop();
                }
            }
            ModuleItem::GenerateFor(g) => {
                segs.push(None);
                visit(&g.items, segs, f);
                segs.pop();
            }
            _ => {}
        }
    }
}

/// `visit` over a copy, in the same order; `f` may replace an
/// instantiation with several.
fn visit_mut(
    items: &mut Vec<ModuleItem>,
    f: &mut dyn FnMut(&mut ModuleInstantiation) -> Option<Vec<ModuleInstantiation>>,
) {
    let mut i = 0;
    while i < items.len() {
        let mut step = 1;
        match &mut items[i] {
            ModuleItem::ModuleInstantiation(mi) => {
                if let Some(split) = f(mi) {
                    step = split.len().max(1);
                    items.splice(
                        i..=i,
                        split.into_iter().map(ModuleItem::ModuleInstantiation),
                    );
                }
            }
            ModuleItem::GenerateRegion(g) => visit_mut(&mut g.items, f),
            ModuleItem::GenerateIf(g) => {
                for (_, branch) in g.branches.iter_mut() {
                    visit_mut(branch, f);
                }
            }
            ModuleItem::GenerateCase(g) => {
                for arm in g.arms.iter_mut() {
                    visit_mut(&mut arm.items, f);
                }
            }
            ModuleItem::GenerateFor(g) => visit_mut(&mut g.items, f),
            _ => {}
        }
        i += step;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn descs(src: &str) -> Vec<Description> {
        let r = crate::parse(src);
        assert!(r.errors.is_empty(), "{:?}", r.errors);
        r.source.descriptions
    }

    /// (instance, module, parameters) of each instantiation in `module`.
    fn insts(descs: &[Description], module: &str) -> Vec<(String, String, String)> {
        let d = descs
            .iter()
            .find(|d| def_name(d) == Some(module))
            .unwrap_or_else(|| panic!("no module {module}"));
        let mut out = Vec::new();
        visit(def_parts(d).unwrap().1, &mut Vec::new(), &mut |mi, _| {
            for i in &mi.instances {
                let params = mi
                    .params
                    .iter()
                    .flatten()
                    .map(|p| match p {
                        ParamConnection::Named { name, value } => match value {
                            Some(ParamValue::Expr(e)) => format!("{}={}", name.name, expr_text(e)),
                            _ => format!("{}=()", name.name),
                        },
                        ParamConnection::Ordered(_) => "?".into(),
                    })
                    .collect::<Vec<_>>()
                    .join(",");
                out.push((i.name.name.clone(), mi.module_name.name.clone(), params));
            }
        });
        out
    }

    fn expr_text(e: &Expression) -> String {
        match &e.kind {
            ExprKind::Ident(h) => h
                .path
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join("."),
            _ => {
                let s = format!("{:?}", e.kind);
                s.split(|c: char| !c.is_ascii_digit())
                    .find(|t| !t.is_empty())
                    .unwrap_or("")
                    .to_string()
            }
        }
    }

    fn t(i: &str, m: &str, p: &str) -> (String, String, String) {
        (i.into(), m.into(), p.into())
    }

    const BASE: &str = "module sub; endmodule module alt; endmodule
        module top; sub u1(); sub u2(); endmodule ";

    #[test]
    fn an_instance_clause_rebinds_that_instance() {
        let mut d = descs(&format!(
            "{BASE} config cfg; design work.top; instance top.u1 use work.alt; endconfig"
        ));
        let top = apply(&mut d, Some("cfg")).unwrap();
        assert_eq!(top.as_deref(), Some("top"));
        assert_eq!(insts(&d, "top"), [t("u1", "alt", ""), t("u2", "sub", "")]);
        assert!(!d.iter().any(|x| matches!(x, Description::Config(_))));
    }

    #[test]
    fn instances_of_one_instantiation_split_when_they_bind_differently() {
        let mut d = descs(
            "module sub; endmodule module alt; endmodule module top; sub u1(), u2(); endmodule
             config cfg; design top; instance top.u2 use alt; endconfig",
        );
        apply(&mut d, Some("cfg")).unwrap();
        assert_eq!(insts(&d, "top"), [t("u1", "sub", ""), t("u2", "alt", "")]);
    }

    #[test]
    fn an_instance_clause_wins_over_a_cell_clause() {
        let mut d = descs(&format!(
            "{BASE} config cfg; design top; cell sub use alt; instance top.u2 use sub; endconfig"
        ));
        apply(&mut d, Some("cfg")).unwrap();
        assert_eq!(insts(&d, "top"), [t("u1", "alt", ""), t("u2", "sub", "")]);
    }

    #[test]
    fn a_definition_bound_two_ways_is_copied() {
        let mut d = descs(
            "module sub; endmodule module alt; endmodule module mid; sub u(); endmodule
             module top; mid m0(); mid m1(); endmodule
             config cfg; design top; instance top.m0.u use alt; endconfig",
        );
        apply(&mut d, Some("cfg")).unwrap();
        assert_eq!(
            insts(&d, "top"),
            [t("m0", "mid__cfg0", ""), t("m1", "mid", "")]
        );
        assert_eq!(insts(&d, "mid__cfg0"), [t("u", "alt", "")]);
        assert_eq!(insts(&d, "mid"), [t("u", "sub", "")]);
    }

    #[test]
    fn parameters_from_the_parent_a_localparam_and_a_reset() {
        let mut d = descs(
            "module adder #(parameter ID = 0, W = 8, D = 512); endmodule
             module top; parameter WIDTH = 16;
               adder #(.ID(1)) a1(); adder #(.ID(2)) a2(); adder #(.ID(3), .W(4)) a3(); endmodule
             config cfg; localparam S = 24; design top;
               instance top.a1 use #(.W(top.WIDTH));
               instance top.a2 use #(.W(S));
               instance top.a3 use #(.W());
             endconfig",
        );
        apply(&mut d, Some("cfg")).unwrap();
        assert_eq!(
            insts(&d, "top"),
            [
                t("a1", "adder", "ID=1,W=WIDTH"),
                t("a2", "adder", "ID=2,W=24"),
                t("a3", "adder", "ID=3")
            ]
        );
    }

    #[test]
    fn a_nested_configuration_binds_its_subtree() {
        let mut d = descs(
            "module leaf; endmodule module alt; endmodule module bot; leaf l(); endmodule
             module top; bot b(); endmodule
             config inner; design bot; instance bot.l use alt; endconfig
             config cfg; design top; instance top.b use inner:config; endconfig",
        );
        apply(&mut d, Some("cfg")).unwrap();
        assert_eq!(insts(&d, "top"), [t("b", "bot", "")]);
        assert_eq!(insts(&d, "bot"), [t("l", "alt", "")]);
    }

    #[test]
    fn a_rule_inside_a_nested_configuration_is_an_error() {
        let mut d = descs(
            "module leaf; endmodule module alt; endmodule module bot; leaf l(); endmodule
             module top; bot b(); endmodule
             config inner; design bot; endconfig
             config cfg; design top; instance top.b use inner:config;
               instance top.b.l use alt; endconfig",
        );
        let e = apply(&mut d, Some("cfg")).unwrap_err();
        assert!(e.contains("§33.4.2"), "{e}");
    }

    #[test]
    fn several_design_cells_become_the_multi_top_wrapper() {
        let mut d = descs(&format!(
            "{BASE} module other; endmodule config cfg; design top other; endconfig"
        ));
        let top = apply(&mut d, Some("cfg")).unwrap();
        assert_eq!(top.as_deref(), Some(crate::MULTI_TOP_WRAPPER));
    }

    #[test]
    fn errors() {
        for (src, want) in [
            ("config cfg; design lib1.top; endconfig", "library 'lib1'"),
            (
                "config cfg; design top; default use alt; endconfig",
                "§33.4.1.2",
            ),
            ("config cfg; design nope; endconfig", "design cell 'nope'"),
            (
                "config cfg; design top; instance top.u1 use nope; endconfig",
                "'nope' is not a module",
            ),
            (
                "config cfg; design top; instance top.u1 use #(5); endconfig",
                "by name only",
            ),
            (
                "config cfg; design top; default liblist work; default liblist work; endconfig",
                "more than one",
            ),
        ] {
            let mut d = descs(&format!("{BASE} {src}"));
            let e = apply(&mut d, Some("cfg")).unwrap_err();
            assert!(e.contains(want), "{src}: {e}");
        }
    }

    #[test]
    fn a_configuration_among_several_tops_is_an_error() {
        let mut d = descs(&format!("{BASE} config cfg; design top; endconfig"));
        d.push(Description::Module(crate::make_multi_top_wrapper(&[
            "cfg".to_string(),
            "top".to_string(),
        ])));
        let e = apply(&mut d, Some(crate::MULTI_TOP_WRAPPER)).unwrap_err();
        assert!(e.contains("name it alone with -s"), "{e}");
    }

    #[test]
    fn a_configuration_not_named_by_the_top_is_set_aside() {
        let mut d = descs(&format!(
            "{BASE} config cfg; design top; instance top.u1 use alt; endconfig"
        ));
        assert_eq!(apply(&mut d, Some("top")).unwrap(), None);
        assert_eq!(insts(&d, "top"), [t("u1", "sub", ""), t("u2", "sub", "")]);
        assert!(!d.iter().any(|x| matches!(x, Description::Config(_))));
    }
}
