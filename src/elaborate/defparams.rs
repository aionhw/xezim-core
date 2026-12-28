use super::*;

/// §23.10.1: a `defparam` whose path starts at a top-level module
/// (`defparam tb.u.P = 3` inside `tb`, or `other.u.P` naming another top)
/// resolves from the root, not from the scope that declares it, where it
/// matched no child and was dropped. Collected from every definition the root
/// reaches, as the root scope's pending defparams: with a single top its own
/// name is dropped (the root's children are its instances); under the
/// multi-top wrapper each top is a child of the root. Only values constant
/// without the declaring scope's own parameters are taken.
pub(super) fn absolute_defparams(
    root: &str,
    definitions: &HashMap<String, Definition>,
    root_params: &HashMap<String, Value>,
) -> Vec<PendingDefparam> {
    fn instances<'i>(items: &'i [ModuleItem], out: &mut Vec<&'i ModuleInstantiation>) {
        for it in items {
            match it {
                ModuleItem::ModuleInstantiation(mi) => out.push(mi),
                ModuleItem::GenerateRegion(r) => instances(&r.items, out),
                ModuleItem::GenerateIf(g) => {
                    for (_, items) in &g.branches {
                        instances(items, out);
                    }
                }
                ModuleItem::GenerateFor(g) => instances(&g.items, out),
                ModuleItem::GenerateCase(g) => {
                    for arm in &g.arms {
                        instances(&arm.items, out);
                    }
                }
                _ => {}
            }
        }
    }
    let inst_names = |items: &[ModuleItem]| -> HashSet<String> {
        let mut mis = Vec::new();
        instances(items, &mut mis);
        mis.iter()
            .flat_map(|mi| mi.instances.iter().map(|hi| hi.name.name.clone()))
            .collect()
    };
    let Some(root_def) = definitions.get(root) else {
        return Vec::new();
    };
    let wrapper = root == crate::MULTI_TOP_WRAPPER;
    let tops: HashSet<String> = if wrapper {
        inst_names(root_def.items())
    } else {
        std::iter::once(root.to_string()).collect()
    };
    let no_params = HashMap::default();
    let mut out = Vec::new();
    let mut seen: HashSet<String> = HashSet::default();
    let mut stack = vec![root.to_string()];
    while let Some(name) = stack.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let Some(def) = definitions.get(&name) else {
            continue;
        };
        let mut mis = Vec::new();
        instances(def.items(), &mut mis);
        stack.extend(mis.iter().map(|mi| mi.module_name.name.clone()));
        let own = inst_names(def.items());
        let params = if name == root {
            root_params
        } else {
            &no_params
        };
        for it in def.items() {
            let ModuleItem::Defparam(assigns) = it else {
                continue;
            };
            for (lhs, rhs) in assigns {
                let Some(path) = defparam_path_segments(lhs) else {
                    continue;
                };
                if path.len() < 3
                    || !tops.contains(&path[0])
                    || own.contains(&path[0])
                    || !is_const_expr(rhs, params)
                {
                    continue;
                }
                let path = if wrapper { path } else { path[1..].to_vec() };
                out.push(PendingDefparam {
                    path,
                    value: eval_const_expr_val(rhs, params),
                    span: lhs.span,
                    owner: name.clone(),
                });
            }
        }
    }
    out
}

/// §23.10.1/§23.8: a `defparam` path that starts neither at a child of the
/// declaring scope nor at a top is resolved UPWARD, like any hierarchical
/// name: its first segment names a child of an enclosing instance (the
/// parent, the grandparent, …) or the definition name of an enclosing
/// instance (`defparam mid.l.P` inside `mid`'s sub-instance). Such paths
/// matched nothing top-down and were dropped. Each is resolved per
/// declaring instance (walking the instance tree from `root`) into a path
/// from the root, and returned as root-scope pending defparams in the same
/// form as `absolute_defparams`. Instances inside generate blocks and
/// instance arrays are not walked; only constant values are taken.
pub(super) fn upward_defparams(
    root: &str,
    definitions: &HashMap<String, Definition>,
) -> Vec<PendingDefparam> {
    /// Plain (non-generate, non-array) child instances: (name, definition).
    fn children(items: &[ModuleItem]) -> Vec<(String, String)> {
        let mut out = Vec::new();
        for it in items {
            match it {
                ModuleItem::ModuleInstantiation(mi) => {
                    for hi in &mi.instances {
                        if hi.dimensions.is_empty() {
                            out.push((hi.name.name.clone(), mi.module_name.name.clone()));
                        }
                    }
                }
                ModuleItem::GenerateRegion(r) => out.extend(children(&r.items)),
                _ => {}
            }
        }
        out
    }
    /// Every name a path can start with inside a scope: its instances in
    /// any generate branch, and its generate block labels.
    fn scope_names(items: &[ModuleItem], out: &mut HashSet<String>) {
        for it in items {
            match it {
                ModuleItem::ModuleInstantiation(mi) => {
                    out.extend(mi.instances.iter().map(|hi| hi.name.name.clone()));
                }
                ModuleItem::GenerateRegion(r) => scope_names(&r.items, out),
                ModuleItem::GenerateIf(g) => {
                    out.extend(g.branch_labels.iter().flatten().cloned());
                    for (_, b) in &g.branches {
                        scope_names(b, out);
                    }
                }
                ModuleItem::GenerateCase(g) => {
                    for arm in &g.arms {
                        out.extend(arm.label.iter().cloned());
                        scope_names(&arm.items, out);
                    }
                }
                ModuleItem::GenerateFor(g) => {
                    out.extend(g.name.iter().cloned());
                    scope_names(&g.items, out);
                }
                _ => {}
            }
        }
    }
    let names_of = |d: &Definition| {
        let mut n = HashSet::default();
        scope_names(d.items(), &mut n);
        n
    };
    let Some(root_def) = definitions.get(root) else {
        return Vec::new();
    };
    let tops: HashSet<String> = if root == crate::MULTI_TOP_WRAPPER {
        names_of(root_def)
    } else {
        std::iter::once(root.to_string()).collect()
    };
    let upward_head = |p: &[String], own: &HashSet<String>| {
        p.len() >= 2 && !own.contains(&p[0]) && !tops.contains(&p[0])
    };
    // Definitions declaring a candidate.
    let mut candidates: HashSet<&str> = HashSet::default();
    for (name, def) in definitions {
        let mut own: Option<HashSet<String>> = None;
        let has = def.items().iter().any(|it| {
            let ModuleItem::Defparam(assigns) = it else {
                return false;
            };
            let own = own.get_or_insert_with(|| names_of(def));
            assigns
                .iter()
                .any(|(lhs, _)| defparam_path_segments(lhs).is_some_and(|p| upward_head(&p, own)))
        });
        if has {
            candidates.insert(name.as_str());
        }
    }
    if candidates.is_empty() {
        return Vec::new();
    }
    // Definitions whose subtree reaches a candidate: the only ones walked.
    fn reaches(
        name: &str,
        definitions: &HashMap<String, Definition>,
        candidates: &HashSet<&str>,
        memo: &mut HashMap<String, bool>,
    ) -> bool {
        if let Some(&r) = memo.get(name) {
            return r;
        }
        memo.insert(name.to_string(), false);
        let r = candidates.contains(name)
            || definitions.get(name).is_some_and(|d| {
                children(d.items())
                    .iter()
                    .any(|(_, dn)| reaches(dn, definitions, candidates, memo))
            });
        memo.insert(name.to_string(), r);
        r
    }
    let mut memo: HashMap<String, bool> = HashMap::default();
    let no_params = HashMap::default();
    let mut out = Vec::new();
    // (instance path below the root, definitions from the root down).
    let mut stack: Vec<(Vec<String>, Vec<String>)> = vec![(Vec::new(), vec![root.to_string()])];
    while let Some((path, chain)) = stack.pop() {
        let Some(def) = definitions.get(chain.last().unwrap()) else {
            continue;
        };
        let depth = chain.len() - 1;
        if depth > 0 && candidates.contains(chain[depth].as_str()) {
            let own = names_of(def);
            for it in def.items() {
                let ModuleItem::Defparam(assigns) = it else {
                    continue;
                };
                for (lhs, rhs) in assigns {
                    let Some(p) = defparam_path_segments(lhs) else {
                        continue;
                    };
                    if !upward_head(&p, &own) || !is_const_expr(rhs, &no_params) {
                        continue;
                    }
                    // Nearest enclosing scope first: a name declared in that
                    // scope, else that scope's own definition name.
                    let mut target: Option<Vec<String>> = None;
                    for j in (0..depth).rev() {
                        if definitions
                            .get(&chain[j])
                            .is_some_and(|d| names_of(d).contains(&p[0]))
                        {
                            let mut t = path[..j].to_vec();
                            t.extend(p.iter().cloned());
                            target = Some(t);
                            break;
                        }
                        if chain[j] == p[0] {
                            let mut t = path[..j].to_vec();
                            t.extend(p[1..].iter().cloned());
                            target = Some(t);
                            break;
                        }
                    }
                    if let Some(t) = target.filter(|t| t.len() >= 2) {
                        out.push(PendingDefparam {
                            path: t,
                            value: eval_const_expr_val(rhs, &no_params),
                            span: lhs.span,
                            owner: chain[depth].clone(),
                        });
                    }
                }
            }
        }
        for (inst, dn) in children(def.items()) {
            // §23.10/§27: a definition that (directly or mutually)
            // instantiates itself at module scope elaborates an unbounded
            // hierarchy — the inliner's depth cap rejects it. Walking those
            // cycles here revisits the same definitions forever (issue
            // #635: B1/C1/B7 hung in this loop), so stop at the first
            // repeat of a definition already on the chain.
            if chain.contains(&dn) {
                continue;
            }
            if reaches(&dn, definitions, &candidates, &mut memo) {
                let mut np = path.clone();
                np.push(inst);
                let mut nc = chain.clone();
                nc.push(dn);
                stack.push((np, nc));
            }
        }
    }
    out
}

/// Extract the dotted instance/parameter path of a `defparam` LHS
/// (`u.sub.PARAM` → `["u","sub","PARAM"]`). Returns None for anything that
/// isn't a plain hierarchical identifier (bit-selects etc. are not valid
/// defparam targets). The last segment is the parameter name.
pub(super) fn defparam_path_segments(e: &Expression) -> Option<Vec<String>> {
    defparam_path_segments_in(e, &HashMap::default())
}

/// §23.10.1: the generate-block scope each `defparam` of `items` sits in
/// lexically, keyed by the LHS span: "" for module scope, else the dotted
/// block labels from the definition root. A bare `generate` region is
/// transparent — its items are module scope (§27.1) — and a directly
/// nested branch is not a scope (§27.5).
pub(super) fn defparam_gen_scopes(items: &[ModuleItem], out: &mut HashMap<(u32, u32), String>) {
    fn joined(prefix: &str, scope: &str) -> String {
        if prefix.is_empty() {
            scope.to_string()
        } else {
            format!("{prefix}.{scope}")
        }
    }
    fn walk(items: &[ModuleItem], prefix: &str, out: &mut HashMap<(u32, u32), String>) {
        for it in items {
            match it {
                ModuleItem::Defparam(assigns) => {
                    for (lhs, _) in assigns {
                        out.insert((lhs.span.start, lhs.span.end), prefix.to_string());
                    }
                }
                ModuleItem::GenerateRegion(r) => walk(&r.items, prefix, out),
                ModuleItem::GenerateIf(g) => {
                    for (bi, (_, items)) in g.branches.iter().enumerate() {
                        if g.branch_direct.get(bi) == Some(&true) {
                            walk(items, prefix, out);
                            continue;
                        }
                        let label = g.branch_labels.get(bi).and_then(|l| l.as_ref());
                        let scope = gen_scope_name(label, &g.implicit_name);
                        walk(items, &joined(prefix, &scope), out);
                    }
                }
                ModuleItem::GenerateFor(g) => {
                    let scope = gen_scope_name(g.name.as_ref(), &g.implicit_name);
                    walk(&g.items, &joined(prefix, &scope), out);
                }
                ModuleItem::GenerateCase(g) => {
                    for arm in &g.arms {
                        if arm.direct {
                            walk(&arm.items, prefix, out);
                            continue;
                        }
                        let scope = gen_scope_name(arm.label.as_ref(), &g.implicit_name);
                        walk(&arm.items, &joined(prefix, &scope), out);
                    }
                }
                _ => {}
            }
        }
    }
    walk(items, "", out);
}

/// §27.6: whether `head` is the implicit `genblk<n>` name of an unnamed
/// generate block of `items` — a block whose scope is reachable from the
/// module root by that name alone (a bare `generate` region is
/// transparent, §27.1, and a directly nested branch is not a scope,
/// §27.5). An unnamed generate block has no name that can be used in a
/// hierarchical name, so a defparam headed with it is an error; a block
/// the source explicitly labels `genblk1` stays usable.
pub(super) fn names_unnamed_generate_block(items: &[ModuleItem], head: &str) -> bool {
    let (head, _) = split_instance_index(head);
    fn walk(items: &[ModuleItem], head: &str) -> bool {
        for it in items {
            match it {
                ModuleItem::GenerateRegion(r) => {
                    if walk(&r.items, head) {
                        return true;
                    }
                }
                ModuleItem::GenerateIf(g) => {
                    for (bi, (_, items)) in g.branches.iter().enumerate() {
                        if g.branch_direct.get(bi) == Some(&true) {
                            if walk(items, head) {
                                return true;
                            }
                            continue;
                        }
                        let label = g.branch_labels.get(bi).and_then(|l| l.as_ref());
                        if label.is_none() && g.implicit_name == head {
                            return true;
                        }
                    }
                }
                ModuleItem::GenerateFor(g) => {
                    if g.name.is_none() && g.implicit_name == head {
                        return true;
                    }
                }
                ModuleItem::GenerateCase(g) => {
                    for arm in &g.arms {
                        if arm.direct {
                            if walk(&arm.items, head) {
                                return true;
                            }
                            continue;
                        }
                        if arm.label.is_none() && g.implicit_name == head {
                            return true;
                        }
                    }
                }
                _ => {}
            }
        }
        false
    }
    walk(items, head)
}

/// §23.10.1: whether a defparam right-hand side contains a hierarchical
/// name — a rooted or multi-segment reference, or `.` member access. The
/// RHS shall be a constant expression of numbers and parameters of the
/// declaring module; a package-qualified name (`pkg::member`, `::`) is not
/// hierarchical, and neither is a field of one of `params` (`CFG.width`,
/// §7.2).
pub(super) fn hier_name_in_rhs(e: &Expression, params: &HashMap<String, Value>) -> bool {
    /// The first name of a select chain.
    fn head(e: &Expression) -> Option<&str> {
        match &e.kind {
            ExprKind::Ident(h) if h.root.is_none() => h.path.first().map(|s| s.name.name.as_str()),
            ExprKind::MemberAccess(m) => head(&m.expr),
            ExprKind::Index { expr, .. } => head(expr),
            _ => None,
        }
    }
    let mut found = false;
    for_each_sub_expr(e, &mut |sub| {
        let dotted = match &sub.kind {
            ExprKind::Ident(h) => h.root.is_some() || h.path.len() > 1,
            ExprKind::MemberAccess(m) => !m.scoped,
            _ => false,
        };
        found |= dotted && !head(sub).is_some_and(|name| params.contains_key(name));
    });
    found
}

/// `defparam_path_segments` with the DECLARING scope's parameters: an
/// array-element index (`l[K]`) is folded with them (§23.10.1), so a
/// parameterized index selects the element the declaring instance names.
/// Unlike the legacy wrapper this accepts single-segment paths: a bare `P`
/// targets the declaring scope's own parameter.
pub(super) fn defparam_path_segments_in(
    e: &Expression,
    params: &HashMap<String, Value>,
) -> Option<Vec<String>> {
    // `u.sub.PARAM` parses as a MemberAccess chain (`.` is member access),
    // and a bare `u` (or a whole path) as an Ident — handle both.
    fn walk(e: &Expression, params: &HashMap<String, Value>, out: &mut Vec<String>) -> bool {
        match &e.kind {
            ExprKind::Ident(bx_ident) => { let h = &**bx_ident;
                for seg in &h.path {
                    if !seg.selects.is_empty() {
                        return false;
                    }
                    out.push(seg.name.name.clone());
                }
                true
            }
            ExprKind::MemberAccess(bx_member_access) => {let (expr, member) = (&bx_member_access.expr, &bx_member_access.member);
                walk(expr, params, out) && {
                    out.push(member.name.clone());
                    true
                }
            }
            // `u[2].V` — an array-of-instances element. Array expansion names
            // elements `u[<j>]` (ai_expand_instances), so fold the constant
            // index into the preceding segment to match that instance name.
            ExprKind::Index { expr, index } => {
                if !walk(expr, params, out) {
                    return false;
                }
                let idx = eval_const_expr(index, params);
                match out.last_mut() {
                    Some(last) => {
                        *last = format!("{}[{}]", last, idx);
                        true
                    }
                    None => false,
                }
            }
            _ => false,
        }
    }
    let mut segs = Vec::new();
    if walk(e, params, &mut segs) && !segs.is_empty() {
        Some(segs)
    } else {
        None
    }
}

/// §23.10.1: resolve the upward/absolute/self defparams the pass
/// collected at their declaring instances against the now-complete
/// scope tree. Each becomes a root-scope pending defparam the next pass
/// applies where the declaring scope's parameters are known. `seeds` holds
/// what this pass resolved and nothing of an earlier one, whose array index
/// or generate branch may differ. Returns `true` when that changed, so the
/// elaboration driver loops to a fixed point (and errors out on a defparam
/// cycle). An illegal defparam is left in `elab.illegal_defparam`: a bind or
/// another defparam may still add the scope it names (§23.11).
pub(crate) fn resolve_collected_defparams(
    elab: &mut ElaboratedModule,
    seeds: &mut Vec<PendingDefparam>,
) -> bool {
    let collected = std::mem::take(&mut elab.collected_defparams);
    let mut found = Vec::with_capacity(collected.len());
    let mut illegal = None;
    let scopes = elab.upward_scopes.borrow();
    for dp in collected {
        match collected_defparam_target(elab, &scopes, &dp) {
            Ok(path) => found.push(PendingDefparam {
                path,
                value: dp.value,
                span: dp.span,
                owner: dp.owner,
            }),
            Err(e) => illegal = illegal.or(Some(e)),
        }
    }
    drop(scopes);
    elab.illegal_defparam = illegal;
    // §23.10.1: of two defparams writing the same parameter, the one
    // later in the source text wins — the application takes the last. One
    // statement that several instances resolve to the same parameter counts
    // once, with the value of the last instance.
    fn key(s: &PendingDefparam) -> (usize, usize, &str, &[String]) {
        (s.span.start as usize, s.span.end as usize, &s.owner, &s.path)
    }
    found.sort_by(|a, b| key(a).cmp(&key(b)));
    found.reverse();
    found.dedup_by(|a, b| key(a) == key(b));
    found.reverse();
    let changed = found != *seeds;
    *seeds = found;
    changed
}

/// The root-relative target of a collected defparam. One whose head names no
/// visible scope, or that sits in or under a generate block / array of
/// instances and targets a parameter outside that hierarchy, is an error
/// (§23.10.1).
fn collected_defparam_target(
    elab: &ElaboratedModule,
    scopes: &UpwardScopes,
    dp: &CollectedDefparam,
) -> Result<Vec<String>, String> {
    let Some((resolved, origin)) = resolve_defparam_target(scopes, &dp.at, &dp.path) else {
        return Err(span_error_of(
            elab,
            dp.span,
            &dp.owner,
            &format!(
                "defparam '{}' names no instance or generate block visible from its \
                 scope ('{}' is not declared); a defparam target shall be a \
                 hierarchical name of a parameter (IEEE 1800-2023 §23.10.1)",
                dp.path.join("."),
                dp.path[0],
            ),
        ));
    };
    // §27.6: the head is the implicit `genblk<n>` name of an unnamed
    // generate block of an enclosing scope. Such a name exists only for
    // external interfaces — it is no name that can be used in a
    // hierarchical name, so the defparam is an error.
    if origin == HeadOrigin::ImplicitBlock {
        return Err(span_error_of(
            elab,
            dp.span,
            &dp.owner,
            &format!(
                "defparam '{}' heads with '{}', the implicit name of an unnamed generate block; an unnamed generate block has no name that can be used in a hierarchical name (IEEE 1800-2023 §27.6)",
                dp.path.join("."),
                dp.path[0],
            ),
        ));
    }
    // §23.10.1: a defparam in a hierarchy in or under a generate block
    // instance or an array of instances shall not change a parameter
    // value outside that hierarchy. Exempted: a head that names a
    // generate-block label of an enclosing instance's scope — the path
    // climbs out of the declaring hierarchy to an ancestor generate
    // block before descending (`defparam g.l.P` written inside a
    // sibling instance, `g` the parent's block). That shape is accepted
    // (the legal pack relies on it), while the
    // same walk with an instance head keeps the restriction.
    let via_ancestor_label = origin == HeadOrigin::AncestorLabel;
    let hierarchy = declaring_hierarchy(scopes, &dp.at, &dp.own_gen_scope);
    if !via_ancestor_label && !inside_hierarchy(&resolved, &hierarchy) {
        return Err(span_error_of(
            elab,
            dp.span,
            &dp.owner,
            &format!(
                "defparam '{}' targets a parameter outside the generate block / \
                 array of instances it is declared in ('{}'); a defparam in or \
                 under such a hierarchy may only change parameters inside it \
                 (IEEE 1800-2023 §23.10.1)",
                dp.path.join("."),
                hierarchy.join("."),
            ),
        ));
    }
    Ok(resolved)
}

/// §23.10.1: the innermost hierarchy a defparam declared at instance `at`
/// (with `own_gen_scope` inside its own definition) may change parameters
/// in: the generate block the statement sits in lexically, the declaring
/// instance itself when it is an element of an array of instances, else
/// the innermost generate block enclosing that instance. Empty =
/// unrestricted (module scope, not under any block).
fn declaring_hierarchy(scopes: &UpwardScopes, at: &str, own_gen_scope: &str) -> Vec<String> {
    let at_segs: Vec<String> = at
        .split('.')
        .filter(|s| !s.is_empty())
        .map(String::from)
        .collect();
    // The statement's own generate block, rooted at its declaring instance.
    if !own_gen_scope.is_empty() {
        let mut out = at_segs;
        out.extend(own_gen_scope.split('.').map(String::from));
        return out;
    }
    // The declaring instance is an element of an array of instances.
    if at_segs.last().is_some_and(|s| s.contains('[')) {
        return at_segs;
    }
    // The innermost generate block enclosing the declaring instance: an
    // instantiation inside a nested scope of its parent definition's tree
    // sits under that block (`m.g[0].c` is under `m.g[0]`).
    let mut cur = at;
    while let Some(parent) = scopes.parents.get(cur) {
        if parent.scope != parent.tree.root {
            let key = parent.tree.key(parent.scope, "", &parent.indices);
            let mut out: Vec<String> = parent
                .path
                .split('.')
                .filter(|s| !s.is_empty())
                .map(String::from)
                .collect();
            out.extend(key.trim_end_matches('.').split('.').map(String::from));
            return out;
        }
        cur = &parent.path;
    }
    Vec::new()
}

/// Whether the root-relative `target` is strictly inside `hierarchy` (an
/// empty hierarchy is the whole design). A generate-for block is compared
/// by its base name: the static declaring scope records `g`, the resolved
/// target `g[0]`, and both name the same block.
pub(super) fn inside_hierarchy(target: &[String], hierarchy: &[String]) -> bool {
    hierarchy.is_empty()
        || (target.len() > hierarchy.len()
            && hierarchy.iter().zip(target).all(|(h, t)| {
                // A static block label can omit the index. Once the
                // declaring scope names an element, siblings are outside it.
                h == t || (!h.contains('[') && t.split('[').next() == Some(h.as_str()))
            }))
}

#[test]
fn defparam_hierarchy_keeps_concrete_indices() {
    // §23.10.1: a concrete array element is a distinct hierarchy.
    let target = ["g[1]".into(), "u[0]".into(), "P".into()];
    assert!(inside_hierarchy(&target, &["g".into()]));
    assert!(inside_hierarchy(&target, &["g[1]".into(), "u[0]".into()]));
    assert!(!inside_hierarchy(&target, &["g[0]".into()]));
    assert!(!inside_hierarchy(&target, &["g[1]".into(), "u[1]".into()]));
}

/// How the head of a collected defparam resolved (§23.10.1, §27.6).
#[derive(Clone, Copy, PartialEq, Eq)]
enum HeadOrigin {
    /// An object at or under the declaring instance — its own parameter, a
    /// definition name, a bind child, a top instance, or an instance of an
    /// enclosing scope: the §23.10.1 hierarchy restriction applies.
    AtOrUnder,
    /// A generate-block label of an enclosing instance's scope: the path
    /// leaves the declaring hierarchy upward through an ancestor generate
    /// block before descending (`defparam g.l.P` written inside a sibling
    /// instance, where `g` is the parent's generate block — the legal-pack
    /// F6 shape), rather than naming an object at or
    /// under the declaring instance.
    AncestorLabel,
    /// The implicit `genblk<n>` name of an unnamed generate block: an
    /// unnamed block has no name that can be used in a hierarchical name
    /// (§27.6), so the defparam is an error.
    ImplicitBlock,
}

/// §23.8/§23.10.1: the root-relative target of the defparam `path` written
/// in the instance at `at`, resolved like any hierarchical name: the head
/// names an instance (or instance-array element) or generate-block label of
/// an enclosing definition — searched from the declaring instantiation's own
/// generate scope outward — the definition name of an enclosing instance, or
/// a top-level instance named from the root. [`HeadOrigin`] records how the
/// head resolved, for the §23.10.1 hierarchy restriction and the §27.6
/// implicit-name rule.
fn resolve_defparam_target(
    scopes: &UpwardScopes,
    at: &str,
    path: &[String],
) -> Option<(Vec<String>, HeadOrigin)> {
    fn join(prefix: &str, segs: &[String]) -> Vec<String> {
        let mut out: Vec<String> = prefix
            .split('.')
            .filter(|s| !s.is_empty())
            .map(String::from)
            .collect();
        out.extend(segs.iter().cloned());
        out
    }
    // A single segment targets the declaring scope's own parameter.
    if path.len() == 1 {
        return Some((join(at, path), HeadOrigin::AtOrUnder));
    }
    // The definition name of the declaring instance itself.
    if scopes.defs.get(at).is_some_and(|d| **d == *path[0]) {
        return Some((join(at, &path[1..]), HeadOrigin::AtOrUnder));
    }
    // Enclosing instances, nearest first (§23.8 step a). The definition that
    // contains the declaring instantiation records its scopes in a tree: the
    // instantiation's own generate block first, then outward to the module
    // root. `tree.key` renders the generate scopes on the way out (`g.l`,
    // `gf[0].gi.l`); an instance-array element carries its index (`l[1]`).
    let mut cur = at;
    while let Some(parent) = scopes.parents.get(cur) {
        let mut scope = Some(parent.scope);
        while let Some(s) = scope {
            let sc = &parent.tree.scopes[s.0 as usize];
            let decl_kind = |name: &str| {
                sc.by_name
                    .get(name)
                    .map(|&d| parent.tree.decls[d.0 as usize].kind)
            };
            // An array element `l[1]` is declared under its base name.
            let head = decl_kind(&path[0])
                .map(|k| (path[0].clone(), k))
                .or_else(|| match split_instance_index(&path[0]) {
                    (base, Some(idx)) => {
                        decl_kind(base).map(|k| (format!("{base}[{idx}]"), k))
                    }
                    _ => None,
                })
                .filter(|(_, k)| {
                    matches!(
                        *k,
                        crate::ast::binding::DeclKind::Instance
                            | crate::ast::binding::DeclKind::Label
                    )
                });
            if let Some((h, kind)) = head {
                let key = parent.tree.key(s, &h, &parent.indices);
                let mut out = join(&parent.path, &[]);
                out.extend(key.split('.').map(String::from));
                out.extend(path[1..].iter().cloned());
                // §27.6: the implicit `genblk<n>` name of an unnamed
                // generate block is declared in its scope like a label, but
                // is no name that can be used in a hierarchical name — the
                // block's own scope in the tree carries `label: None`. A
                // block the source explicitly labels `genblk1` (or a named
                // statement block of that name) stays usable.
                if matches!(kind, crate::ast::binding::DeclKind::Label) {
                    let (base, _) = split_instance_index(&h);
                    if parent.tree.scopes[s.0 as usize].children.iter().any(|c| {
                        let child = &parent.tree.scopes[c.0 as usize];
                        child.seg.as_deref() == Some(base)
                            && matches!(
                                child.kind,
                                crate::scope_tree::ScopeKind::Generate { label: None, .. }
                            )
                    }) {
                        return Some((out, HeadOrigin::ImplicitBlock));
                    }
                }
                // A generate-block label of this enclosing scope: the target
                // hangs off an ancestor generate block, not off an object at
                // or under the declaring instance.
                let origin = if matches!(kind, crate::ast::binding::DeclKind::Label) {
                    HeadOrigin::AncestorLabel
                } else {
                    HeadOrigin::AtOrUnder
                };
                return Some((out, origin));
            }
            scope = sc.parent;
        }
        // A child the definition's own tree does not declare: a bind pulled
        // an instance into this scope (§23.11), and it was recorded as a
        // child path at inlining time.
        if let Some(resolved) = child_prefix(scopes, &parent.path, path) {
            return Some((resolved, HeadOrigin::AtOrUnder));
        }
        // §23.8 step b): the head names the definition of the enclosing
        // instance — the path continues below that instance.
        if scopes
            .defs
            .get(&*parent.path)
            .is_some_and(|d| **d == *path[0])
        {
            return Some((join(&parent.path, &path[1..]), HeadOrigin::AtOrUnder));
        }
        cur = &parent.path;
    }
    // The root scope: a top instance (the multi-top wrapper's child), or
    // the root's own definition name.
    child_prefix(scopes, "", path)
        .map(|resolved| (resolved, HeadOrigin::AtOrUnder))
        .or_else(|| {
            scopes
                .defs
                .get("")
                .filter(|d| ***d == *path[0])
                .map(|_| (path[1..].to_vec(), HeadOrigin::AtOrUnder))
        })
}

/// The base name and array index of an instance segment: `l[1]` → (`l`,
/// `Some(1)`); a plain segment has no index.
fn split_instance_index(seg: &str) -> (&str, Option<i64>) {
    if let Some(open) = seg.find('[') {
        if let Some(idx) = seg[open + 1..]
            .strip_suffix(']')
            .and_then(|i| i.parse::<i64>().ok())
        {
            return (&seg[..open], Some(idx));
        }
    }
    (seg, None)
}

/// The root-relative `path` when its head names a child instance of the
/// scope `parent`: a generate-scoped child's leaf (`g.l`, `l[1]`) spans
/// several of `path`'s segments, and the parameter name follows them.
fn child_prefix(scopes: &UpwardScopes, parent: &str, path: &[String]) -> Option<Vec<String>> {
    for child in scopes.children.get(parent)?.iter() {
        let leaf = UpwardScopes::child_leaf(parent, child);
        let segs: Vec<&str> = leaf.split('.').collect();
        if path.len() > segs.len()
            && path[..segs.len()].iter().map(|s| s.as_str()).eq(segs.iter().copied())
        {
            let mut out: Vec<String> = parent
                .split('.')
                .filter(|s| !s.is_empty())
                .map(String::from)
                .collect();
            out.extend(path.iter().cloned());
            return Some(out);
        }
    }
    None
}

/// §6.18/§23.10: a submodule VARIABLE declared with one of the module's own
/// typedefs records the INSTANCE-scoped typedef name as its `type_name`, so
/// run-time reflection (`.name()`, `.num()`, `.first()`) keys the right
/// member list — the bare name is unbound after inlining and collides across
/// modules that reuse common typedef names like `state_e`.
pub(super) fn scope_local_type_name(
    tn: Option<String>,
    local_typedefs: &std::collections::HashSet<String>,
    inst_prefix: &str,
) -> Option<SharedName> {
    tn.map(|t| {
        if local_typedefs.contains(&t) {
            cat2(&inst_prefix, &t).into()
        } else {
            t.into()
        }
    })
}

/// Retype every local declaration in a subroutine body (`T v;` in any
/// nested block) for which `rename` returns a type.
pub(super) fn scope_local_decl_types(
    stmts: &mut [Statement],
    rename: &dyn Fn(&DataType) -> Option<DataType>,
) {
    for s in stmts {
        scope_local_decl_types_in(s, rename);
    }
}

fn scope_local_decl_types_in(s: &mut Statement, rename: &dyn Fn(&DataType) -> Option<DataType>) {
    match &mut s.kind {
        StatementKind::VarDecl { data_type, .. } | StatementKind::ParamDecl { data_type, .. } => {
            if let Some(dt) = rename(data_type) {
                *data_type = dt;
            }
        }
        StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
            scope_local_decl_types(stmts, rename)
        }
        StatementKind::If {
            then_stmt,
            else_stmt,
            ..
        } => {
            scope_local_decl_types_in(then_stmt, rename);
            if let Some(e) = else_stmt {
                scope_local_decl_types_in(e, rename);
            }
        }
        StatementKind::Case { items, .. } => {
            for it in items {
                scope_local_decl_types_in(&mut it.stmt, rename);
            }
        }
        StatementKind::For { body, .. }
        | StatementKind::Foreach { body, .. }
        | StatementKind::While { body, .. }
        | StatementKind::DoWhile { body, .. }
        | StatementKind::Repeat { body, .. }
        | StatementKind::Forever { body } => scope_local_decl_types_in(body, rename),
        StatementKind::TimingControl { stmt, .. } | StatementKind::Wait { stmt, .. } => {
            scope_local_decl_types_in(stmt, rename)
        }
        _ => {}
    }
}

/// §7.4.1: whether `dt` names (through plain aliases) a packed array of a
/// named type (`lane_t [0:1]`, or `typedef lane_t [0:1] arr_t;`) or a packed
/// structure or union. A port of such a type keeps its declaration, as a
/// variable of it does: an element of a named signed type is signed, and so
/// is one of a packed-array member of the structure.
pub(super) fn names_packed_array_or_struct(
    dt: &DataType,
    typedef_types: &HashMap<String, DataType>,
) -> bool {
    let mut cur = dt;
    for _ in 0..64 {
        match cur {
            DataType::TypeReference {
                name, dimensions, ..
            } => {
                if !dimensions.is_empty() {
                    return true;
                }
                match lookup_scoped_type(name, typedef_types) {
                    Some(next) => cur = next,
                    None => return false,
                }
            }
            DataType::Struct(su) => return su.packed,
            _ => return false,
        }
    }
    false
}

/// One typedef step of a BARE reference with no dimensions of its own:
/// `w_t` gives `b_t [0:3]` for `typedef b_t [0:3] w_t;`. A reference that
/// carries dims keeps them for the chained walk instead.
pub(super) fn bare_typedef_step(
    dt: &DataType,
    typedef_types: &HashMap<String, DataType>,
) -> Option<DataType> {
    match dt {
        DataType::TypeReference {
            name, dimensions, ..
        } if dimensions.is_empty() => lookup_scoped_type(name, typedef_types).cloned(),
        _ => None,
    }
}

/// §6.18/§23.10: rename every bare `TypeReference` in `dt` that names one of
/// `local_names` to its instance-scoped form `"<prefix><name>"`. A typedef
/// stored under a scoped key still carried BARE member-type references, so a
/// param-dependent struct's members resolved against whichever same-named
/// typedef some OTHER instance registered last.
pub(super) fn scope_local_typerefs(
    dt: &DataType,
    local_names: &std::collections::HashSet<String>,
    prefix: &str,
) -> DataType {
    match dt {
        DataType::TypeReference {
            name,
            dimensions,
            type_args,
            span,
        } if name.scopes.is_empty() && local_names.contains(&name.name.name) => {
            let mut nn = name.clone();
            nn.name.name = cat2(&prefix, &name.name.name);
            DataType::TypeReference {
                name: nn,
                dimensions: dimensions.clone(),
                type_args: type_args.clone(),
                span: *span,
            }
        }
        DataType::Struct(su) => {
            let mut s2 = su.clone();
            for m in &mut s2.members {
                m.data_type = scope_local_typerefs(&m.data_type, local_names, prefix);
            }
            DataType::Struct(s2)
        }
        DataType::Enum(e) => {
            let mut e2 = e.clone();
            if let Some(b) = &e.base_type {
                e2.base_type = Some(Box::new(scope_local_typerefs(b, local_names, prefix)));
            }
            DataType::Enum(e2)
        }
        _ => dt.clone(),
    }
}

/// §6.20.3, §23.10: a type parameter override is written in the
/// instantiating body, so a typedef name in it is that body's. A non-top
/// body's typedefs outlive its inlining only under their instance-scoped keys
/// (`m.id_t`), so name the override's local typedefs (`local`, those of the
/// body at `prefix`) by those keys before resolving it. Left bare, the struct
/// `s_t { id_t id; ... }` of instance `m`, bound to a child's `T`, kept a
/// bare `id_t` member that resolved to nothing once `m`'s bare typedefs were
/// restored (a 32-bit `int`), and a child typedef of the same name captured
/// it while the child was inlined.
pub(super) fn scope_override_typerefs(
    dt: &DataType,
    local: &std::collections::HashSet<String>,
    prefix: &str,
    typedef_types: &HashMap<String, DataType>,
) -> DataType {
    if prefix.is_empty() || local.is_empty() || !names_local_typedef(dt, local) {
        return dt.clone();
    }
    let scoped: std::collections::HashSet<String> = local
        .iter()
        .filter(|n| typedef_types.contains_key(&cat2(prefix, n)))
        .cloned()
        .collect();
    scope_local_typerefs(dt, &scoped, prefix)
}

/// §6.20.3: `dt`, a type actual resolved in the instantiating scope, with
/// each struct or union member typed by a name in `shadowed` (a type
/// parameter of the child) replaced by what that name means in the
/// instantiating scope. Inside the child the name means the child's own
/// parameter: `sub #(.data_t(s_t))` with `s_t` a struct holding a `data_t`
/// member read the member as `s_t` itself, and resolving it recursed
/// without end. Other members keep their names.
pub(super) fn inline_shadowed_member_types(
    dt: &DataType,
    shadowed: &std::collections::HashSet<String>,
    typedef_types: &HashMap<String, DataType>,
) -> DataType {
    fn walk(
        dt: &DataType,
        shadowed: &std::collections::HashSet<String>,
        typedef_types: &HashMap<String, DataType>,
        depth: u32,
    ) -> Option<DataType> {
        if depth > 16 {
            return None;
        }
        let DataType::Struct(su) = dt else {
            return None;
        };
        let mut out = su.clone();
        let mut changed = false;
        for m in &mut out.members {
            let inner = match &m.data_type {
                DataType::TypeReference {
                    name,
                    dimensions,
                    type_args,
                    ..
                } if name.scopes.is_empty()
                    && dimensions.is_empty()
                    && type_args.is_empty()
                    && shadowed.contains(&name.name.name) =>
                {
                    typedef_types
                        .get(&name.name.name)
                        .map(|t| resolve_typedef_chain(t, typedef_types).clone())
                }
                _ => None,
            };
            let base = inner.as_ref().unwrap_or(&m.data_type);
            if let Some(deep) = walk(base, shadowed, typedef_types, depth + 1) {
                m.data_type = deep;
                changed = true;
            } else if let Some(t) = inner {
                m.data_type = t;
                changed = true;
            }
        }
        changed.then(|| DataType::Struct(out))
    }
    if shadowed.is_empty() {
        return dt.clone();
    }
    walk(dt, shadowed, typedef_types, 0).unwrap_or_else(|| dt.clone())
}

/// Whether `scope_local_typerefs` would change `dt`: it names a typedef the
/// instance declares itself, directly or in a member or an enum base.
fn names_local_typedef(dt: &DataType, local_names: &std::collections::HashSet<String>) -> bool {
    match dt {
        DataType::TypeReference { name, .. } => {
            name.scopes.is_empty() && local_names.contains(&name.name.name)
        }
        DataType::Struct(su) => su
            .members
            .iter()
            .any(|m| names_local_typedef(&m.data_type, local_names)),
        DataType::Enum(e) => e
            .base_type
            .as_ref()
            .is_some_and(|b| names_local_typedef(b, local_names)),
        _ => false,
    }
}

/// §6.8 (#721): the declared type a signal of an instance records. A type
/// that names no typedef of the instance reads the same for every instance
/// of the definition, so those signals share the definition's one copy; a
/// type that does is scoped to the instance and belongs to the signal.
pub(super) fn instance_decl_type(
    pool: &mut crate::decl_types::DeclTypeInterner,
    dt: &DataType,
    local_names: &std::collections::HashSet<String>,
    prefix: &str,
    owner: &str,
) -> Rc<DataType> {
    if names_local_typedef(dt, local_names) {
        Rc::new(scope_local_typerefs(dt, local_names, prefix))
    } else {
        pool.intern(dt, owner)
    }
}

/// §23.10: prefix a port-connection path whose ROOT names a sibling instance
/// of the module currently being inlined — see `sibling_inst_names` at the top
/// of `inline_module_items`.
pub(super) fn qualify_sibling_conn(
    path: String,
    prefix: &str,
    siblings: &std::collections::HashSet<String>,
) -> String {
    if prefix.is_empty() {
        return path;
    }
    let root = path.split(|c| c == '.' || c == '[').next().unwrap_or("");
    if siblings.contains(root) {
        cat2(&prefix, &path)
    } else {
        path
    }
}

/// §23.10.1: report a `defparam` whose path can resolve to nothing: its first
/// segment names no instance, generate block or definition anywhere in the
/// design, so neither the downward, the absolute nor the upward lookup can
/// reach it. It was dropped without a message. A warning, as the reference
/// output gives, so a design that carries a stale `defparam` still runs.
pub(super) fn warn_unresolvable_defparams(
    root: &str,
    definitions: &HashMap<String, Definition>,
    elab: &ElaboratedModule,
) {
    fn scope_names(items: &[ModuleItem], out: &mut HashSet<String>) {
        for it in items {
            match it {
                ModuleItem::ModuleInstantiation(mi) => {
                    out.extend(mi.instances.iter().map(|hi| hi.name.name.clone()));
                }
                ModuleItem::GenerateRegion(r) => scope_names(&r.items, out),
                ModuleItem::GenerateIf(g) => {
                    out.extend(g.branch_labels.iter().flatten().cloned());
                    if !g.implicit_name.is_empty() {
                        out.insert(g.implicit_name.clone());
                    }
                    for (_, items) in &g.branches {
                        scope_names(items, out);
                    }
                }
                ModuleItem::GenerateFor(g) => {
                    out.extend(g.name.iter().cloned());
                    if !g.implicit_name.is_empty() {
                        out.insert(g.implicit_name.clone());
                    }
                    scope_names(&g.items, out);
                }
                ModuleItem::GenerateCase(g) => {
                    if !g.implicit_name.is_empty() {
                        out.insert(g.implicit_name.clone());
                    }
                    for arm in &g.arms {
                        out.extend(arm.label.iter().cloned());
                        scope_names(&arm.items, out);
                    }
                }
                _ => {}
            }
        }
    }
    // Every definition the root reaches, and every scope name they declare.
    let mut reached: Vec<&str> = Vec::new();
    let mut seen: HashSet<String> = HashSet::default();
    let mut stack = vec![root.to_string()];
    let mut known: HashSet<String> = HashSet::default();
    while let Some(name) = stack.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let Some((key, def)) = definitions.get_key_value(&name) else {
            continue;
        };
        reached.push(key.as_str());
        known.insert(name.clone());
        let mut names = HashSet::default();
        scope_names(def.items(), &mut names);
        known.extend(names);
        let mut mis = Vec::new();
        collect_instantiations(def.items(), &mut mis);
        stack.extend(mis.into_iter().map(|mi| mi.module_name.name.clone()));
    }
    // A bound instance's target may be any definition, so only names that
    // nothing in the design declares are reported.
    known.extend(definitions.keys().cloned());
    for def_name in reached {
        let Some(def) = definitions.get(def_name) else {
            continue;
        };
        for it in def.items() {
            let ModuleItem::Defparam(assigns) = it else {
                continue;
            };
            for (lhs, _) in assigns {
                let Some(path) = defparam_path_segments(lhs) else {
                    continue;
                };
                if path.len() < 2 || known.contains(&path[0]) {
                    continue;
                }
                let where_ = span_location_of(elab, lhs.span, def_name)
                    .map_or_else(String::new, |loc| format!(" at {loc}"));
                crate::elab_diag(format!(
                    "[xezim][warning] defparam '{}'{} names no instance or generate block \
                     ('{}' is not declared); it is ignored (IEEE 1800-2017 §23.10.1)",
                    path.join("."),
                    where_,
                    path[0],
                ));
            }
        }
    }
}

fn collect_instantiations<'i>(items: &'i [ModuleItem], out: &mut Vec<&'i ModuleInstantiation>) {
    for it in items {
        match it {
            ModuleItem::ModuleInstantiation(mi) => out.push(mi),
            ModuleItem::GenerateRegion(r) => collect_instantiations(&r.items, out),
            ModuleItem::GenerateIf(g) => {
                for (_, items) in &g.branches {
                    collect_instantiations(items, out);
                }
            }
            ModuleItem::GenerateFor(g) => collect_instantiations(&g.items, out),
            ModuleItem::GenerateCase(g) => {
                for arm in &g.arms {
                    collect_instantiations(&arm.items, out);
                }
            }
            _ => {}
        }
    }
}
