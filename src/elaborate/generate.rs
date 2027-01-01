use super::*;

/// §18.3/§23.9: elaborate one generate scope with its direct declarations
/// (and, for a generate-for, its genvar) on the constraint-scope stack, so
/// a class in a nested block sees this block's names and no sibling's.
fn with_constraint_scope<R>(
    elab: &mut ElaboratedModule,
    items: &[ModuleItem],
    extra: Option<&str>,
    f: impl FnOnce(&mut ElaboratedModule) -> R,
) -> R {
    let mut names = direct_item_constraint_names(items);
    if let Some(n) = extra {
        names.insert(n.to_string());
    }
    elab.constraint_scope_stack.push(names);
    let r = f(elab);
    elab.constraint_scope_stack.pop();
    r
}

/// §27.6: elaborate one generate block with its scope segment on the
/// stack, so a name registered for the block itself (a loop iteration's
/// implicit localparam, §27.4) takes the full flat key (`a.g[1].i`).
fn with_gen_scope<R>(
    elab: &mut ElaboratedModule,
    scope: &str,
    f: impl FnOnce(&mut ElaboratedModule) -> R,
) -> R {
    elab.gen_scope_stack.push(scope.to_string());
    let r = f(elab);
    elab.gen_scope_stack.pop();
    r
}

/// §27.4: a generate-for genvar's start value. The initializer is a constant
/// expression — a parameter, a negative number, `$low(a)` — folded against
/// the enclosing parameters (outer genvars included); the parser could only
/// fold a plain literal, so every other start silently began at 0.
pub fn generate_for_start<P: ParamLookup>(gf: &GenerateFor, params: &P) -> i64 {
    gf.init
        .as_ref()
        .and_then(|e| const_eval_i64_with_params_env(e, Some(params)))
        .unwrap_or(gf.init_val)
}

/// §27.4: the genvar's next value after iteration `i`, with the genvar
/// set to `i` in `params`: `i++`, `i--`, or the folded `i = <expr>`.
pub(crate) fn generate_for_next(gf: &GenerateFor, i: i64, params: &HashMap<String, Value>) -> i64 {
    match &gf.incr.kind {
        ExprKind::Unary {
            op: UnaryOp::PostIncr | UnaryOp::PreIncr,
            ..
        } => i + 1,
        ExprKind::Unary {
            op: UnaryOp::PostDecr | UnaryOp::PreDecr,
            ..
        } => i - 1,
        _ => {
            // Try to evaluate as expression (e.g. i = i + 1 expanded by parser)
            // A stationary step must reach the repeated-index check.
            eval_const_expr(&gf.incr, params) as i64
        }
    }
}

/// The most iterations a generate loop may have: a bound on a loop whose
/// condition never becomes false, well above a real design's largest loop.
pub(crate) const GENERATE_FOR_LIMIT: usize = 1 << 20;

/// §27.4: the genvar's value in each iteration of `gf`. The loop header alone
/// decides them, so an endless loop is found before any body is elaborated:
/// a genvar value may not repeat, and `GENERATE_FOR_LIMIT` bounds the rest.
/// `params` is used to hold the genvar and is left as it was.
pub(super) fn generate_for_values(
    gf: &GenerateFor,
    params: &mut HashMap<String, Value>,
) -> Result<Vec<i64>, String> {
    let saved = params.get(&gf.var).cloned();
    let mut i = generate_for_start(gf, params);
    let mut values = Vec::new();
    // Each value follows from the one before, so a repeated value is a cycle:
    // compare with a mark that moves up at each power of two (Brent).
    let (mut mark, mut next_mark) = (None, 1);
    let result = loop {
        // A genvar is a signed integer: a down-counting loop
        // (`for (i = 3; i >= 0; i--)`) must see -1 as negative, not
        // 0xFFFFFFFF, or the condition never goes false (ivtest br_gh568).
        params.insert(gf.var.clone(), genvar_value(i));
        if eval_const_expr(&gf.cond, params) == 0 {
            break Ok(());
        }
        if mark == Some(i) {
            break Err(format!(
                "generate-for loop repeats the value {i} of genvar '{}' \
                 (IEEE 1800-2023 \u{a7}27.4)",
                gf.var
            ));
        }
        if values.len() == GENERATE_FOR_LIMIT {
            break Err(format!(
                "generate-for loop for genvar '{}' exceeded {GENERATE_FOR_LIMIT} iterations \
                 without its condition becoming false (IEEE 1800-2023 \u{a7}27.4)",
                gf.var
            ));
        }
        values.push(i);
        if values.len() == next_mark {
            mark = Some(i);
            next_mark *= 2;
        }
        i = generate_for_next(gf, i, params);
    };
    match saved {
        Some(v) => params.insert(gf.var.clone(), v),
        None => params.remove(&gf.var),
    };
    result.map(|()| values)
}

/// §27.4: a genvar's value as the implicit localparam of its iteration.
pub(super) fn genvar_value(i: i64) -> Value {
    let mut v = Value::from_u64(i as u64 as u32 as u64, 32);
    v.is_signed = true;
    v
}

/// §27.5: a generate-if/-case condition may be a user constant-function call
/// (`if (has_neighbor(r, dir))`). `is_const_expr` rejects a Call and
/// `eval_const_expr` reads one as 0, so fold the calls to literals first —
/// the same substitution parameter initializers use. None leaves the
/// expression as written (and its prior error).
pub(super) fn fold_const_fn_in_generate(
    expr: &Expression,
    elab: &ElaboratedModule,
    params: &HashMap<String, Value>,
) -> Option<Expression> {
    if !expr_has_call(expr) {
        return None;
    }
    substitute_const_fn_calls(expr, Some(params), elab, 0).filter(|f| !expr_has_call(f))
}

/// Evaluate a generate-if: pick the first branch whose condition is true (or the else branch).
pub(super) fn elaborate_generate_if(
    gi: &GenerateIf,
    elab: &mut ElaboratedModule,
    all_defs: Option<&HashMap<String, Definition>>,
) -> Result<(), String> {
    // §27.5, §27.6: a branch is a scope, its declarations renamed to their
    // hierarchical name (`g.x`, or `genblk1.x` unlabelled), the convention
    // for-generate uses. §27.5: a directly nested branch is not a scope; its
    // construct carries this construct's implicit name.
    let take_branch = |bi: usize, items: &Vec<ModuleItem>, elab: &mut ElaboratedModule| {
        if gi.branch_direct.get(bi) == Some(&true) {
            return with_constraint_scope(elab, items, None, |elab| {
                elaborate_items(items, elab, all_defs)
            });
        }
        let label = gi.branch_labels.get(bi).and_then(|l| l.as_ref());
        let scope = gen_scope_name(label, &gi.implicit_name);
        let mut renamed = rename_decls_in_iter(items, &scope);
        stamp_gen_scope(&mut renamed, &scope);
        with_gen_scope(elab, &scope, |elab| {
            with_constraint_scope(elab, &renamed, None, |elab| {
                elaborate_block_items(&renamed, elab, all_defs)
            })
        })
    };
    for (bi, (cond, items)) in gi.branches.iter().enumerate() {
        match cond {
            Some(c) => {
                let folded = fold_const_fn_in_generate(c, elab, &elab.parameters);
                let c = folded.as_ref().unwrap_or(c);
                if !is_const_expr(c, &elab.parameters) {
                    return Err("Generate if condition must be a constant expression".to_string());
                }
                let val = eval_const_expr(c, &elab.parameters);
                if val != 0 {
                    return take_branch(bi, items, elab);
                }
            }
            None => {
                // Unconditional else branch
                return take_branch(bi, items, elab);
            }
        }
    }
    Ok(())
}

pub(super) fn elaborate_generate_case(
    gc: &GenerateCase,
    elab: &mut ElaboratedModule,
    all_defs: Option<&HashMap<String, Definition>>,
) -> Result<(), String> {
    let sel_folded = fold_const_fn_in_generate(&gc.selector, elab, &elab.parameters);
    let selector = sel_folded.as_ref().unwrap_or(&gc.selector);
    if !is_const_expr(selector, &elab.parameters) {
        return Err("Generate case selector must be a constant expression".to_string());
    }
    let sel = eval_const_expr(selector, &elab.parameters);
    // First pass: try to match a non-default arm.
    for arm in &gc.arms {
        if arm.values.is_empty() {
            continue;
        } // skip default in this pass
        for v in &arm.values {
            let v_folded = fold_const_fn_in_generate(v, elab, &elab.parameters);
            let v = v_folded.as_ref().unwrap_or(v);
            if !is_const_expr(v, &elab.parameters) {
                return Err("Generate case value must be a constant expression".to_string());
            }
            if eval_const_expr(v, &elab.parameters) == sel {
                return elaborate_generate_case_arm(gc, arm, elab, all_defs);
            }
        }
    }
    // No non-default match — fall through to default arm if present.
    for arm in &gc.arms {
        if arm.values.is_empty() {
            return elaborate_generate_case_arm(gc, arm, elab, all_defs);
        }
    }
    Ok(())
}

/// Case arms scope their declarations like if branches do (see
/// elaborate_generate_if).
fn elaborate_generate_case_arm(
    gc: &GenerateCase,
    arm: &GenerateCaseArm,
    elab: &mut ElaboratedModule,
    all_defs: Option<&HashMap<String, Definition>>,
) -> Result<(), String> {
    // §27.5: a directly nested arm is not a scope.
    if arm.direct {
        return with_constraint_scope(elab, &arm.items, None, |elab| {
            elaborate_items(&arm.items, elab, all_defs)
        });
    }
    let scope = gen_scope_name(arm.label.as_ref(), &gc.implicit_name);
    let mut renamed = rename_decls_in_iter(&arm.items, &scope);
    stamp_gen_scope(&mut renamed, &scope);
    with_gen_scope(elab, &scope, |elab| {
        with_constraint_scope(elab, &renamed, None, |elab| {
            elaborate_block_items(&renamed, elab, all_defs)
        })
    })
}

/// §21.2.1.7: the processes of a generate block of the ROOT module run in
/// the block's scope (`tb.g`, `tb.fl[0]`) — the inlining path does the same
/// for instances through `prefix_gen_scope`. Applied outermost first, so a
/// nested block appends its own name (`g.h`).
fn stamp_gen_scope(items: &mut [ModuleItem], scope: &str) {
    let stamp = |gs: &mut String| {
        *gs = if gs.is_empty() {
            scope.to_string()
        } else {
            format!("{}.{}", gs, scope)
        };
    };
    for item in items.iter_mut() {
        match item {
            ModuleItem::AlwaysConstruct(ac) => stamp(&mut ac.gen_scope),
            ModuleItem::InitialConstruct(ic) => stamp(&mut ic.gen_scope),
            ModuleItem::FinalConstruct(fc) => stamp(&mut fc.gen_scope),
            ModuleItem::ElabSystemTask(t) => stamp(&mut t.gen_scope),
            ModuleItem::AssertionItem(_) => assertion_item_in_gen_scope(item, scope),
            ModuleItem::GenerateRegion(gr) => stamp_gen_scope(&mut gr.items, scope),
            ModuleItem::GenerateIf(gi) => {
                for (_, branch) in &mut gi.branches {
                    stamp_gen_scope(branch, scope);
                }
            }
            ModuleItem::GenerateCase(gc) => {
                for arm in &mut gc.arms {
                    stamp_gen_scope(&mut arm.items, scope);
                }
            }
            ModuleItem::GenerateFor(gf) => stamp_gen_scope(&mut gf.items, scope),
            _ => {}
        }
    }
}

pub(super) fn elaborate_generate_for(
    gf: &GenerateFor,
    elab: &mut ElaboratedModule,
    all_defs: Option<&HashMap<String, Definition>>,
) -> Result<(), String> {
    let var = &gf.var;
    let values = generate_for_values(gf, &mut elab.parameters)?;
    let trace = elab_trace_enabled();
    let mut iter_count = 0u32;
    for i in values {
        elab.set_param(line!(), var.clone(), genvar_value(i));
        // Rename per-iteration declarations so each iteration owns a fresh
        // copy. Without this, two iterations both declare e.g. `valid_q` and
        // the elaborator's flat signal table flags a duplicate.
        let subst = substitute_genvar_in_items(&gf.items, var, i);
        // §27.6: unnamed blocks use the construct's implicit name, exactly as
        // named blocks use their label. Data and process scopes agree.
        let scope = format!(
            "{}[{}]",
            gen_scope_name(gf.name.as_ref(), &gf.implicit_name),
            i
        );
        let mut renamed = rename_decls_in_for_iter(&subst, &scope);
        stamp_gen_scope(&mut renamed, &scope);
        // §27.4: the iteration implicitly declares a localparam of the
        // genvar's name in its block, referenceable by hierarchical name
        // (`b[1].g` is 1). Register it under the block's flat key, like a
        // localparam written in the block; it stays after the loop, as
        // the block does. Only the bare genvar entry is removed below.
        let implicit = elab
            .gen_scope_stack
            .iter()
            .map(String::as_str)
            .chain([scope.as_str(), var.as_str()])
            .collect::<Vec<_>>()
            .join(".");
        elab.set_param(line!(), implicit.clone(), genvar_value(i));
        elab.declared_parameters.insert(implicit);
        with_gen_scope(elab, &scope, |elab| {
            with_constraint_scope(elab, &renamed, Some(var), |elab| {
                elaborate_block_items(&renamed, elab, all_defs)
            })
        })?;
        if trace && (iter_count % 8) == 0 {
            let rss = std::fs::read_to_string("/proc/self/statm")
                .ok()
                .and_then(|s| {
                    s.split_whitespace()
                        .nth(1)
                        .and_then(|n| n.parse::<u64>().ok())
                })
                .map(|p| p * 4096 / (1024 * 1024))
                .unwrap_or(0);
            eprintln!(
                "[xezim][gf] var={} iter={} rss={}MB assigns={} signals={}",
                var,
                iter_count,
                rss,
                elab.continuous_assigns.len(),
                elab.signals.len()
            );
        }
        iter_count += 1;
    }
    elab.remove_param(var);
    // §27.4: bounds must be elaboration-time constants. An unresolvable
    // name in the condition made it evaluate 0 and the whole loop silently
    // elaborated ZERO iterations — hardware vanished without a diagnostic.
    if iter_count == 0 {
        let mut names: Vec<String> = Vec::new();
        collect_ident_names(&gf.cond, &mut names);
        let unresolved: Vec<String> = names
            .into_iter()
            .filter(|n| {
                n != var && !elab.parameters.contains_key(n) && param_fallback_get(n).is_none()
            })
            .collect();
        if !unresolved.is_empty() {
            return Err(format!(
                "generate-for condition references non-constant name(s) {:?}; \
                 generate bounds must be elaboration-time constants \
                 (IEEE 1800-2017 \u{a7}27.4)",
                unresolved
            ));
        }
    }
    Ok(())
}

/// §27.4: the implicit localparams of every loop iteration in `items`,
/// by flat key relative to the definition (`b[1].g`, `a.c[0].j`), for
/// the instance path, which collects a child's parameters from its
/// items and prefixes them with the instance name. The direct path
/// registers the same keys in `elaborate_generate_for`. `params` holds
/// the definition's parameters as this instance bound them, so a bound
/// or condition that reads one (or an enclosing genvar) folds as it
/// does in `expand_generates`.
pub(super) fn implicit_localparams(
    items: &[ModuleItem],
    params: &HashMap<String, Value>,
) -> Vec<(String, Value)> {
    fn walk(
        items: &[ModuleItem],
        env: &mut HashMap<String, Value>,
        scope: &mut Vec<String>,
        out: &mut Vec<(String, Value)>,
    ) {
        // A bound or condition inside a block may read the block's own
        // localparams by bare name; they are in `env` under the block's
        // flat key. Alias them for this level, then restore.
        let mut aliased: Vec<(String, Option<Value>)> = Vec::new();
        if !scope.is_empty() {
            let prefix = format!("{}.", scope.join("."));
            let leaves: Vec<(String, Value)> = env
                .iter()
                .filter_map(|(k, v)| {
                    let leaf = k.strip_prefix(&prefix)?;
                    (!leaf.contains(['.', '['])).then(|| (leaf.to_string(), v.clone()))
                })
                .collect();
            for (leaf, v) in leaves {
                aliased.push((leaf.clone(), env.insert(leaf, v)));
            }
        }
        for item in items {
            match item {
                ModuleItem::GenerateRegion(gr) => walk(&gr.items, env, scope, out),
                ModuleItem::GenerateIf(gi) => {
                    for (bi, (cond, branch)) in gi.branches.iter().enumerate() {
                        let take = match cond {
                            Some(c) => eval_generate_const(c, env) != 0,
                            None => true,
                        };
                        if !take {
                            continue;
                        }
                        if gi.branch_direct.get(bi) == Some(&true) {
                            walk(branch, env, scope, out);
                        } else {
                            let label = gi.branch_labels.get(bi).and_then(|l| l.as_ref());
                            scope.push(gen_scope_name(label, &gi.implicit_name));
                            walk(branch, env, scope, out);
                            scope.pop();
                        }
                        break;
                    }
                }
                ModuleItem::GenerateCase(gc) => {
                    let sel = eval_generate_const(&gc.selector, env);
                    let chosen = gc
                        .arms
                        .iter()
                        .find(|arm| {
                            !arm.values.is_empty()
                                && arm
                                    .values
                                    .iter()
                                    .any(|v| eval_generate_const(v, env) == sel)
                        })
                        .or_else(|| gc.arms.iter().find(|arm| arm.values.is_empty()));
                    if let Some(arm) = chosen {
                        if arm.direct {
                            walk(&arm.items, env, scope, out);
                        } else {
                            scope.push(gen_scope_name(arm.label.as_ref(), &gc.implicit_name));
                            walk(&arm.items, env, scope, out);
                            scope.pop();
                        }
                    }
                }
                ModuleItem::GenerateFor(gf) => {
                    let Ok(values) = generate_for_values(gf, env) else {
                        continue;
                    };
                    let saved = env.get(&gf.var).cloned();
                    for i in values {
                        env.insert(gf.var.clone(), genvar_value(i));
                        scope.push(format!(
                            "{}[{}]",
                            gen_scope_name(gf.name.as_ref(), &gf.implicit_name),
                            i
                        ));
                        out.push((
                            format!("{}.{}", scope.join("."), gf.var),
                            genvar_value(i),
                        ));
                        walk(&gf.items, env, scope, out);
                        scope.pop();
                    }
                    match saved {
                        Some(v) => {
                            env.insert(gf.var.clone(), v);
                        }
                        None => {
                            env.remove(&gf.var);
                        }
                    }
                }
                _ => {}
            }
        }
        for (leaf, saved) in aliased.into_iter().rev() {
            match saved {
                Some(v) => {
                    env.insert(leaf, v);
                }
                None => {
                    env.remove(&leaf);
                }
            }
        }
    }
    let mut out = Vec::new();
    walk(items, &mut params.clone(), &mut Vec::new(), &mut out);
    out
}
