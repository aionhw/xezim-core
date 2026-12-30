//! Net delays, aliases, driver resolution and bidirectional switches.

use super::*;

/// §6.7.1 / §10.3.3 / §28.16: apply each recorded NET delay (`wire #2 w;`)
/// to the net, whatever drives it.
///
/// A net delay delays every driver of the net — an `assign` written apart
/// from the declaration, a port connection that brings a sub-module output
/// in, a gate, a UDP. Only the declaration-assignment form used to see it
/// (and that delay is the assignment's own, §10.3.3), so `wire #2 w;
/// assign w = a;` tracked `a` undelayed, at the top and inside instances.
///
/// The delay acts on the net's RESOLVED value, after the drivers' own
/// delays: `wire #2 w; assign #3 w = a;` is two inertial stages, so a
/// 4-unit pulse on `a` survives both (a single `#5` would swallow it), and a
/// pulse shorter than 2 on the resolved value of several drivers is
/// swallowed even when no single driver's pulse is.
///
/// When a scalar net's only driver is an undelayed `assign` onto the whole
/// net, the net delay simply becomes that driver's delay. Otherwise
/// (several drivers, a driver with its own delay, a select or concatenation
/// target, a UDP, a vector net) the drivers are moved onto a hidden
/// driver-side net `<net>$netdrv` of the same kind, and the net follows it
/// through delayed continuous assignments — one, or one per bit of a
/// §10.3.3, §32.4.4: keep each explicitly delayed vector input connection
/// ahead of potential per-bit SDF interconnect delays. The simulator can
/// annotate the receiver at run time, after its combinational plan is built.
pub fn stage_delayed_sdf_inputs(elab: &mut ElaboratedModule) {
    let is_receiver = |elab: &ElaboratedModule, name: &str| {
        elab.signals.get(name).is_some_and(|signal| {
            signal.width > 1
                && matches!(signal.direction, Some(PortDirection::Input | PortDirection::Inout))
        })
    };
    let pending = std::mem::take(&mut elab.pending_cont_assign);
    for recipe in pending {
        if recipe.extras.as_deref().is_some_and(|extra| {
            extra.delay_source.is_some() || extra.delay_fall_source.is_some() || extra.delay_off_source.is_some()
        }) && ident_flat_name(&recipe.materialize_lhs())
                .is_some_and(|name| is_receiver(elab, &name))
        {
            elab.continuous_assigns.push(recipe.materialize(&elab.parameters));
        } else {
            elab.pending_cont_assign.push(recipe);
        }
    }
    let mut stages = Vec::new();
    for (index, ca) in elab.continuous_assigns.iter_mut().enumerate() {
        if !cont_assign_has_own_delay(ca) && ca.delay_exprs().is_none() {
            continue;
        }
        let Some(receiver) = ca.lhs_ident_name().map(|name| name.into_owned()) else {
            continue;
        };
        let Some(signal) = elab.signals.get(&receiver).filter(|signal| {
            signal.width > 1
                && matches!(signal.direction, Some(PortDirection::Input | PortDirection::Inout))
        }) else {
            continue;
        };
        // Distinct from names used by elaboration's net-delay and driver stages.
        let driver = format!("{receiver}$sdf_driver{index}");
        let mut new_signal = signal.clone();
        new_signal.name = driver.clone().into();
        new_signal.direction = None;
        let lhs = &mut ca.make_full_mut().lhs;
        let span = lhs.span;
        *lhs = make_ident_expr(&driver);
        lhs.span = span;
        stages.push((receiver, driver, new_signal));
    }
    for (receiver, driver, signal) in stages {
        elab.signals.insert(driver.clone(), signal);
        elab.nets.insert(driver.clone());
        elab.continuous_assigns.push(ContinuousAssignment::plain(
            make_ident_expr(&receiver),
            make_ident_expr(&driver),
        ));
    }
}

/// §10.11 bit-overlay (constant_select / concatenation) net aliases.
///
/// Each alias statement overlays a flat W-bit integer across every operand's
/// ordered slice sequence; bit k of the overlay is the same wire as bit k of
/// every other operand, and aliasing is transitive across statements. This
/// pass unions every (net, bit) that must share one physical wire (via a
/// union-find over concrete bits), fuses each connected component onto one
/// canonical 1-bit cell, reassembles each participating net from its cells,
/// and retargets their continuous-assignment drivers, so all reads and
/// writes of any member agree with the shared wire(s).
pub fn apply_alias_overlays(elab: &mut ElaboratedModule) {
    if elab.alias_slice_groups.is_empty() {
        return;
    }
    let groups = std::mem::take(&mut elab.alias_slice_groups);
    // Child drivers normally remain recipes until simulator initialization.
    // Only the drivers that touch participating nets need to be expanded.
    let alias_nets: HashSet<&str> = groups.iter()
        .flat_map(|group| group.operands.iter().flatten().map(|(name, _, _)| name.as_str()))
        .collect();
    for pending in std::mem::take(&mut elab.pending_cont_assign) {
        let lhs = pending.materialize_lhs();
        let mut targets = Vec::new();
        lvalue_nets(&lhs, &|name| alias_nets.contains(name), &mut targets);
        if targets.is_empty() {
            elab.pending_cont_assign.push(pending);
        } else {
            elab.continuous_assigns.push(pending.materialize(&elab.parameters));
        }
    }

    // Union-find over concrete (net, bit) slots. Within a statement, every
    // slot at overlay bit k (0 = overlay LSB) is the same wire. Across
    // statements, a (net, bit) reused in two statements merges its wires
    // transitively; distinct overlay bits never mix, so each component is a
    // single physical bit.
    let mut uf: std::collections::HashMap<(String, i64), (String, i64)> =
        std::collections::HashMap::new();

    fn root(
        uf: &mut std::collections::HashMap<(String, i64), (String, i64)>,
        a: (String, i64),
    ) -> (String, i64) {
        let mut cur = a;
        loop {
            match uf.get(&cur) {
                Some(parent) => {
                    if *parent == cur {
                        return cur;
                    }
                    let grand = parent.clone();
                    // path compression
                    let target = match uf.get(&grand) {
                        Some(g) => g.clone(),
                        None => grand,
                    };
                    uf.insert(cur.clone(), target.clone());
                    cur = target;
                }
                None => {
                    uf.insert(cur.clone(), cur.clone());
                    return cur;
                }
            }
        }
    }

    // Union every slot at overlay bit k of a statement with the first.
    for group in &groups {
        let ov_w: u64 = group.operands[0].iter().map(|s| s.2).sum();
        if ov_w == 0 {
            continue;
        }
        // slots[k] = the concrete (net, bit) occupying overlay bit k.
        // Ordinary approach: build a per-bit representative via the first slot
        // encountered, unioning subsequent slots against it.
        let mut first: std::collections::HashMap<i64, Option<(String, i64)>> =
            Default::default();
        for op in &group.operands {
            let mut cum = 0u64;
            for (base, base_offset, w) in op {
                let slice_lo = ov_w.saturating_sub(cum + w);
                for j in 0..*w {
                    let ov_bit = (slice_lo + j) as i64;
                    let slot = (base.clone(), *base_offset + j as i64);
                    match first.entry(ov_bit).or_insert(None) {
                        Some(rep) => {
                            let r1 = root(&mut uf, slot);
                            let r2 = root(&mut uf, rep.clone());
                            uf.insert(r1, r2);
                        }
                        None => {
                            *first.get_mut(&ov_bit).unwrap() = Some(slot);
                        }
                    }
                }
                cum += w;
            }
        }
    }

    // Canonical cell name per component representative, and (net, bit) ->
    // (cell, 0) for every aliased bit.
    let mut canon_of: HashMap<(String, i64), String> = HashMap::default();
    let mut bit_alias: std::collections::HashMap<(String, i64), (String, i64)> =
        std::collections::HashMap::new();
    let mut participating: HashSet<String> = HashSet::default();
    let mut next_canon = 0usize;
    for group in &groups {
        for op in &group.operands {
            for (base, base_offset, w) in op {
                for j in 0..*w {
                    let slot = (base.clone(), *base_offset + j as i64);
                    let r = root(&mut uf, slot.clone());
                    let cell = if let Some(c) = canon_of.get(&r) {
                        c.clone()
                    } else {
                        let c = format!("alias$w<{next_canon}>");
                        next_canon += 1;
                        elab.signals.insert(
                            c.clone(),
                            Signal {
                                name: c.clone().into(),
                                width: 1,
                                is_signed: false,
                                is_real: false,
                                is_const: false,
                                direction: None,
                                value: Value::all_z(1).into(),
                                type_name: None,
                            },
                        );
                        elab.nets.insert(c.clone());
                        if let Some(kind) = elab.resolved_net_kinds.get(base).cloned() {
                            elab.resolved_net_kinds.insert(c.clone(), kind);
                        }
                        canon_of.insert(r, c.clone());
                        c
                    };
                    bit_alias.insert(slot, (cell, 0));
                    participating.insert(base.clone());
                }
            }
        }
    }

    apply_alias_overlay_to_nets(elab, &participating, &bit_alias);
}

/// Own the non-aliased bits of each participating net in per-bit cells,
/// reassemble each participating net from its cells, and retarget every
/// continuous-assignment driver of a participating net bit to its cell.
fn apply_alias_overlay_to_nets(
    elab: &mut ElaboratedModule,
    participating: &HashSet<String>,
    bit_alias: &std::collections::HashMap<(String, i64), (String, i64)>,
) {
    // Non-aliased net bit k -> its own 1-bit cell `{net}$al${k}`.
    let mut own_bit: std::collections::HashMap<(String, i64), String> =
        std::collections::HashMap::new();
    for net in participating {
        let width = match elab.signals.get(net).map(|s| s.width) {
            Some(w) if w > 0 => w,
            _ => continue,
        };
        for key in (0..width as i64)
            .filter(|k| !bit_alias.contains_key(&(net.clone(), *k)))
        {
            let cell = format!("{net}$al${key}");
            elab.signals.insert(
                cell.clone(),
                Signal {
                    name: cell.clone().into(),
                    width: 1,
                    is_signed: false,
                    is_real: false,
                    is_const: false,
                    direction: None,
                    value: Value::all_z(1).into(),
                    type_name: None,
                },
            );
            elab.nets.insert(cell.clone());
            if let Some(kind) = elab.resolved_net_kinds.get(net).cloned() {
                elab.resolved_net_kinds.insert(cell.clone(), kind);
            }
            own_bit.insert((net.clone(), key), cell);
        }
    }
    // Reassemble each participating net: `net = {bit N-1 .. bit 0}`.
    let orig_len = elab.continuous_assigns.len();
    for net in participating {
        let width = match elab.signals.get(net).map(|s| s.width) {
            Some(w) if w > 0 => w,
            _ => continue,
        };
        let mut bits: Vec<Expression> = Vec::with_capacity(width as usize);
        for k in (0..width as i64).rev() {
            let src = match bit_alias.get(&(net.clone(), k)) {
                Some((c, p)) => make_bit_sel_idx(c, *p),
                None => make_ident_expr(&own_bit[&(net.clone(), k)]),
            };
            bits.push(src);
        }
        let rhs = Expression::new(ExprKind::Concatenation(bits), Span::dummy());
        elab.continuous_assigns.push(ContinuousAssignment::plain(
            make_ident_expr(net),
            rhs,
        ));
    }
    // Retarget existing (pre-reassembly) continuous assignments that write
    // participating bits, then keep the reassembly CAs appended after them.
    let reassembly_cas = elab.continuous_assigns[orig_len..].to_vec();
    let mut new_cas: Vec<ContinuousAssignment> = Vec::new();
    for i in 0..orig_len {
        let mut ca = elab.continuous_assigns[i].clone();
        if ca.lhs_ident_name().is_some_and(|name| participating.contains(name.as_ref())) {
            ca.make_full_mut();
        }
        if let ContinuousAssignment::Full(f) = &ca {
            let Some(parts) =
                split_lvalue_bits(elab, &f.lhs, participating, bit_alias, &own_bit)
            else {
                new_cas.push(ca);
                continue;
            };
            for part in parts {
                let rhs = bit_of_expr(&f.rhs, part.bit_idx, part.total);
                new_cas.push(ContinuousAssignment::with_same_metadata(
                    part.lhs,
                    rhs,
                    &ca,
                ));
            }
        } else {
            // A PlainLink lhs reads the (now reassembled) net; leave it.
            new_cas.push(ca);
        }
    }
    new_cas.extend(reassembly_cas);
    elab.continuous_assigns = new_cas;
}

/// Index expression `base[bit]`.
fn make_bit_sel_idx(base: &str, bit: i64) -> Expression {
    Expression::new(
        ExprKind::Index {
            expr: Box::new(make_ident_expr(base)),
            index: Box::new(make_udp_int_expr(bit)),
        },
        Span::dummy(),
    )
}

/// An lvalue `cell[bit]`.
fn make_bit_sel_lvalue(cell: &str, bit: i64) -> Expression {
    Expression::new(
        ExprKind::Index {
            expr: Box::new(make_ident_expr(cell)),
            index: Box::new(make_udp_int_expr(bit)),
        },
        Span::dummy(),
    )
}

/// The bit `j` of a width-`total` value expression, as a 1-bit expression.
fn bit_of_expr(e: &Expression, j: u32, total: u32) -> Expression {
    if total == 1 && j == 0 {
        return e.clone();
    }
    let sized = make_syscall(
        "$__xz_size_cast",
        vec![make_udp_int_expr(total as i64), e.clone()],
        e.span,
    );
    Expression::new(
        ExprKind::Index {
            expr: Box::new(sized),
            index: Box::new(make_udp_int_expr(j as i64)),
        },
        e.span,
    )
}

/// One per-bit write of a contact assignment lvalue.
struct WriteBit {
    lhs: Expression,
    bit_idx: u32,
    total: u32,
}

fn split_lvalue_bits(
    elab: &ElaboratedModule,
    lhs: &Expression,
    participating: &HashSet<String>,
    bit_alias: &std::collections::HashMap<(String, i64), (String, i64)>,
    own_bit: &std::collections::HashMap<(String, i64), String>,
) -> Option<Vec<WriteBit>> {
    let mut bits: Vec<(String, i64)> = Vec::new();
    collect_lvalue_bits(elab, lhs, &mut bits)?;
    let total = bits.len() as u32;
    if total == 0 || !bits.iter().any(|(n, _)| participating.contains(n)) {
        return None;
    }
    let mut out = Vec::with_capacity(total as usize);
    for (p, (net, k)) in bits.into_iter().enumerate() {
        let src_bit = total - 1 - p as u32;
        let lhs = if let Some((cell, bit)) = bit_alias.get(&(net.clone(), k)) {
            make_bit_sel_lvalue(cell, *bit)
        } else if let Some(cell) = own_bit.get(&(net.clone(), k)) {
            make_ident_expr(cell)
        } else {
            let label = alias_packed_label(elab, &net, k);
            make_bit_sel_lvalue(&net, label)
        };
        out.push(WriteBit { lhs, bit_idx: src_bit, total });
    }
    (!out.is_empty()).then_some(out)
}

/// Push absolute base bits an lvalue writes, most-significant first.
fn collect_lvalue_bits(
    elab: &ElaboratedModule,
    e: &Expression,
    out: &mut Vec<(String, i64)>,
) -> Option<()> {
    match &e.kind {
        ExprKind::Paren(x) => collect_lvalue_bits(elab, x, out),
        ExprKind::Concatenation(parts) => {
            let mut tmp: Vec<(String, i64)> = Vec::new();
            for p in parts {
                collect_lvalue_bits(elab, p, &mut tmp)?;
            }
            out.extend(tmp);
            Some(())
        }
        ExprKind::Ident(h) if h.path.iter().all(|s| s.selects.is_empty()) => {
            let name = h
                .path
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join(".");
            let width = match elab.signals.get(&name).map(|s| s.width) {
                Some(w) if w > 0 => w,
                _ => return None,
            };
            for k in (0..width as i64).rev() {
                out.push((name.clone(), k));
            }
            Some(())
        }
        ExprKind::Index { expr: base, index } => {
            let k = const_eval_i64_with_params(index, Some(&elab.parameters))?;
            let (name, _w) = packed_select_base(elab, base)?;
            let bit = alias_packed_offset(elab, &name, k);
            out.push((name, bit));
            Some(())
        }
        ExprKind::RangeSelect(bx_range_select) => {
            let (base, left, right, kind) = (&bx_range_select.expr, &bx_range_select.left, &bx_range_select.right, &bx_range_select.kind);
            let l = const_eval_i64_with_params(left, Some(&elab.parameters))?;
            let r = const_eval_i64_with_params(right, Some(&elab.parameters))?;
            let (lo, hi) = match kind {
                RangeKind::Constant => (l.min(r), l.max(r)),
                RangeKind::IndexedUp if r > 0 => (l, l + r - 1),
                RangeKind::IndexedDown if r > 0 => (l - r + 1, l),
                _ => return None,
            };
            let (name, _w) = packed_select_base(elab, base)?;
            let a = alias_packed_offset(elab, &name, lo);
            let b = alias_packed_offset(elab, &name, hi);
            for bit in (a.min(b)..=a.max(b)).rev() {
                out.push((name.clone(), bit));
            }
            Some(())
        }
        _ => None,
    }
}

/// Flat name + width of a planar packed net select base.
fn packed_select_base(elab: &ElaboratedModule, base: &Expression) -> Option<(String, i64)> {
    let flat = ident_flat_name(base)?;
    if elab.arrays.contains_key(&flat) {
        return None;
    }
    let width = elab.signals.get(&flat).map(|s| s.width)?;
    let _ = width;
    Some((flat, width as i64))
}

/// hidden net's drivers.
pub fn apply_net_delays(elab: &mut ElaboratedModule) {
    if elab.net_delays.is_empty() {
        return;
    }
    let mut delays = std::mem::take(&mut elab.net_delays);
    // A later variable redeclaration (`output o; reg o;`) unmade the net.
    delays.retain(|n, _| elab.nets.contains(n) && elab.signals.contains_key(n));
    // §28.16.2: the third delay of a trireg is its charge decay time, not a
    // turn-off delay (a trireg never turns off). An unpacked array of
    // triregs keeps the old reading.
    for (n, d) in delays.iter_mut() {
        if !matches!(
            elab.resolved_net_kinds.get(n),
            Some(ResolvedNetKind::ChargeStorage(_))
        ) || elab.arrays.contains_key(n)
        {
            continue;
        }
        // The decayed x reaches the net through its own delay to x, the
        // smaller of rise and fall, which counts toward the decay time.
        let to_x = d.0.min(d.1.unwrap_or(d.0));
        if let Some(t) = d.2.take().filter(|&t| t > 0) {
            elab.charge_decays.insert(n.clone(), t.saturating_sub(to_x).max(1));
        }
        if let Some(exprs) = d.3.as_mut() {
            exprs[2] = None;
        }
    }
    delays.retain(|_, (rise, fall, off, exprs)| {
        *rise != 0
            || fall.unwrap_or(0) != 0
            || off.unwrap_or(0) != 0
            || exprs.as_ref().is_some_and(|e| e.iter().any(Option::is_some))
    });
    if delays.is_empty() {
        return;
    }
    // §23.3.3.7 port collapsing: an OUTPUT port bound to a whole delayed net
    // (through any depth of such ports) is that same net. Its drivers drive
    // the delayed net, and the port reads the net's delayed value, as the
    // reference shows it from inside the instance.
    // An output connection is the synthesized `actual = port` assign of a
    // port whose actual is a whole net (`port_aliases`).
    let out_conns: Vec<(String, String)> = if elab.port_aliases.is_empty() {
        Vec::new()
    } else {
        elab.continuous_assigns
            .iter()
            .filter(|ca| ca.origin().is_none())
            .filter_map(|ca| {
                let port = ca.rhs_ident_name()?;
                let actual = ca.lhs_ident_name()?;
                (elab.port_aliases.get(port.as_ref()).map(SharedName::as_str) == Some(actual.as_ref())
                    && elab.nets.contains(port.as_ref()))
                    .then(|| (port.into_owned(), actual.into_owned()))
            })
            .collect()
    };
    let mut merged: HashMap<String, String> = HashMap::default();
    loop {
        let mut grew = false;
        for (port, actual) in &out_conns {
            if merged.contains_key(port) || delays.contains_key(port) {
                continue;
            }
            if let Some(root) = delays
                .contains_key(actual)
                .then(|| actual.clone())
                .or_else(|| merged.get(actual).cloned())
            {
                merged.insert(port.clone(), root);
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    let is_net = |n: &str| delays.contains_key(n) || merged.contains_key(n);
    let targets_of = |e: &Expression| -> Vec<(String, bool)> {
        let mut v = Vec::new();
        lvalue_nets(e, &is_net, &mut v);
        v
    };
    // Sub-module drivers may still be pending; bring in the ones that write
    // a delayed net (one target rewrite each — the fold below does the same).
    if !elab.pending_cont_assign.is_empty() {
        let pending = std::mem::take(&mut elab.pending_cont_assign);
        for p in pending {
            let lhs = p.materialize_lhs();
            if targets_of(&lhs).iter().any(|(n, _)| is_net(n)) {
                let ca = p.materialize(&elab.parameters);
                elab.continuous_assigns.push(ca);
            } else {
                elab.pending_cont_assign.push(p);
            }
        }
    }
    if !merged.is_empty() {
        // Drop each merged port's connection (`actual = port`), move the
        // port's own drivers onto the delayed net, and let the port follow it.
        let is_connection = |ca: &ContinuousAssignment| {
            ca.origin().is_none()
                && ca.rhs_ident_name().is_some_and(|p| {
                    merged.contains_key(p.as_ref())
                        && ca.lhs_ident_name().as_deref()
                            == elab.port_aliases.get(p.as_ref()).map(SharedName::as_str)
                })
        };
        let mut cas = std::mem::take(&mut elab.continuous_assigns);
        cas.retain(|ca| !is_connection(ca));
        for ca in cas.iter_mut() {
            match ca {
                ContinuousAssignment::PlainLink { lhs, .. } => {
                    if let Some(root) = merged.get(lhs.as_str()) {
                        *lhs = root.as_str().into();
                    }
                }
                ContinuousAssignment::Full(f) => {
                    for (n, _) in targets_of(&f.lhs) {
                        if let Some(root) = merged.get(&n) {
                            retarget_lvalue_net(&mut f.lhs, &n, root);
                        }
                    }
                }
            }
        }
        for u in elab.udp_instances.iter_mut() {
            for (n, _) in targets_of(&u.output) {
                if let Some(root) = merged.get(&n) {
                    retarget_lvalue_net(&mut u.output, &n, root);
                }
            }
        }
        let mut members: Vec<(&String, &String)> = merged.iter().collect();
        members.sort();
        for (port, root) in members {
            cas.push(ContinuousAssignment::plain(
                make_ident_expr(port),
                make_ident_expr(root),
            ));
        }
        elab.continuous_assigns = cas;
    }
    let is_net = |n: &str| delays.contains_key(n);
    let targets_of = |e: &Expression| -> Vec<(String, bool)> {
        let mut v = Vec::new();
        lvalue_nets(e, &is_net, &mut v);
        v
    };
    // Per delayed net: its driving assigns, and whether some driver needs
    // the net to be a stage of its own.
    let mut drivers: HashMap<String, Vec<usize>> = HashMap::default();
    let mut staged: HashSet<String> = HashSet::default();
    let mut gate_staged: HashSet<String> = HashSet::default();
    for (i, ca) in elab.continuous_assigns.iter().enumerate() {
        // PlainLink: the lhs is a single whole net — read its name directly
        // instead of materializing a fresh Expression AST and re-traversing
        // it (`lhs_expr()` allocates an Ident for every PlainLink).
        let ts: Vec<(String, bool)> = match ca {
            ContinuousAssignment::PlainLink { lhs, .. } if is_net(lhs.as_str()) => {
                vec![(lhs.as_str().to_owned(), true)]
            }
            _ => targets_of(&ca.lhs_expr()),
        };
        let own_delay = ca.delay() != 0 || ca.delay_fall().is_some() || ca.delay_off().is_some();
        let gate_delay = !own_delay && cont_assign_has_own_delay(ca);
        for (n, whole) in ts.iter().filter(|(n, _)| is_net(n)) {
            let ds = drivers.entry(n.clone()).or_default();
            ds.push(i);
            // §10.3.3, §28.16: a zero-rise primitive with a fall delay
            // needs its own stage before the net's declaration delay.
            // §28.12: keep implicit supply, pull and charge drivers on
            // their existing path; extra stages can lose their strengths.
            // Keep existing names that would collide with the new stage.
            let gate_delay = gate_delay
                && (gate_tristate_parts(ca).is_none() || tristate_takes_stage(ca))
                && !elab.supply_nets.contains(n)
                && !matches!(
                    elab.resolved_net_kinds.get(n),
                    Some(ResolvedNetKind::Tri0)
                        | Some(ResolvedNetKind::Tri1)
                        | Some(ResolvedNetKind::ChargeStorage(_))
                )
                && !elab.signals.contains_key(&format!("{n}$netdrv"))
                && !elab.parameters.contains_key(&format!("{n}$netdrv"))
                && !elab.arrays.contains_key(&format!("{n}$netdrv"));
            if own_delay || ts.len() > 1 || !whole || ds.len() > 1 {
                staged.insert(n.clone());
                gate_staged.remove(n);
            } else if gate_delay {
                staged.insert(n.clone());
                gate_staged.insert(n.clone());
            }
        }
    }
    for u in &elab.udp_instances {
        for (n, _) in targets_of(&u.output) {
            if is_net(&n) {
                drivers.entry(n.clone()).or_default();
                gate_staged.remove(&n);
                staged.insert(n);
            }
        }
    }
    let mut names: Vec<String> = drivers.keys().cloned().collect();
    names.sort();
    for net in names {
        let (rise, fall, off, delay_exprs) = delays.remove(&net).unwrap();
        let (width, is_real) = elab
            .signals
            .get(&net)
            .map_or((1, false), |s| (s.width, s.is_real));
        // §28.16: a vector net's delay acts on each BIT — a bit that changes
        // keeps its own schedule when another changes a tick later, and each
        // bit's transition picks rise, fall or turn-off for itself. The
        // simulator's delayed update is per signal, so a vector net takes the
        // driver-net route and follows it bit by bit.
        let per_bit = width > 1 && !is_real;
        // §28.16 on an UNPACKED ARRAY of nets: the net delay applies per
        // element, and the runtime addresses elements through const_elem_ref
        // cells. A whole-net `$netdrv`/`$netbit<i>` stage is fundamentally
        // incompatible with that scalar-cell addressing — it re-routes each
        // element write into a merged vector and the element never sees its
        // own schedule. Push the delay onto each element's driver assignment
        // instead and let the runtime's element path apply it (the same path
        // a `#d` on `assign w[i] = e` already takes). A driver that targets
        // the whole array (`assign w = {…}`) is also delayed here.
        let unpacked = elab.unpacked_decl_dims.get_shared(&net).is_some();
        let array_stage = unpacked
            && elab.arrays.contains_key(&net)
            && drivers[&net]
                .iter()
                .any(|&i| cont_assign_has_own_delay(&elab.continuous_assigns[i])
                    || elab.continuous_assigns[i].delay_exprs().is_some());
        if unpacked && !array_stage {
            if gate_staged.contains(&net) || drivers.get(&net).is_some_and(|v| !v.is_empty()) {
                for &i in drivers.get(&net).map(Vec::as_slice).unwrap_or(&[]) {
                    let ca = &mut elab.continuous_assigns[i];
                    ca.set_delay(rise);
                    if let Some(f) = fall {
                        ca.set_delay_fall(Some(f));
                    }
                    if let Some(o) = off {
                        ca.set_delay_off(Some(o));
                    }
                    ca.set_delay_select(Some((0, width, false)));
                }
            }
            continue;
        }
        if gate_staged.contains(&net)
            && !per_bit
            && gate_tristate_parts(&elab.continuous_assigns[drivers[&net][0]]).is_none()
        {
            // §28.4/§28.5: retain z→x even on the delayed evaluator path.
            // A conditional ending in z could be a MOS or a buf input;
            // those indistinguishable lowered forms keep the old path.
            let ca = elab.continuous_assigns[drivers[&net][0]].make_full_mut();
            ca.rhs = Expression::new(
                ExprKind::Binary {
                    op: BinaryOp::BitXor,
                    left: Box::new(ca.rhs.clone()),
                    right: Box::new(make_fill_expr(false, ca.rhs.span)),
                },
                ca.rhs.span,
            );
        }
        if !staged.contains(&net) && !per_bit && delay_exprs.is_none() {
            // A constant delay is already rounded to ticks and can be applied
            // directly to the lone driver. A variable net delay must evaluate
            // in the declaring net's time precision, even if a different
            // module supplied the driver, so it keeps a separate stage.
            let ca = &mut elab.continuous_assigns[drivers[&net][0]];
            // §28.16: this is a net delay, even on a [0:0] vector.
            ca.set_delay_select(Some((0, width, false)));
            ca.set_delay(rise);
            ca.set_delay_fall(fall);
            ca.set_delay_off(off);
            continue;
        }
        // The driver side: a copy of the net, same kind and shape.
        let drv = format!("{net}$netdrv");
        let mut sig = elab.signals[&net].clone();
        sig.name = drv.clone().into();
        sig.direction = None;
        elab.signals.insert(drv.clone(), sig);
        elab.nets.insert(drv.clone());
        // §7.6/§10.3.3: an unpacked array of nets staged for a net delay keeps
        // its element geometry so `w[i]` lvalue/rvalue selects address the
        // driver side the same way they address the net.
        if let Some(dims) = elab.unpacked_decl_dims.get_shared(&net).cloned() {
            elab.unpacked_decl_dims.insert(drv.clone(), dims);
        }
        if array_stage {
            elab.arrays.insert(drv.clone(), elab.arrays[&net]);
        }
        if elab.descending_arrays.contains(&net) {
            elab.descending_arrays.insert(drv.clone());
        }
        // §6.6.4: the charge stays on the trireg itself, so its driver side
        // goes to z when the drivers turn off (`charge_decay_stage`).
        if let Some(k) = elab.resolved_net_kinds.get(&net).cloned()
            && !matches!(k, ResolvedNetKind::ChargeStorage(_))
        {
            elab.resolved_net_kinds.insert(drv.clone(), k);
        }
        if let Some(v) = elab.ascending_packed.get(&net).copied() {
            elab.ascending_packed.insert(drv.clone(), v);
        }
        if let Some(v) = elab.packed_full_dims.get_shared(&net).cloned() {
            elab.packed_full_dims.insert(drv.clone(), v);
        }
        if let Some(v) = elab.packed_signal_elem_widths.get(&net).copied() {
            elab.packed_signal_elem_widths.insert(drv.clone(), v);
        }
        if let Some(v) = elab.packed_struct_fields.get_shared(&net).cloned() {
            elab.packed_struct_fields.insert(drv.clone(), v);
        }
        if let Some(v) = elab.var_decl_types.get(&net).cloned() {
            elab.var_decl_types.insert(drv.clone(), v);
        }
        // A gate's §28.4 z→x rule and fall delay belong to its output.
        if elab.gate_driven_nets.remove(&net) {
            elab.gate_driven_nets.insert(drv.clone());
        }
        if let Some(f) = elab.gate_fall_delays.remove(&net) {
            elab.gate_fall_delays.insert(drv.clone(), f);
        }
        for &i in drivers.get(&net).map(|v| v.as_slice()).unwrap_or(&[]) {
            match &mut elab.continuous_assigns[i] {
                ContinuousAssignment::PlainLink { lhs, .. } => {
                    if lhs.as_str() == net.as_str() {
                        *lhs = drv.as_str().into();
                    }
                }
                ContinuousAssignment::Full(f) => retarget_lvalue_net(&mut f.lhs, &net, &drv),
            }
        }
        for u in elab.udp_instances.iter_mut() {
            retarget_lvalue_net(&mut u.output, &net, &drv);
        }
        if array_stage {
            let (lo, hi, elem_width) = elab.arrays[&net];
            for i in lo.min(hi)..=lo.max(hi) {
                elab.continuous_assigns.push(ContinuousAssignment::with_extras(
                    make_bit_sel_lvalue(&net, i),
                    make_bit_sel_idx(&drv, i),
                    rise,
                    false,
                    fall,
                    off,
                    None,
                    delay_exprs.clone(),
                    Some((0, elem_width, false)),
                    None,
                ));
            }
            continue;
        }
        if !per_bit {
            elab.continuous_assigns.push(ContinuousAssignment::with_extras(
                make_ident_expr(&net),
                make_ident_expr(&drv),
                rise,
                false,
                fall,
                off,
                None,
                delay_exprs.clone(),
                None,
                None,
            ));
            continue;
        }
        // One delayed scalar stage per bit (`<net>$netbit<i>` follows physical
        // bit i of the driver net), then the net is their concatenation.
        let mut bits: Vec<Expression> = Vec::with_capacity(width as usize);
        for i in 0..width {
            let b = format!("{net}$netbit{i}");
            elab.signals.insert(
                b.clone(),
                Signal {
                    name: b.clone().into(),
                    width: 1,
                    is_signed: false,
                    is_real: false,
                    is_const: false,
                    direction: None,
                    value: Value::all_z(1).into(),
                    type_name: None,
                },
            );
            elab.nets.insert(b.clone());
            let bit_of_drv = Expression::new(
                ExprKind::Binary {
                    op: BinaryOp::ShiftRight,
                    left: Box::new(make_ident_expr(&drv)),
                    right: Box::new(make_udp_int_expr(i as i64)),
                },
                Span::dummy(),
            );
            elab.continuous_assigns.push(ContinuousAssignment::with_extras(
                make_ident_expr(&b),
                bit_of_drv,
                rise,
                false,
                fall,
                off,
                None,
                delay_exprs.clone(),
                None,
                None,
            ));
            bits.push(make_ident_expr(&b));
        }
        bits.reverse();
        elab.continuous_assigns.push(ContinuousAssignment::plain(
            make_ident_expr(&net),
            Expression::new(ExprKind::Concatenation(bits), Span::dummy()),
        ));
    }
}

/// A driver a tristate PRIMITIVE produced (`bufif*`/`notif*`, the MOS
/// switches): elaboration lowers each to `ctl ? data : 'z` and marks it as
/// synthesized (no `origin`). Returns `(ctl, data)`. A user-written `assign
/// w = en ? d : 'z` has an origin and keeps the ordinary `?:` semantics.
/// §28.12: a primitive that drives at a strength of its own is the same
/// conditional inside a strength marker, `$__pull(ctl ? data : 'z, pair)`.
fn gate_tristate_parts(ca: &ContinuousAssignment) -> Option<(&Expression, &Expression)> {
    let f = ca.as_full()?;
    if f.origin().is_some() {
        return None;
    }
    match &super::nettypes::unmarked_driver(&f.rhs)?.kind {
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } if is_unbased_z(else_expr) =>
        {
            Some((condition, then_expr))
        }
        _ => None,
    }
}

/// §10.3.3, §28.16: does this driver delay its own transitions? A primitive
/// with a zero rise delay and a fall delay (`buf #(0, 5)`) does, and so does
/// one with an explicit zero delay (`buf #0`, §4.9.1).
pub(super) fn cont_assign_has_own_delay(ca: &ContinuousAssignment) -> bool {
    ca.delay() != 0
        || ca.delay_fall().is_some()
        || ca.delay_off().is_some()
        || ca.gate_delay_fall().is_some()
}

/// §10.3.3, §4.9.1: is every delay `ca` gives a constant zero (`#0`,
/// `#(0, 0)`, `buf #0`, or no delay at all)?
pub(super) fn cont_assign_delays_are_zero(ca: &ContinuousAssignment) -> bool {
    ca.delay() == 0
        && ca.delay_fall().unwrap_or(0) == 0
        && ca.delay_off().unwrap_or(0) == 0
        && ca.gate_delay_fall().unwrap_or(0) == 0
        && ca.delay_exprs().is_none()
}

/// §10.3.3, §28.16: does a tristate primitive on a delayed net get a stage
/// for its own fall delay? One that drives strong or at pull keeps the net's
/// delays on its own path, with its strength.
fn tristate_takes_stage(ca: &ContinuousAssignment) -> bool {
    matches!(&ca.rhs_expr().kind, ExprKind::SystemCall(sc) if sc.name == "$__drive" || sc.name == "$__weak")
}

/// True if `e` is the unbased unsized `'z` literal.
fn is_unbased_z(e: &Expression) -> bool {
    matches!(&e.kind, ExprKind::Number(n) if matches!(&**n, NumberLiteral::UnbasedUnsized('z')))
}

/// The signal a driver stage of `net` starts from: the net's own entry. An
/// element of an array of nets (`w[1]`, §7.4.2) has no entry, so its stage
/// takes the array's, at the element's width (`cell_width`). A stage without
/// an entry holds its value, but nothing that reads it sees it change.
fn driver_stage_signal(
    elab: &ElaboratedModule,
    net: &str,
    cell_width: Option<u32>,
) -> Option<Signal> {
    if let Some(sig) = elab.signals.get(net) {
        return Some(sig.clone());
    }
    let width = cell_width?.max(1);
    let mut base = net;
    while let Some(at) = base.rfind('[').filter(|_| base.ends_with(']')) {
        base = &base[..at];
        if let Some(sig) = elab.signals.get(base) {
            let mut sig = sig.clone();
            if !sig.is_real {
                sig.width = width;
                sig.value = Value::all_z(width).into();
            }
            return Some(sig);
        }
    }
    None
}

/// §28.4, §28.7: a tristate primitive whose control is unknown drives `L`
/// or `H`, which the fold tells from `x` by the control (`$__wres_tri`,
/// `$__sres`). Where such a primitive with zero delays (`bufif1 #0`) gets a
/// driver net of its own, the last continuous assignment (`<drv> = ctl ?
/// data : 'z`), its control gets one too (`<drv>c`), updated with the value,
/// and the fold reads `<drv>c ? <drv> : 'z` for the primitive. Returns that
/// expression. A nonzero delay acts on the primitive's output as a whole,
/// which two nets would not keep.
fn split_tristate_stage(elab: &mut ElaboratedModule, drv: &str) -> Option<Expression> {
    let stage = elab.continuous_assigns.last_mut()?;
    let f = stage.make_full_mut();
    if f.origin().is_some() {
        return None;
    }
    let ExprKind::Conditional {
        condition,
        then_expr,
        else_expr,
    } = &f.rhs.kind
    else {
        return None;
    };
    if !is_unbased_z(else_expr) {
        return None;
    }
    let span = f.rhs.span;
    let ctl = Expression::new(
        ExprKind::Unary {
            op: UnaryOp::BitOr,
            operand: condition.clone(),
        },
        span,
    );
    f.rhs = (**then_expr).clone();
    let mut ctl_stage = stage.clone();
    let drvc = format!("{drv}c");
    let c = ctl_stage.make_full_mut();
    c.lhs = make_ident_expr(&drvc);
    c.rhs = ctl;
    elab.continuous_assigns.push(ctl_stage);
    elab.signals.insert(
        drvc.clone(),
        Signal {
            name: drvc.clone().into(),
            width: 1,
            is_signed: false,
            is_real: false,
            is_const: false,
            direction: None,
            value: Value::all_z(1).into(),
            type_name: None,
        },
    );
    Some(make_tristate(make_ident_expr(&drvc), make_ident_expr(drv), span))
}

/// A `k`-bit all-z literal.
fn make_z_fill(k: u32, span: Span) -> Expression {
    Expression::new(
        ExprKind::Number(Box::new(NumberLiteral::Integer {
            size: Some(k),
            signed: false,
            base: NumberBase::Binary,
            value: "z".repeat(k as usize),
            cached_val: crate::ast::cache::LiteralCache::new(None),
        })),
        span,
    )
}

/// §11.5.1: the constant index `index` of a select of the net `base`. An array
/// of instances writes a slice of a net of another scope as
/// `x[($increment(x) == 1) ? down : up]` (§20.7), whose direction is known
/// once that scope is elaborated.
fn net_select_index(base: &Expression, index: &Expression, elab: &ElaboratedModule) -> Option<i64> {
    let constant = |e| const_eval_i64_with_params(e, Some(&elab.parameters));
    if let ExprKind::Conditional {
        condition,
        then_expr,
        else_expr,
    } = &index.kind
        && let ExprKind::Binary {
            op: BinaryOp::Eq,
            left,
            right,
        } = &condition.kind
        && let ExprKind::SystemCall(call) = &left.kind
        && call.name == "$increment"
        && let [queried] = call.args.as_slice()
        && constant(right) == Some(1)
        && let Some(net) = ident_flat_name(base)
        && ident_flat_name(queried).as_ref() == Some(&net)
        && elab.signals.contains_key(&net)
    {
        let descends = !elab.ascending_packed.contains_key(&net)
            && elab
                .packed_full_dims
                .get(&net)
                .and_then(|dims| dims.first())
                .is_none_or(|(l, r)| l >= r);
        return constant(if descends { then_expr } else { else_expr });
    }
    constant(index)
}

/// The constant bit span `(net, lo, hi)` a continuous assign drives: the whole
/// net for a bare name, or the physical bits of a constant bit/part select
/// (`w[3]`, `w[7:2]`, `w[2 +: 4]`). `None` for anything else (a variable
/// index, a multi-dimensional packed net, a concatenation lvalue).
pub(super) fn cont_assign_net_span(
    lhs: &Expression,
    elab: &ElaboratedModule,
    signal_width: Option<u32>,
) -> Option<(String, u32, u32)> {
    let net_width = |n: &str| -> Option<u32> {
        if !elab.nets.contains(n) {
            return None;
        }
        elab.signals.get(n).map(|s| s.width).or(signal_width).filter(|&w| w > 0)
    };
    if let Some(n) = ident_flat_name(lhs) {
        let w = net_width(&n)?;
        return Some((n, 0, w - 1));
    }
    // §7.4.2: the first select of an unpacked array of nets names an
    // ELEMENT, a net of its own, not a bit of one vector.
    let unpacked = |n: &str| {
        elab.arrays.contains_key(n)
            || elab.arrays_2d.contains_key(n)
            || elab.arrays_nd.contains_key(n)
    };
    let (base, l, r) = match &lhs.kind {
        ExprKind::Index { expr, index } => {
            let i = net_select_index(expr, index, elab)?;
            (expr, i, i)
        }
        ExprKind::RangeSelect(bx_range_select1) => {
            let (expr, kind, left, right) = (&bx_range_select1.expr, &bx_range_select1.kind, &bx_range_select1.left, &bx_range_select1.right);
            let a = net_select_index(expr, left, elab)?;
            let b = const_eval_i64_with_params(right, Some(&elab.parameters))?;
            match kind {
                RangeKind::Constant => (expr, a, b),
                RangeKind::IndexedUp if b > 0 => (expr, a + b - 1, a),
                RangeKind::IndexedDown if b > 0 => (expr, a, a - b + 1),
                _ => return None,
            }
        }
        _ => return None,
    };
    let n = ident_flat_name(base).filter(|n| !unpacked(n))?;
    let w = net_width(&n)? as i64;
    // Label → physical bit (§7.4.1). A single non-normalized dimension is
    // recorded in `packed_full_dims`/`ascending_packed`; absence means [w-1:0].
    let phys = |p: i64| -> Option<i64> {
        if let Some(&(_, hi)) = elab.ascending_packed.get(&n) {
            return Some(hi - p);
        }
        match elab.packed_full_dims.get(&n).map(|d| d.as_ref()) {
            None => Some(p),
            Some([(dl, dr)]) if dl >= dr => Some(p - dr),
            Some([(_, dr)]) => Some(dr - p),
            Some(_) => None,
        }
    };
    let (a, b) = (phys(l)?, phys(r)?);
    let (lo, hi) = (a.min(b), a.max(b));
    if lo < 0 || hi >= w {
        return None;
    }
    Some((n, lo as u32, hi as u32))
}

/// §7.2.1, §7.4.1: the bit span a MEMBER of a packed-struct net occupies.
/// A continuous assignment to such a member drives that part of the net,
/// so it takes part in the net's resolution like a bit-select driver
/// (§6.6.1) instead of overwriting the whole net. The member's bits are
/// recorded in `packed_struct_fields` as (name, lsb offset, width).
///
/// The target names the member as the LAST segment of its path (`s.x`,
/// `u.s.x`); the segments before it name the net.
fn packed_member_net_span(
    lhs: &Expression,
    elab: &ElaboratedModule,
) -> Option<(String, u32, u32)> {
    let (base, member) = match &lhs.kind {
        ExprKind::Ident(h) => {
            if h.path.len() < 2 {
                return None;
            }
            let last = h.path.len() - 1;
            if !h.path[last].selects.is_empty()
                || !h.path[..last].iter().all(|s| s.selects.is_empty())
            {
                return None;
            }
            let member = h.path[last].name.name.clone();
            let base = h.path[..last]
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join(".");
            (base, member)
        }
        ExprKind::MemberAccess(bx_member_access) => {
            let (expr, member) = (&bx_member_access.expr, &bx_member_access.member);
            (ident_flat_name(expr)?, member.name.clone())
        }
        _ => return None,
    };
    // The base must be a WHOLE net: a further select addresses a part of
    // the member, which the member's own width does not describe.
    if !elab.nets.contains(base.as_str()) {
        return None;
    }
    let fields = elab.packed_struct_fields.get(base.as_str())?;
    let (_, off, width) = fields.iter().find(|(n, _, _)| *n == member)?;
    let w = elab.signals.get(base.as_str()).map(|s| s.width)?;
    let lo = *off;
    let hi = off.checked_add(width.checked_sub(1)?)?;
    if hi >= w {
        return None;
    }
    Some((base, lo, hi))
}

/// The bits of the net a continuous assignment drives: a whole net, a bit
/// select, or a member of a packed-struct net. §10.11: the name is the
/// canonical net of the alias group it belongs to, so the group is one net
/// here too.
fn cont_assign_driver_span(
    lhs: &Expression,
    elab: &ElaboratedModule,
) -> Option<(String, u32, u32)> {
    cont_assign_net_span(lhs, elab, None)
        .or_else(|| packed_member_net_span(lhs, elab))
        .map(|(n, lo, hi)| (alias_canonical(&elab.alias_canon, n), lo, hi))
}

/// §6.9 / §6.9.1 / §10.3.3: delay selection follows target shape, not width.
/// Also used for assignments materialized lazily after driver resolution;
/// the simulator supplies the width after releasing the elaborated signals.
pub fn continuous_assign_delay_select(
    lhs: &Expression,
    elab: &ElaboratedModule,
    signal_width: Option<u32>,
) -> Option<(u32, u32, bool)> {
    let Some((n, lo, hi)) = cont_assign_net_span(lhs, elab, signal_width) else {
        // §10.3.2: a whole variable may be the target too; §10.3.3 then
        // chooses its delay by the same rules, from its declared shape.
        let n = ident_flat_name(lhs).filter(|n| !elab.arrays.contains_key(n))?;
        let dt = elab.var_decl_types.get(&n)?;
        let w = elab
            .signals
            .get(&n)
            .map(|s| s.width)
            .or(signal_width)
            .filter(|&w| w > 0)?;
        return Some((
            0,
            w,
            w > 1 || declared_vector_shape(Some(dt), &elab.typedef_types),
        ));
    };
    let vector = match &lhs.kind {
        ExprKind::Index { .. } => false,
        ExprKind::RangeSelect(_) => true,
        _ => hi > lo || elab.vector_nets.contains(&n),
    };
    Some((lo, hi - lo + 1, vector))
}

/// IEEE 1800-2017 §6.6.1/§11.5.1: a bit or part select driver of a net is a
/// driver of those bits only, and every bit resolves ALL of its drivers.
/// Select drivers that overlap another driver of the same net (`assign w =
/// {4{a}}; assign w[3] = b;`) used to be applied one after the other, so the
/// last assign won the shared bits, and an edge on such a bit was counted from
/// the wrong value. Widen each select driver of such a net to a whole-net
/// driver that leaves the other bits at z (`{'z, 1'(b), 'z}`), so the
/// whole-net fold below resolves the shared bits and passes the rest through.
/// Nets whose select drivers are disjoint keep their per-select assigns.
fn widen_overlapping_select_drivers(elab: &mut ElaboratedModule, include: impl Fn(&str) -> bool) {
    if elab.nets.is_empty() {
        return;
    }
    // Pass 1: find only the nets that actually have at least one select driver
    // (bit/part select or packed-struct member). A net with only whole-net
    // drivers never widens, so designs without select drivers allocate nothing
    // and large designs with a handful of select drivers avoid indexing all
    // whole-net connections (#721).
    let is_plain_ident_expr = |e: &Expression| {
        matches!(
            &e.kind,
            ExprKind::Ident(h) if h.path.len() == 1 && h.path[0].selects.is_empty()
        )
    };
    let expr_is_select_driver = |lhs: &Expression, elab: &ElaboratedModule| match &lhs.kind {
        ExprKind::Ident(h) if h.path.len() == 1 && h.path[0].selects.is_empty() => {
            !elab.packed_struct_fields.is_empty() && packed_member_net_span(lhs, elab).is_some()
        }
        ExprKind::Ident(_) | ExprKind::MemberAccess(_) => {
            packed_member_net_span(lhs, elab).is_some()
                || !matches!(&lhs.kind, ExprKind::Ident(h) if h.path.iter().all(|s| s.selects.is_empty()))
        }
        _ => true,
    };
    let ca_driver_span = |ca: &ContinuousAssignment, elab: &ElaboratedModule| match ca {
        ContinuousAssignment::PlainLink { lhs, .. } => {
            if !elab.nets.contains(lhs.as_str()) {
                return None;
            }
            let w = elab
                .signals
                .get(lhs.as_str())
                .map(|s| s.width)
                .filter(|&w| w > 0)?;
            Some((alias_canonical(&elab.alias_canon, lhs.to_string()), 0, w - 1))
        }
        ContinuousAssignment::Full(f) => cont_assign_driver_span(&f.lhs, elab),
    };
    let pending_might_be_select = |p: &PendingContAssign| -> bool {
        if !elab.packed_struct_fields.is_empty() {
            return true;
        }
        if !is_plain_ident_expr(&p.lhs_source) {
            return true;
        }
        if p.lhs_is_net_initializer || p.ctx.port_map.is_empty() {
            return false;
        }
        if let ExprKind::Ident(h) = &p.lhs_source.kind
            && let Some(actual) = p.ctx.port_map.get(&h.path[0].name.name)
        {
            return !is_plain_ident_expr(actual);
        }
        false
    };
    let mut select_nets: HashSet<String> = HashSet::default();
    for ca in &elab.continuous_assigns {
        let ContinuousAssignment::Full(f) = ca else {
            continue;
        };
        let is_select = match &f.lhs.kind {
            ExprKind::Ident(_) | ExprKind::MemberAccess(_) => {
                !elab.packed_struct_fields.is_empty()
                    && packed_member_net_span(&f.lhs, elab).is_some()
                    || !matches!(&f.lhs.kind, ExprKind::Ident(h) if h.path.iter().all(|s| s.selects.is_empty()))
            }
            _ => true,
        };
        if is_select && let Some((n, _, _)) = cont_assign_driver_span(&f.lhs, elab) {
            select_nets.insert(n);
        }
    }
    for p in &elab.pending_cont_assign {
        if !pending_might_be_select(p) {
            continue;
        }
        let lhs = p.materialize_lhs();
        if expr_is_select_driver(&lhs, elab)
            && let Some((n, _, _)) = cont_assign_driver_span(&lhs, elab)
        {
            select_nets.insert(n);
        }
    }
    if select_nets.is_empty() {
        return;
    }

    // Pass 2: collect all drivers (whole-net and select alike) only for nets
    // in `select_nets` so overlaps with whole-net drivers are detected.
    let mut by_net: HashMap<String, Vec<(u32, u32, bool)>> = HashMap::default();
    for ca in &elab.continuous_assigns {
        if let Some((n, lo, hi)) = ca_driver_span(ca, elab)
            && select_nets.contains(&n)
        {
            let is_select = match ca {
                ContinuousAssignment::PlainLink { .. } => false,
                ContinuousAssignment::Full(f) => match &f.lhs.kind {
                    ExprKind::Ident(_) | ExprKind::MemberAccess(_) => {
                        packed_member_net_span(&f.lhs, elab).is_some()
                    }
                    _ => true,
                },
            };
            by_net.entry(n).or_default().push((lo, hi, is_select));
        }
    }
    let mut pending_hits: Vec<(usize, String)> = Vec::new();
    for (idx, p) in elab.pending_cont_assign.iter().enumerate() {
        let lhs = p.materialize_lhs();
        if let Some((n, lo, hi)) = cont_assign_driver_span(&lhs, elab)
            && select_nets.contains(&n)
        {
            let is_select = expr_is_select_driver(&lhs, elab);
            by_net.entry(n.clone()).or_default().push((lo, hi, is_select));
            pending_hits.push((idx, n));
        }
    }
    // §28.12: a lone bit-/part-select driver with an explicit drive strength
    // (e.g. `highz1`) must still have its value widened to the WHOLE net so
    // the strength fold (`$__sres`) applies the hi-Z / pull to the right
    // bits. Without this, non-overlapping selects never entered the fold and
    // the marker's hi-Z side was silently dropped.
    let ca_has_strength = |ca: &ContinuousAssignment| {
        matches!(
            &ca.rhs_expr().kind,
            ExprKind::SystemCall(bx_system_call1)
                if matches!(bx_system_call1.name.as_str(), "$__supply" | "$__drive" | "$__pull" | "$__weak")
        )
    };
    let strength_driver_nets: HashSet<String> = elab
        .continuous_assigns
        .iter()
        .filter(|ca| ca_has_strength(ca))
        .filter_map(|ca| ca_driver_span(ca, elab).map(|(n, _, _)| n))
        .filter(|n| select_nets.contains(n))
        .collect();
    // §6.6.5: every bit of a tri0 or tri1 net resolves against the net's
    // implicit pull, which the whole-net fold supplies; a select driver left
    // per-select kept its z bits, and the bits no select drives, at z.
    let pulled = |n: &str| {
        matches!(
            elab.resolved_net_kinds.get(n),
            Some(ResolvedNetKind::Tri0 | ResolvedNetKind::Tri1)
        )
    };
    let widen: HashSet<String> = by_net
        .into_iter()
        .filter(|(n, v)| {
            include(n) && v.iter().any(|s| s.2)
                && (pulled(n)
                    || strength_driver_nets.contains(n.as_str())
                    || v.iter()
                        .enumerate()
                        .any(|(i, a)| v[i + 1..].iter().any(|b| a.0 <= b.1 && b.0 <= a.1)))
        })
        .map(|(n, _)| n)
        .collect();
    if widen.is_empty() {
        return;
    }
    // A pending driver on a widen net must join the materialized roster so
    // the widening below (and the whole-net fold that follows) sees every
    // driver of the net, not only the first select.
    let materialize_indices: HashSet<usize> = pending_hits
        .into_iter()
        .filter(|(_, n)| widen.contains(n))
        .map(|(idx, _)| idx)
        .collect();
    if !materialize_indices.is_empty() {
        let mut pending = std::mem::take(&mut elab.pending_cont_assign);
        for (idx, p) in pending.drain(..).enumerate() {
            if materialize_indices.contains(&idx) {
                elab.continuous_assigns
                    .push(p.materialize(&elab.parameters));
            } else {
                elab.pending_cont_assign.push(p);
            }
        }
    }
    let spans: Vec<Option<(String, u32, u32)>> = elab
        .continuous_assigns
        .iter()
        .map(|ca| ca_driver_span(ca, elab))
        .collect();
    // A driver that already names the whole net needs no widening; a member
    // of a packed-struct net does (§7.2.1).
    let whole_net_drives: Vec<bool> = elab
        .continuous_assigns
        .iter()
        .map(|ca| match ca {
            ContinuousAssignment::PlainLink { .. } => true,
            ContinuousAssignment::Full(f) => {
                ident_flat_name(&f.lhs).is_some() && packed_member_net_span(&f.lhs, elab).is_none()
            }
        })
        .collect();
    let z_fill = make_z_fill;
    let delay_selects: Vec<_> = elab
        .continuous_assigns
        .iter()
        .zip(&spans)
        .map(|(ca, s)| {
            s.as_ref()
                .filter(|(n, _, _)| widen.contains(n))
                .and_then(|_| match ca {
                    ContinuousAssignment::PlainLink { .. } => {
                        continuous_assign_delay_select(&ca.lhs_expr(), elab, None)
                    }
                    ContinuousAssignment::Full(f) => {
                        continuous_assign_delay_select(&f.lhs, elab, None)
                    }
                })
        })
        .collect();
    for (((ca, s), delay_select), whole_net_drive) in elab
        .continuous_assigns
        .iter_mut()
        .zip(spans)
        .zip(delay_selects)
        .zip(whole_net_drives)
    {
        let Some((n, lo, hi)) = s else { continue };
        if !widen.contains(&n) || whole_net_drive {
            continue;
        }
        let w = elab.signals.get(&n).map(|s| s.width).unwrap_or(0);
        let gate_ctl = gate_tristate_parts(ca).map(|(c, _)| c.clone());
        let ca_full = ca.make_full_mut();
        let span = ca_full.rhs.span;
        let rhs = std::mem::replace(&mut ca_full.rhs, Expression::new(ExprKind::Empty, span));
        // §28.12: a drive-strength marker (`$__weak(v, pair)`, a pullup's
        // `$__pull`) stays outermost so the fold still sees the driver's
        // strength; only its value is widened.
        let (marker, rhs) = match rhs.kind {
            ExprKind::SystemCall(bx_system_call2)
                if matches!(
                    bx_system_call2.name.as_str(),
                    "$__supply" | "$__drive" | "$__pull" | "$__weak"
                ) && !bx_system_call2.args.is_empty() =>
            {
                let SystemCallData { name, mut args } = *bx_system_call2;
                let inner = args.remove(0);
                (Some((name, args)), inner)
            }
            kind => (None, Expression::new(kind, span)),
        };
        let rhs = match (gate_ctl.is_some(), rhs.kind) {
            (true, ExprKind::Conditional { then_expr, .. }) => *then_expr,
            (_, kind) => Expression::new(kind, span),
        };
        let sized = make_syscall(
            "$__xz_size_cast",
            vec![
                const_value_literal(&Value::from_u64(u64::from(hi - lo + 1), 32), span)
                    .expect("width literal"),
                rhs,
            ],
            span,
        );
        let mut parts = Vec::with_capacity(3);
        if hi + 1 < w {
            parts.push(z_fill(w - 1 - hi, span));
        }
        parts.push(sized);
        if lo > 0 {
            parts.push(z_fill(lo, span));
        }
        let widened = if parts.len() == 1 {
            parts.pop().unwrap()
        } else {
            Expression::new(ExprKind::Concatenation(parts), span)
        };
        ca_full.rhs = match gate_ctl {
            Some(ctl) => make_tristate(ctl, widened, span),
            None => widened,
        };
        if let Some((name, rest)) = marker {
            let mut args = vec![std::mem::replace(
                &mut ca_full.rhs,
                Expression::new(ExprKind::Empty, span),
            )];
            args.extend(rest);
            ca_full.rhs = make_syscall(&name, args, span);
        }
        ca_full.lhs = make_ident_expr(&n);
        ca.set_delay_select(delay_select);
    }
}

/// §29.3, §28.12: a UDP instance's output terminal is a driver of its net
/// like a gate's. The instance writes the net it names directly, so beside a
/// continuous assignment or another UDP on the same net the last writer won
/// and nothing was resolved (`udp u(w, a); assign w = b;` read `b`, or `a`,
/// where the two disagreed). Such an instance drives a stage of its own,
/// `<net>$udp<k>`, with its instance delay, and an undelayed assignment of
/// the stage joins the net's other drivers in the fold. A UDP that is the
/// only driver of its net keeps writing it.
fn stage_shared_udp_outputs(elab: &mut ElaboratedModule, selected: &HashSet<String>) {
    if elab.udp_instances.is_empty() {
        return;
    }
    let mut drivers: HashMap<String, usize> = HashMap::default();
    for u in &elab.udp_instances {
        if let Some(n) = ident_flat_name(&u.output).filter(|n| elab.nets.contains(n)) {
            *drivers.entry(n).or_insert(0) += 1;
        }
    }
    if drivers.is_empty() && selected.is_empty() {
        return;
    }
    for ca in &elab.continuous_assigns {
        if let Some(n) = ca.lhs_ident_name()
            && let Some(c) = drivers.get_mut(n.as_ref())
        {
            *c += 1;
        }
    }
    let mut staged: HashMap<String, usize> = HashMap::default();
    for i in 0..elab.udp_instances.len() {
        let output = &elab.udp_instances[i].output;
        let selected_span = if selected.is_empty() {
            None
        } else {
            cont_assign_driver_span(output, elab).filter(|(net, _, _)| selected.contains(net))
        };
        let (net, width) = if let Some((net, lo, hi)) = selected_span {
            (net, hi - lo + 1)
        } else if let Some(net) = ident_flat_name(output).filter(|n| {
            drivers.get(n).is_some_and(|&count| {
                count > 1
                    || elab.udp_instances[i].strength.is_some()
                    || matches!(
                        elab.resolved_net_kinds.get(n.as_str()),
                        Some(ResolvedNetKind::Supply0 | ResolvedNetKind::Supply1)
                    )
            })
        }) && let Some(width) = elab.signals.get(&net).map(|s| s.width)
        {
            (net, width)
        } else {
            continue;
        };
        let k = staged.entry(net.clone()).or_insert(0);
        let stage = format!("{net}$udp{k}");
        *k += 1;
        let Some(mut sig) = elab.signals.get(&net).cloned() else {
            continue;
        };
        sig.name = stage.clone().into();
        sig.direction = None;
        sig.width = width;
        sig.value = sig.value.to_value().resize_for_assign(width).into();
        elab.signals.insert(stage.clone(), sig);
        let span = elab.udp_instances[i].output.span;
        let output = std::mem::replace(
            &mut elab.udp_instances[i].output,
            Expression::new(make_ident_expr(&stage).kind, span),
        );
        let rhs = make_ident_expr(&stage);
        let rhs = match elab.udp_instances[i].strength {
            Some(strength) => drive_with_strength(rhs, strength),
            None => rhs,
        };
        elab.continuous_assigns
            .push(ContinuousAssignment::plain(output, rhs));
    }
}

/// §10.11: the names an `alias` statement names are ONE physical net.
///
/// The groups are CUMULATIVE ("The same nets can appear in multiple alias
/// statements. The effects are cumulative"), so two groups naming a common
/// net are one group. Each group gets a canonical name — the first member
/// that names a net the elaborated tables know — and every other member
/// stands for it:
///
/// * the driver count and the resolution fold (§6.6.1) key the group's
///   drivers by the canonical name, so the drivers of ALL the members
///   resolve together, and
/// * the simulator points every member at the canonical's storage slot, so
///   every read of any of them sees the same value (§10.11's "same
///   physical net").
///
/// A member that names no net the tables know — a name that was already
/// collapsed away, or a name outside the design — cannot stand for the
/// group and is left alone.
/// §14.16: a clocking block's OUTPUT clockvar creates a DRIVER on the net
/// it is bound to. The driver takes part in the net's resolution like any
/// other driver (§6.6.1): a wire with another driver reads x where the two
/// disagree, a `wor` net ORs them.
///
/// The simulator drives the clockvar's net directly, so beside another
/// driver of that net the clocking drive simply OVERWROTE it. Such a
/// clockvar therefore drives a stage of its own, `<net>$clk<k>`, and an
/// undelayed assignment of the stage joins the net's other drivers in the
/// fold. A clockvar that is the net's ONLY driver keeps driving the net
/// itself.
fn stage_shared_clocking_outputs(elab: &mut ElaboratedModule, selected: &HashSet<String>) {
    if elab.clocking_blocks.is_empty() {
        return;
    }
    // The nets a clocking output drives. Only an OUTPUT (or INOUT) clockvar
    // creates a driver (§14.16); an input is sampled.
    let mut outputs: Vec<(String, String)> = Vec::new();
    for cd in elab.clocking_blocks.values() {
        for s in &cd.signals {
            if matches!(
                s.direction,
                crate::ast::types::PortDirection::Input
            ) {
                continue;
            }
            // §14.3: `output alias = expr;` binds the clockvar to another
            // signal; that signal is what the output drives. A plain
            // `output name;` drives the net of that name itself.
            let Some(net) = (match &s.bound_to {
                Some(e) => ident_flat_name(e),
                None => Some(s.name.name.clone()),
            }) else {
                continue;
            };
            if !elab.nets.contains(net.as_str()) {
                continue;
            }
            outputs.push((cd.name.name.clone(), net));
        }
    }
    if outputs.is_empty() {
        return;
    }
    // §10.11: the net may be an alias member; a driver of any member
    // drives the group's canonical net, so the driver count keys by the
    // canonical name.
    let canon_of = |net: &str| alias_canonical(&elab.alias_canon, net.to_string());
    let mut drivers: HashMap<String, usize> = HashMap::default();
    for (_, net) in &outputs {
        *drivers.entry(canon_of(net)).or_insert(0) += 1;
    }
    for ca in &elab.continuous_assigns {
        let Some(n) = ca.lhs_ident_name() else {
            continue;
        };
        let n = canon_of(&n);
        if let Some(c) = drivers.get_mut(&n) {
            *c += 1;
        }
    }
    let mut staged: HashMap<String, usize> = HashMap::default();
    for (cb, net) in &outputs {
        let canon = canon_of(net);
        if !selected.contains(&canon) && !drivers.get(&canon).is_some_and(|&c| c > 1) {
            continue;
        }
        let k = staged.entry(net.clone()).or_insert(0);
        let stage = format!("{net}$clk{k}");
        *k += 1;
        let Some(mut sig) = elab.signals.get(net).cloned() else {
            continue;
        };
        sig.name = stage.clone().into();
        sig.direction = None;
        elab.signals.insert(stage.clone(), sig);
        // §10.11: the net may be an alias member; the stage follows the
        // group's canonical net.
        elab.clocking_output_stages
            .insert((cb.clone(), net.clone()), stage.clone());
        let span = elab.clocking_blocks[cb].span;
        elab.continuous_assigns.push(ContinuousAssignment::plain(
            make_ident_expr(&canon),
            make_ident_expr(&stage),
        ));
        let _ = span;
    }
}

/// §10.11: the canonical net of the alias group a name belongs to, or the
/// name itself when it belongs to no group.
fn alias_canonical(alias_canon: &HashMap<String, String>, name: String) -> String {
    alias_canon.get(name.as_str()).cloned().unwrap_or(name)
}

pub fn unify_alias_nets(elab: &mut ElaboratedModule) -> Result<(), String> {
    if elab.alias_groups.is_empty() {
        return Ok(());
    }
    let components = collect_alias_components(elab);
    // §10.11: the members of an EXPLICIT aliasing statement must be
    // TYPE-compatible — the same declared net type (§6.6.2). “wire” and
    // “tri” are distinct types even though they resolve identically, and a
    // “wand” cannot be aliased to a “wor”. Only an explicit
    // `alias a = b = ...` group is checked here — port merges may
    // legitimately join differing net types, so they are left out.
    for group in &elab.alias_groups {
        if group.len() < 2 {
            continue;
        }
        let first_t = group
            .first()
            .and_then(|m| elab.net_types.get(m.as_str()));
        for m in &group[1..] {
            if let (Some(t), Some(other)) = (
                first_t,
                elab.net_types.get(m.as_str()),
            ) && t != other
            {
                return Err(format!(
                    "'{}' and '{}' must be the same net type for aliasing (IEEE 1800-2017 \u{00a7}10.11)",
                    group[0], m
                ));
            }
        }
    }
    // The canonical name of each component: the first member that names a net
    // the elaborated tables know. A member whose net does not exist (a port
    // already collapsed onto its actual, say) cannot stand for the group.
    elab.alias_pairs.clear();
    for (canon_opt, members) in &components {
        let Some(canon) = canon_opt.as_ref() else {
            continue;
        };
        // §6.6.5, §6.6.6: the members are ONE net, so they share its net
        // type — a tri0/tri1 or supply member makes the whole group that
        // kind. Without this the group's canonical net reads as an ordinary
        // wire and the implicit pull of the tri member is lost.
        if let Some(kind) = members
            .iter()
            .find_map(|m| elab.resolved_net_kinds.get(m).cloned())
        {
            for m in members {
                elab.resolved_net_kinds.insert(m.clone(), kind.clone());
            }
        }
        if members.iter().any(|m| elab.supply_nets.contains(m)) {
            for m in members {
                elab.supply_nets.insert(m.clone());
            }
        }
        if let Some(delay) = members.iter().find_map(|m| elab.net_delays.get(m).cloned()) {
            for m in members {
                elab.net_delays.insert(m.clone(), delay.clone());
            }
        }
        for m in members {
            if m != canon {
                elab.alias_canon.insert(m.clone(), canon.clone());
                // §10.11: the simulator repoints every member of a group at
                // the canonical's storage slot, so the names share ONE signal.
                elab.alias_pairs.push((canon.clone(), m.clone()));
            }
        }
    }
    Ok(())
}

/// §7.4.2: a constant subscript on a fixed array of nets names a whole
/// net cell. A subscript on a packed vector is a part of the same net.
pub(super) fn fixed_net_cell(elab: &ElaboratedModule, expr: &Expression) -> Option<(String, String)> {
    if !matches!(expr.kind, ExprKind::Index { .. }) {
        return None;
    }
    let (base, indices) = fixed_array_indices(elab, expr)?;
    if !elab.nets.contains(base.as_str()) {
        return None;
    }
    let (dims, _) = fixed_array_shape(elab, &base)?;
    if dims.len() != indices.len()
        || !dims.iter().zip(&indices).all(|(&(l, r), &i)| (l.min(r)..=l.max(r)).contains(&i))
    {
        return None;
    }
    let mut cell = base.clone();
    for index in indices {
        use std::fmt::Write;
        write!(&mut cell, "[{index}]").expect("write to string");
    }
    // A separately declared scalar with brackets in its escaped name is
    // distinct from this unpacked element, as in net_base_of.
    (!elab.signals.contains_key(&cell)).then_some((cell, base))
}

fn register_fixed_net_cell(elab: &mut ElaboratedModule, expr: &mut Expression) {
    if let Some((cell, base)) = fixed_net_cell(elab, expr) {
        elab.nets.insert(cell.clone());
        if let Some(kind) = elab.resolved_net_kinds.get(base.as_str()).cloned() {
            elab.resolved_net_kinds.insert(cell.clone(), kind);
        }
        *expr = make_ident_expr(&cell);
    }
}

fn normalize_net_cell_drivers(elab: &mut ElaboratedModule) -> HashMap<String, u32> {
    if !elab.arrays.keys()
        .chain(elab.arrays_2d.keys())
        .chain(elab.arrays_nd.keys())
        .any(|name| elab.nets.contains(name.as_str()))
    {
        return HashMap::default();
    }
    // Only cells that need net resolution get scalar driver names. Ordinary
    // stores retain the element type and the port keeps its connection copy.
    let mut seen = HashSet::default();
    let mut resolve = HashMap::default();
    let merged: HashSet<&str> = elab.net_port_merges.values().map(String::as_str).collect();
    let mut count = |lhs: &Expression, has_strength: bool| {
        if let Some((cell, base)) = fixed_net_cell(elab, lhs) {
            if !seen.insert(cell.clone())
                || has_strength
                || elab.resolved_net_kinds.contains_key(base.as_str())
                || merged.contains(cell.as_str())
            {
                if let Some((_, width)) = fixed_array_shape(elab, &base) {
                    resolve.insert(cell, width);
                }
            }
        }
    };
    for ca in &elab.continuous_assigns {
        if let ContinuousAssignment::Full(f) = ca {
            count(&f.lhs, has_strength_marker(&f.rhs));
        }
    }
    for p in &elab.pending_cont_assign {
        let has_strength = p.strength().is_some() || has_strength_marker(&p.rhs_source);
        count(&p.materialize_lhs(), has_strength);
    }
    if resolve.is_empty() {
        return HashMap::default();
    }
    for p in std::mem::take(&mut elab.pending_cont_assign) {
        if fixed_net_cell(elab, &p.materialize_lhs()).is_some_and(|(cell, _)| resolve.contains_key(&cell)) {
            elab.continuous_assigns.push(p.materialize(&elab.parameters));
        } else {
            elab.pending_cont_assign.push(p);
        }
    }
    let mut assignments = std::mem::take(&mut elab.continuous_assigns);
    for ca in &mut assignments {
        if let ContinuousAssignment::Full(f) = ca
            && fixed_net_cell(elab, &f.lhs).is_some_and(|(cell, _)| resolve.contains_key(&cell))
        {
            register_fixed_net_cell(elab, &mut f.lhs);
        }
    }
    elab.continuous_assigns = assignments;
    resolve
}

#[path = "selected_port_drivers.rs"]
mod selected_port_drivers;
use selected_port_drivers::project_selected_port_drivers;

fn has_strength_marker(e: &Expression) -> bool {
    matches!(
        &e.kind,
        ExprKind::SystemCall(bx_system_call3)
            if matches!(bx_system_call3.name.as_str(), "$__supply" | "$__drive" | "$__pull" | "$__weak")
    )
}

fn lvalue_part_width(elab: &ElaboratedModule, part: &Expression) -> Option<u32> {
    if let Some((_, base)) = fixed_net_cell(elab, part) {
        return Some(fixed_array_shape(elab, &base)?.1.max(1));
    }
    let mut bits = Vec::new();
    collect_lvalue_bits(elab, part, &mut bits)?;
    (!bits.is_empty()).then_some(bits.len() as u32)
}

/// §10.3.1, §23.3.3: every net named by a concatenated output actual
/// receives its own contribution to resolution. Stage the complete RHS at
/// the concatenation width so that it is evaluated and delayed only once.
fn split_net_concat_drivers(elab: &mut ElaboratedModule) {
    if !elab.continuous_assigns.iter().any(|ca| {
        ca.as_full().is_some_and(|f| matches!(f.lhs.kind, ExprKind::Concatenation(_)))
    }) {
        return;
    }
    let assignments = std::mem::take(&mut elab.continuous_assigns);
    elab.continuous_assigns.reserve(assignments.len());
    for (index, ca) in assignments.into_iter().enumerate() {
        let Some(f) = ca.as_full() else {
            elab.continuous_assigns.push(ca);
            continue;
        };
        let ExprKind::Concatenation(parts) = &f.lhs.kind else {
            elab.continuous_assigns.push(ca);
            continue;
        };
        let mut leaves = Vec::new();
        let mut pending: Vec<_> = parts.iter().rev().collect();
        while let Some(part) = pending.pop() {
            if let ExprKind::Concatenation(members) = &part.kind {
                pending.extend(members.iter().rev());
            } else {
                leaves.push(part);
            }
        }
        let strength = match &f.rhs.kind {
            ExprKind::SystemCall(bx_system_call4) if has_strength_marker(&f.rhs) => {
                bx_system_call4.args
                    .split_first()
                    .map(|(inner, rest)| (&bx_system_call4.name, inner, rest))
            }
            _ => None,
        };
        let widths: Option<Vec<_>> = leaves
            .iter()
            .map(|part| {
                if strength.is_some() {
                    lvalue_part_width(elab, part)
                } else {
                    let (_, lo, hi) = cont_assign_driver_span(part, elab)?;
                    Some(hi - lo + 1)
                }
            })
            .collect();
        let Some(widths) = widths.filter(|w| !w.is_empty()) else {
            elab.continuous_assigns.push(ca);
            continue;
        };
        let width = widths.iter().sum();
        let mut name = format!("$__concat_driver_{index}");
        while elab.signals.contains_key(&name) {
            name.push('_');
        }
        elab.signals.insert(name.clone(), Signal {
            name: name.clone().into(),
            width,
            is_signed: false,
            is_real: false,
            is_const: false,
            direction: None,
            type_name: None,
            value: Value::all_x(width).into(),
        });
        let staged = make_ident_expr(&name);
        let mut offset = width;
        for (part, width) in leaves.into_iter().zip(widths) {
            let upper = offset - 1;
            offset -= width;
            let rhs = Expression::new(
                ExprKind::RangeSelect(Box::new(crate::ast::expr::RangeSelectData {
                    expr: Box::new(staged.clone()),
                    left: Box::new(make_udp_int_expr(i64::from(upper))),
                    right: Box::new(make_udp_int_expr(i64::from(offset))),
                    kind: crate::ast::expr::RangeKind::Constant,
                })),
                part.span,
            );
            // Each leaf retains its explicit strength. Place the RHS and its
            // original delay on the one staging assignment (§10.3.3, §28.12).
            let rhs = if let Some((marker, _, rest)) = strength {
                let args = std::iter::once(rhs).chain(rest.iter().cloned()).collect();
                make_syscall(marker, args, part.span)
            } else {
                rhs
            };
            elab.continuous_assigns.push(ContinuousAssignment::plain(part.clone(), rhs));
        }
        let inner = strength.map(|(_, inner, _)| inner.clone());
        let mut ca = ca;
        let full = ca.make_full_mut();
        full.lhs = staged;
        if let Some(inner) = inner {
            full.rhs = inner;
        }
        elab.continuous_assigns.push(ca);
    }
}

pub fn resolve_multi_driver_nets(elab: &mut ElaboratedModule) {
    split_net_concat_drivers(elab);
    let resolved_cells = normalize_net_cell_drivers(elab);
    // A selected port carries even a terminal's only driver onto the other net.
    let selected: HashSet<String> = elab
        .selected_port_connections
        .iter()
        .flat_map(|(a, b)| [a, b])
        .filter_map(|e| cont_assign_driver_span(e, elab).map(|(net, _, _)| net))
        .collect();
    // Unrelated nets keep their original driver ordering. Their overlapping
    // selects must be whole-net drivers when UDP and clocking outputs count them.
    widen_overlapping_select_drivers(elab, |net| !selected.contains(net));
    // §10.11: the names an `alias` statement names are ONE physical net, so
    // a driver of any member of a group is a driver of the group's
    // canonical net. The map is taken out of the module so the fold below
    // can use it while the module's own tables are moved.
    let alias_canon: HashMap<String, String> = elab.alias_canon.clone();
    let port_aliases: crate::shared_names::SharedNameMap<SharedName> = if alias_canon.is_empty() {
        Default::default()
    } else {
        elab.port_aliases.clone()
    };
    let top_name: String = elab.name.clone();
    // §23.3.3.3: an INOUT port and the net it is connected to are ONE
    // physical net, so the connection copies the net onto itself and drives
    // nothing. An input or output connection is a directional copy and DOES
    // drive its net.
    let merged_formals: HashSet<String> = elab.net_port_merges.keys().cloned().collect();
    // The name of the top scope may also be an instance name in the design
    // (a child named like the top), and such a reference names that child.
    let top_shadowed = elab
        .instances
        .iter()
        .any(|i| i.path.split('.').next() == Some(top_name.as_str()));
    // §10.11: the canonical name of the physical net a driver name belongs
    // to. A name of an alias member names the group's canonical net; a name
    // that reaches the group through a port (`u.p`, `u.h.p`) names it too.
    let alias_lookup_name = |n: &str| -> Option<String> {
        if alias_canon.is_empty() {
            return None;
        }
        if let Some(c) = alias_canon.get(n) {
            return Some(c.clone());
        }
        if port_aliases.is_empty() {
            return None;
        }
        // §23.3.3: a port name reaches the net it is connected to; the
        // chain of collapsed levels is followed to its end.
        let mut cur = n;
        for _ in 0..64 {
            let Some(actual) = port_aliases.get(cur) else {
                break;
            };
            if let Some(c) = alias_canon.get(actual.as_str()) {
                return Some(c.clone());
            }
            if actual == cur {
                break;
            }
            cur = actual.as_str();
        }
        None
    };
    // The same for a driver's left-hand side: a reference into the top
    // scope may be written with the scope's name (`top.b`) or from the root
    // (`$root.top.b`), and both name the top scope's `b` (§23.6).
    let alias_lookup_lhs = |e: &Expression| -> Option<String> {
        if alias_canon.is_empty() {
            return None;
        }
        let ExprKind::Ident(h) = &e.kind else {
            return None;
        };
        if !h.path.iter().all(|s| s.selects.is_empty()) {
            return None;
        }
        let flat = h
            .path
            .iter()
            .map(|s| s.name.name.as_str())
            .collect::<Vec<_>>()
            .join(".");
        // A root reference is written `$root.top.b`; elaboration may carry
        // the root as a path segment of its own.
        let (flat, rooted) = match flat.strip_prefix("$root.") {
            Some(rest) => (rest, true),
            None => (flat.as_str(), h.root.is_some()),
        };
        if let Some(c) = alias_lookup_name(flat) {
            return Some(c);
        }
        // A root reference (`$root.top.b`) names the top scope whatever the
        // scope it is written in. A plain `top.b` names the top scope too
        // unless an instance of the design carries that name (§23.6).
        if !rooted && top_shadowed {
            return None;
        }
        let rest = flat.strip_prefix(top_name.as_str())?.strip_prefix('.')?;
        alias_canon.get(rest).cloned()
    };
    let alias_lookup_ca = |ca: &ContinuousAssignment| -> Option<String> {
        if alias_canon.is_empty() {
            return None;
        }
        match ca {
            ContinuousAssignment::PlainLink { lhs, .. } => {
                if let Some(c) = alias_lookup_name(lhs.as_str()) {
                    return Some(c);
                }
                if top_shadowed {
                    return None;
                }
                let rest = lhs.as_str().strip_prefix(top_name.as_str())?.strip_prefix('.')?;
                alias_canon.get(rest).cloned()
            }
            ContinuousAssignment::Full(f) => alias_lookup_lhs(&f.lhs),
        }
    };
    // §26.2: a package net driven by its qualified name (`assign
    // nets::w = ...`, a port connected to `nets::w`) is the hoisted bare net
    // `w`. Spelled `nets.w` its drivers were never counted together, so a
    // `wand` kept the last write (#610). Not when a local declaration
    // displaces the bare name (`local_decl_displaces`): that is another net.
    if !elab.packages.is_empty() {
        for ca in elab.continuous_assigns.iter_mut() {
            if let ContinuousAssignment::Full(f) = ca
                && let ExprKind::Ident(h) = &f.lhs.kind
                && h.root.is_none()
                && h.path.len() == 2
                && h.path.iter().all(|s| s.selects.is_empty())
                && elab.packages.contains(&h.path[0].name.name)
                && elab
                    .nets
                    .contains(&format!("{}::{}", h.path[0].name.name, h.path[1].name.name))
            {
                let bare = h.path[1].name.name.clone();
                if elab.nets.contains(&bare)
                    && !elab.wildcard_shadowed.contains(&bare)
                    && !elab.foreign_package_names.contains(&bare)
                {
                    f.lhs = make_ident_expr(&bare);
                }
            }
        }
    }
    // The strength level a driver's marker gives it: 0 supply, 1 strong
    // (unmarked), 2 pull, 3 weak.
    let marker_level = |e: &Expression| match &e.kind {
        ExprKind::SystemCall(bx_system_call5) if bx_system_call5.name == "$__supply" => Some(0u8),
        ExprKind::SystemCall(bx_system_call6) if bx_system_call6.name == "$__drive" => Some(1),
        ExprKind::SystemCall(bx_system_call7) if bx_system_call7.name == "$__pull" => Some(2),
        ExprKind::SystemCall(bx_system_call8) if bx_system_call8.name == "$__weak" => Some(3),
        _ => None,
    };
    // §28.12: a driver with a strength inside an instance joins the roster
    // now, so its net records the strength for `%v` like a top-level one.
    let has_strength =
        |p: &PendingContAssign| p.strength().is_some() || marker_level(&p.rhs_source).is_some();
    if elab.pending_cont_assign.iter().any(has_strength) {
        let pending = std::mem::take(&mut elab.pending_cont_assign);
        for p in pending {
            if has_strength(&p) {
                let ca = p.materialize(&elab.parameters);
                elab.continuous_assigns.push(ca);
            } else {
                elab.pending_cont_assign.push(p);
            }
        }
    }
    stage_shared_udp_outputs(elab, &selected);
    // §14.16: a clocking output is a driver of its net, so it takes part in
    // the net's resolution. It drives a stage of its own when the net has
    // another driver.
    stage_shared_clocking_outputs(elab, &selected);
    if !selected.is_empty() {
        project_selected_port_drivers(elab);
        widen_overlapping_select_drivers(elab, |net| selected.contains(net));
    }
    // §28.12 / §21.2.1.5: a net with ONE driver that carries a strength or
    // is a tristate primitive keeps that driver for `%v`; a net several
    // drivers resolve replaces it below.
    let mut single: Vec<(String, StrengthDriver)> = Vec::new();
    for ca in &elab.continuous_assigns {
        let Some(f) = ca.as_full() else {
            continue;
        };
        // §23.3.3.3: the connection of an INOUT port is a copy of the net
        // onto itself; it contributes no strength of its own.
        if f.rhs_parent_scoped
            && let Some(lhs_name) = ident_flat_name(&f.lhs)
            && merged_formals.contains(&lhs_name)
        {
            continue;
        }
        // §10.11: the group's members are one net, so the strength a driver
        // records belongs to the group's canonical net.
        let n = match alias_lookup_lhs(&f.lhs) {
            Some(c) => c,
            None => {
                let Some(n) = ident_flat_name(&f.lhs) else {
                    continue;
                };
                alias_lookup_name(&n).unwrap_or(n)
            }
        };
        if !elab.nets.contains(&n) {
            continue;
        }
        if let Some((ctl, data)) = gate_tristate_parts(ca) {
            let code = driver_strength_code(&f.rhs);
            single.push((
                n,
                StrengthDriver {
                    value: data.clone(),
                    ctl: Some(ctl.clone()),
                    s0: code / 8,
                    s1: code % 8,
                },
            ));
        } else if let ExprKind::SystemCall(bx_system_call9) = &f.rhs.kind
            && matches!(
                bx_system_call9.name.as_str(),
                "$__supply" | "$__drive" | "$__pull" | "$__weak"
            )
            && let (Some(v), Some(code)) = (
                bx_system_call9.args.first(),
                bx_system_call9.args
                    .get(1)
                    .and_then(|c| const_eval_i64_with_params(c, None)),
            )
        {
            let code = code as u8;
            single.push((
                n,
                StrengthDriver {
                    value: v.clone(),
                    ctl: None,
                    s0: code / 8,
                    s1: code % 8,
                },
            ));
        }
    }
    for (n, d) in single {
        elab.strength_drivers.insert(n, vec![d]);
    }
    // A user-written HIERARCHICAL continuous assign onto an instance PORT
    // (`assign dut.u_mid.u_leaf.clk_i = tb_clk;` — a multi-segment path)
    // drives the port's whole alias chain: the simulator fans it out across
    // every collapsed level of the connection. Counting it here as a second
    // driver beside the port's own connect assign folded the two into one
    // `$__wres` on a single level, consuming both the connect alias and the
    // drive, so readers bound at another level of the chain were never
    // driven. That broke every such drive onto a port declared as a net
    // (`input wire clk_i`, and §23.2.2.3 implicit-net ports like
    // `input logic clk_i`); leave it to the fan-out.
    let is_hier_port_drive = |ca: &ContinuousAssignment| -> bool {
        let Some(f) = ca.as_full() else {
            return false;
        };
        matches!(&f.lhs.kind,
            ExprKind::Ident(h) if h.path.len() > 1 && h.path.iter().all(|s| s.selects.is_empty()))
            && ident_flat_name(&f.lhs)
                .is_some_and(|n| elab.signals.get(&n).is_some_and(|s| s.direction.is_some()))
    };
    // The net a continuous assignment drives, and whether it drives it at
    // all. A driver of an alias member drives the group's canonical net
    // (§10.11); a port connection is an implied continuous assignment — a
    // COPY of the actual into the formal (§23.3.3.2) — and drives nothing;
    // a hierarchical drive onto a port of an alias group DOES drive the
    // physical net.
    let driver_net = |ca: &ContinuousAssignment, hier: bool| -> Option<String> {
        let flat = ca.lhs_ident_name();
        // §23.3.3.3: the connection of an INOUT port is a copy of the net
        // onto itself; it drives nothing.
        if ca.rhs_parent_scoped()
            && flat.as_deref().is_some_and(|f| merged_formals.contains(f))
        {
            return None;
        }
        match alias_lookup_ca(ca) {
            Some(c) => Some(c),
            None => {
                if hier {
                    None
                } else {
                    flat.map(std::borrow::Cow::into_owned)
                }
            }
        }
    };
    // §28.12 strength pair of a marked driver (see `strength_code`); an
    // unmarked one is strong.
    let marker_code = |e: &Expression| -> Option<u8> {
        match &e.kind {
            ExprKind::SystemCall(bx_system_call10) if marker_level(e).is_some() => bx_system_call10
                .args
                .get(1)
                .and_then(|c| const_eval_i64_with_params(c, None))
                .map(|c| c as u8),
            _ => None,
        }
    };
    // Only declared nets take part in multi-driver resolution or undriven
    // trireg initialization. Keying by `SharedName` borrowed from `elab.nets`
    // avoids cloning any net name strings and skips non-net variables (#721).
    let mut counts: HashMap<SharedName, u32> = HashMap::default();
    let mut bump_net = |name: &str| {
        if let Some(key) = elab.nets.shared_get(name) {
            if let Some(c) = counts.get_mut(key) {
                *c = c.saturating_add(1);
            } else {
                counts.insert(key.clone(), 1);
            }
        }
    };
    let mut explicit_strength = HashSet::default();
    for ca in &elab.continuous_assigns {
        if let ContinuousAssignment::Full(assign) = ca
            && marker_level(&assign.rhs).is_some()
            && let Some(name) = driver_net(ca, is_hier_port_drive(ca))
            && elab.nets.contains(&name)
        {
            explicit_strength.insert(name);
        }
        if ca.rhs_parent_scoped()
            && let Some(f) = ca.lhs_ident_name()
            && merged_formals.contains(f.as_ref())
        {
            // §23.3.3.3: the connection of an INOUT port is a copy of the
            // net onto itself; it drives nothing.
            continue;
        }
        // §10.11: a driver of an alias member drives the group's canonical
        // net, so it is counted there.
        if let Some(c) = alias_lookup_ca(ca) {
            bump_net(&c);
            continue;
        }
        if is_hier_port_drive(ca) {
            continue;
        }
        match ca {
            ContinuousAssignment::PlainLink { lhs, .. } => bump_net(lhs.as_str()),
            ContinuousAssignment::Full(f) => match &f.lhs.kind {
                ExprKind::Ident(h) if h.path.len() == 1 && h.path[0].selects.is_empty() => {
                    bump_net(&h.path[0].name.name);
                }
                _ => {
                    if let Some(n) = ident_flat_name(&f.lhs) {
                        bump_net(&n);
                    }
                }
            },
        }
    }
    // Sub-module bodies may still sit in the LAZY pending list; two
    // instances driving one parent net (`m u1(.b(b)); m u2(.b(b));`) are
    // invisible to the count above — the net silently lost ALL drivers
    // (read z). Resolve each pending assign's LHS name (cheap: one ident
    // rewrite), and MATERIALIZE only the entries that hit a multi-driven
    // net so they join the fold; everything else stays lazy.
    let pending_lhs_name = |p: &PendingContAssign| -> Option<String> {
        let lhs = p.materialize_lhs();
        // §10.11: a driver of an alias member drives the group's
        // canonical net.
        match alias_lookup_lhs(&lhs) {
            Some(c) => Some(c),
            None => ident_flat_name(&lhs).map(|n| alias_lookup_name(&n).unwrap_or(n)),
        }
    };
    for p in &elab.pending_cont_assign {
        if let Some(n) = pending_lhs_name(p) {
            bump_net(&n);
        }
    }
    // A tri0/tri1 net needs the fold even with a SINGLE driver, because the
    // implicit pull is a second (weak) driver: `strong` alone would leave the
    // bits that driver holds at z reading z instead of pulling. Nets with NO
    // driver never reach the fold at all and are handled by their declared
    // initial value instead (see the net-declaration sites).
    let mut multi = explicit_strength;
    multi.extend(
        counts
            .iter()
            .filter(|(_, c)| **c > 1)
            .map(|(n, _)| n.to_string()),
    );
    if !elab.resolved_net_kinds.is_empty() {
        for (n, c) in &counts {
            if *c >= 1
                && matches!(
                    elab.resolved_net_kinds.get(n.as_str()),
                    Some(ResolvedNetKind::Tri0)
                        | Some(ResolvedNetKind::Tri1)
                        | Some(ResolvedNetKind::ChargeStorage(_))
                        | Some(ResolvedNetKind::Supply0 | ResolvedNetKind::Supply1)
                )
            {
                if *c == 1
                    && elab
                        .port_aliases
                        .get(n.as_str())
                        .is_some_and(|actual| elab.nets.contains(actual.as_str()))
                    && matches!(
                        elab.signals.get(n.as_str()).map(|s| s.direction),
                        Some(Some(PortDirection::Inout | PortDirection::Input))
                    )
                {
                    continue;
                }
                multi.insert(n.to_string());
            }
        }
    }
    // §6.6.4: a trireg's charge starts unknown once something drives it,
    // but a trireg no driver reaches at all is high-impedance (as the
    // reference simulator reads it).
    let undriven_trireg: Vec<String> = elab
        .resolved_net_kinds
        .iter()
        .filter(|(n, k)| {
            matches!(k, ResolvedNetKind::ChargeStorage(_)) && !counts.contains_key(n.as_str())
        })
        .map(|(n, _)| n.clone())
        .collect();
    drop(counts);
    let set_undriven_z = |elab: &mut ElaboratedModule| {
        for n in &undriven_trireg {
            if let Some(sig) = elab.signals.get_mut(n)
                && !sig.is_real
            {
                sig.value = Value::all_z(sig.width.max(1)).into();
            }
        }
    };
fn clear_elaboration_scratch_tables(elab: &mut ElaboratedModule) {
    elab.charge_decays.clear();
    elab.charge_decays.shrink_to_fit();
    elab.alias_groups.clear();
    elab.alias_groups.shrink_to_fit();
    elab.net_port_merges.clear();
    elab.net_port_merges.shrink_to_fit();
    elab.struct_field_range_idents.clear();
    elab.struct_field_range_idents.shrink_to_fit();
    elab.const_decl_inits.clear();
    elab.const_decl_inits.shrink_to_fit();
}

    if multi.is_empty() {
        set_undriven_z(elab);
        clear_elaboration_scratch_tables(elab);
        return;
    }
    // §28.12: the single-driver entries recorded above are per NET, so with
    // several tristate primitives the last one stood for the whole net. The
    // fold below records the drivers of a resolved net afresh where their
    // strengths matter; without this a net whose tristate drivers all moved
    // to delayed stages kept that one entry, and read as that one primitive,
    // undelayed, with every other driver ignored.
    for n in &multi {
        elab.strength_drivers.remove(n);
    }
    if !elab.pending_cont_assign.is_empty() {
        let pending = std::mem::take(&mut elab.pending_cont_assign);
        for p in pending {
            if pending_lhs_name(&p).is_some_and(|n| multi.contains(&n)) {
                let ca = p.materialize(&elab.parameters);
                elab.continuous_assigns.push(ca);
            } else {
                elab.pending_cont_assign.push(p);
            }
        }
    }
    let all = std::mem::take(&mut elab.continuous_assigns);
    elab.continuous_assigns.reserve(all.len());
    let hier_port_drive: Vec<bool> = all.iter().map(is_hier_port_drive).collect();
    // §10.3.3: each continuous assignment's delay is its OWN — it delays that
    // driver's value before the net resolves it with the others. Folding the
    // drivers into one assign that carried the FIRST driver's delay ran every
    // driver through it: `wor #2 w = a; assign w = b;` delayed `b` by 2 too.
    // Where several drivers meet and any carries a delay, each delayed driver
    // keeps its delay on a driver net of its own (`<net>$drv<k>`), and the
    // fold reads those undelayed.
    let mut fold_drivers: HashMap<String, (usize, bool)> = HashMap::default();
    for (ca, &hier) in all.iter().zip(&hier_port_drive) {
        if let Some(n) = driver_net(ca, hier).filter(|n| multi.contains(n)) {
            let e = fold_drivers.entry(n).or_insert((0, false));
            e.0 += 1;
            e.1 |= cont_assign_has_own_delay(ca);
        }
    }
    let split_delays: HashSet<String> = fold_drivers
        .into_iter()
        .filter(|(_, (count, delayed))| *count > 1 && *delayed)
        .map(|(n, _)| n)
        .collect();
    // §28.16: a primitive's fall delay is recorded under the net it drives.
    // Where the net's drivers get a stage each, that entry moves to the
    // primitive's own stage — a tristate, MOS or zero-rise primitive
    // included — so the net itself is no longer delayed by one of them.
    let split_gate_delays: HashSet<String> = split_delays
        .iter()
        .filter(|n| elab.gate_fall_delays.contains_key(*n))
        .cloned()
        .collect();
    for name in &split_gate_delays {
        elab.gate_fall_delays.remove(name);
    }
    let mut split_count: HashMap<String, usize> = HashMap::default();
    // Per multi-driven net: keep the lhs/delay, and accumulate STRONG drivers
    // and WEAK (pull) drivers into separate `$__wres` chains. A pull driver's
    // rhs is `$__pull(v)`; unwrap it into the weak chain. Final rhs resolves
    // strong first and only falls back to the pull where strong is z.
    struct Acc {
        lhs: Expression,
        delay: u64,
        delay_fall: Option<u64>,
        delay_off: Option<u64>,
        /// §28.16: a primitive's own fall delay. A single primitive driving
        /// at a strength (a resistive switch, `bufif1 (pull0, pull1)`) is
        /// folded here too, and keeps its fall delay apart from the net's.
        gate_delay_fall: Option<u64>,
        /// §28.12 drive-strength levels, strongest first: supply, strong
        /// (the default), pull (`weak` below, which also holds a tri0/tri1
        /// net's implicit pull and a trireg's charge), weak.
        supply: Option<Expression>,
        strong: Option<Expression>,
        weak: Option<Expression>,
        weakest: Option<Expression>,
        /// Tristate-primitive drivers `(ctl, data)`, resolved together with
        /// the strong chain by one `$__wres_tri`.
        tri: Vec<(Expression, Expression)>,
    }
    let mut folded: HashMap<String, Acc> = HashMap::default();
    let mut order: Vec<String> = Vec::new();
    // Per folded net: its drivers with their strengths, and whether any
    // of them makes the strengths worth keeping for `%v`.
    let mut strength: HashMap<String, (Vec<StrengthDriver>, bool)> = HashMap::default();
    for (ca, hier) in all.into_iter().zip(hier_port_drive) {
        let name = driver_net(&ca, hier).filter(|n| multi.contains(n));
        let Some(name) = name else {
            elab.continuous_assigns.push(ca);
            continue;
        };
        let mut ca = ca;
        if split_delays.contains(&name) && cont_assign_has_own_delay(&ca) {
            let k = split_count.entry(name.clone()).or_insert(0);
            let drv = format!("{name}$drv{k}");
            *k += 1;
            if let Some(mut sig) = driver_stage_signal(elab, &name, resolved_cells.get(&name).copied()) {
                sig.name = drv.clone().into();
                sig.direction = None;
                elab.signals.insert(drv.clone(), sig);
            }
            let rhs = make_ident_expr(&drv);
            let zero_delays = cont_assign_delays_are_zero(&ca);
            let mut delayed = ca.clone();
            if delayed.origin().is_some() && delayed.delay_select().is_none() {
                delayed.set_delay_select(continuous_assign_delay_select(&ca.lhs_expr(), elab, None));
            }
            let delayed_full = delayed.make_full_mut();
            delayed_full.lhs = make_ident_expr(&drv);
            if split_gate_delays.contains(&name)
                && let Some(fall) = ca.gate_delay_fall()
            {
                delayed_full.set_delay_fall(Some(fall));
                elab.gate_driven_nets.insert(drv.clone());
                if fall != ca.delay() {
                    elab.gate_fall_delays.insert(drv.clone(), fall);
                }
            }
            let ca_full = ca.make_full_mut();
            // A strength marker stays on the folded driver (its level and
            // §28.12 pair); the delayed driver net carries the bare value.
            let marked = match &ca_full.rhs.kind {
                ExprKind::SystemCall(bx_system_call11) if marker_level(&ca_full.rhs).is_some() => {
                    delayed_full.rhs = bx_system_call11
                        .args
                        .first()
                        .cloned()
                        .unwrap_or_else(|| make_z_expr(ca_full.rhs.span));
                    let mut margs = vec![Expression::new(rhs.kind.clone(), ca_full.rhs.span)];
                    margs.extend(bx_system_call11.args.iter().skip(1).cloned());
                    Some(make_syscall(&bx_system_call11.name, margs, ca_full.rhs.span))
                }
                _ => None,
            };
            elab.continuous_assigns.push(delayed);
            let drive = zero_delays
                .then(|| split_tristate_stage(elab, &drv))
                .flatten()
                .unwrap_or_else(|| Expression::new(rhs.kind, ca_full.rhs.span));
            ca_full.rhs = match marked {
                Some(mut m) => {
                    if let ExprKind::SystemCall(call) = &mut m.kind {
                        call.args[0] = drive;
                    }
                    m
                }
                None => drive,
            };
            ca_full.delay = 0;
            ca_full.set_delay_exprs(None);
            ca_full.set_delay_fall(None);
            ca_full.set_delay_off(None);
        }
        let ca_full = ca.into_full();
        let span = ca_full.rhs.span;
        let slot = folded.entry(name.clone()).or_insert_with(|| {
            order.push(name.clone());
            let split = split_delays.contains(&name);
            Acc {
                lhs: if resolved_cells.contains_key(&name) {
                    make_net_lhs_expr(&name)
                } else {
                    make_ident_expr(&name)
                },
                delay: if split { 0 } else { ca_full.delay },
                delay_fall: if split { None } else { ca_full.delay_fall() },
                delay_off: if split { None } else { ca_full.delay_off() },
                gate_delay_fall: if split { None } else { ca_full.gate_delay_fall() },
                supply: None,
                strong: None,
                weak: None,
                weakest: None,
                tri: Vec::new(),
            }
        });
        // §28.4/§28.7: a tristate primitive with an unknown control drives
        // `L`/`H` (its value or z). Keep the control and the strength pair
        // together so the resolver can distinguish unknown control from X data.
        let marked = marker_level(&ca_full.rhs);
        let code = marker_code(&ca_full.rhs).unwrap_or(6 * 8 + 6);
        let drive = match &ca_full.rhs.kind {
            ExprKind::SystemCall(bx_system_call12) if marked.is_some() => bx_system_call12.args.first().unwrap_or(&ca_full.rhs),
            _ => &ca_full.rhs,
        };
        let net_kind = elab.resolved_net_kinds.get(&name);
        if net_kind != Some(&ResolvedNetKind::RealSum) {
            if ca_full.origin().is_none()
                && let ExprKind::Conditional {
                    condition: ctl,
                    then_expr: data,
                    else_expr,
                } = &drive.kind
                && is_unbased_z(else_expr)
            {
                slot.tri.push((ctl.as_ref().clone(), data.as_ref().clone()));
                let e = strength.entry(name.clone()).or_default();
                e.0.push(StrengthDriver {
                    value: data.as_ref().clone(),
                    ctl: Some(ctl.as_ref().clone()),
                    s0: code / 8,
                    s1: code % 8,
                });
                e.1 = true;
                continue;
            }
        }
        // The resolution folds the source `assign`s together: keep each
        // one's instance scope by the source place of what it drives
        // (§21.7.3 port dumps tell an inout port's two sides by it).
        if let Some((_, scope)) = ca_full.origin() {
            elab.resolved_driver_scopes
                .entry(name.clone()).or_default()
                .push((drive.span.start, drive.span.end, scope.clone()));
        }
        // Unwrap a strength marker into the raw value for its level's chain.
        let level = marked.unwrap_or(1);
        let rhs = if marked.is_some() {
            if let ExprKind::SystemCall(bx_system_call13) = ca_full.rhs.kind {
                bx_system_call13.args.into_iter().next().unwrap_or_else(|| make_z_expr(span))
            } else {
                make_z_expr(span)
            }
        } else {
            ca_full.rhs
        };
        let e = strength.entry(name.clone()).or_default();
        e.0.push(StrengthDriver {
            value: rhs.clone(),
            ctl: None,
            s0: code / 8,
            s1: code % 8,
        });
        e.1 |= marked.is_some();
        let weak = level != 1;
        let slot = folded.get_mut(&name).expect("slot created above");
        // §6.6.2: a wand/triand net ANDs its drivers and a wor/trior net ORs
        // them, instead of the wire rule (z yields, equal passes, conflict ->
        // x). Plain wires and the weak pull chain keep `$__wres`.
        let fold_op = match elab.resolved_net_kinds.get(&name) {
            Some(ResolvedNetKind::Wand) if !weak => "$__wand",
            Some(ResolvedNetKind::Wor) if !weak => "$__wor",
            _ => "$__wres",
        };
        let chain = match level {
            0 => &mut slot.supply,
            1 => &mut slot.strong,
            2 => &mut slot.weak,
            _ => &mut slot.weakest,
        };
        let sums = matches!(
            elab.resolved_net_kinds.get(&name),
            Some(ResolvedNetKind::RealSum)
        );
        *chain = Some(match chain.take() {
            // A `wreal` net adds its drivers. Plain `+` rather than a
            // marker syscall, so this rides the ordinary real arithmetic
            // path and folds like any other sum.
            Some(acc) if sums => Expression::new(
                ExprKind::Binary {
                    op: crate::ast::expr::BinaryOp::Add,
                    left: Box::new(acc),
                    right: Box::new(rhs),
                },
                span,
            ),
            Some(mut acc) => {
                if let ExprKind::SystemCall(bx_system_call14) = &mut acc.kind
                    && bx_system_call14.name == fold_op
                {
                    bx_system_call14.args.push(rhs);
                    acc
                } else {
                    make_syscall(fold_op, vec![acc, rhs], span)
                }
            }
            None => rhs,
        });
    }
    // §6.6.3 tri0/tri1: bits that no driver is driving pull to 0/1. Model that
    // as an implicit WEAK driver, which is exactly what `$__wres_pull` already
    // resolves against the strong chain — so a real driver still wins and only
    // undriven (z) bits take the pull.
    for (name, acc) in folded.iter_mut() {
        if let Some(kind @ (ResolvedNetKind::Supply0 | ResolvedNetKind::Supply1)) =
            elab.resolved_net_kinds.get(name)
        {
            let span = acc.lhs.span;
            let entry = strength.entry(name.clone()).or_default();
            entry.0.push(StrengthDriver {
                value: make_fill_expr(*kind == ResolvedNetKind::Supply1, span),
                ctl: None,
                s0: 7,
                s1: 7,
            });
            entry.1 = true;
        }
        let pull_bit = match elab.resolved_net_kinds.get(name) {
            Some(ResolvedNetKind::Tri0) => Some(false),
            Some(ResolvedNetKind::Tri1) => Some(true),
            _ => None,
        };
        if let Some(one) = pull_bit {
            if acc.weak.is_none() {
                let span = acc.lhs.span;
                acc.weak = Some(make_fill_expr(one, span));
            }
            let w = resolved_cells.get(name).copied().or_else(|| elab.signals.get(name).map(|s| s.width)).unwrap_or(1).max(1);
            let fill = if one { Value::ones(w) } else { Value::zero(w) };
            let e = strength.entry(name.clone()).or_default();
            e.0.push(StrengthDriver {
                value: const_value_literal(&fill, acc.lhs.span)
                    .unwrap_or_else(|| make_fill_expr(one, acc.lhs.span)),
                ctl: None,
                s0: 5,
                s1: 5,
            });
            e.1 = true;
        }
        // §6.6.4 trireg: undriven bits HOLD the previous value — the implicit
        // weak driver is the net's own current value. The self-reference is a
        // fixpoint (held bits re-read unchanged), so settling converges.
        if let Some(&ResolvedNetKind::ChargeStorage(charge)) = elab.resolved_net_kinds.get(name)
        {
            if acc.weak.is_none() {
                acc.weak = Some(make_ident_expr(name));
            }
            // §28.12: the strength of the held charge is its declared size.
            // It is the last entry, also beside a driver of pull strength.
            let e = strength.entry(name.clone()).or_default();
            e.0.push(StrengthDriver {
                value: make_ident_expr(name),
                ctl: None,
                s0: charge,
                s1: charge,
            });
            e.1 = true;
        }
    }
    for (name, (drivers, keep)) in strength {
        // Real sum has its own driver function.
        if keep && elab.resolved_net_kinds.get(&name) != Some(&ResolvedNetKind::RealSum) {
            elab.strength_drivers.insert(name, drivers);
        }
    }
    for name in order {
        if let Some(mut acc) = folded.remove(&name) {
            let span = acc.lhs.span;
            if !acc.tri.is_empty() {
                let w = resolved_cells.get(&name).copied().or_else(|| elab.signals.get(&name).map(|s| s.width)).unwrap_or(1).max(1);
                let mut args = vec![acc.strong.take().unwrap_or_else(|| make_z_fill(w, span))];
                for (ctl, data) in std::mem::take(&mut acc.tri) {
                    args.push(ctl);
                    args.push(data);
                }
                acc.strong = Some(make_syscall("$__wres_tri", args, span));
            }
            // §28.12: a stronger level wins on every bit it drives; a weaker
            // one fills only the bits the stronger levels leave at z.
            let over = |hi: Option<Expression>, lo: Option<Expression>| match (hi, lo) {
                (Some(h), Some(l)) => Some(make_syscall("$__wres_pull", vec![h, l], span)),
                (h, l) => h.or(l),
            };
            let rhs = over(acc.supply, over(acc.strong, over(acc.weak, acc.weakest)))
                .unwrap_or_else(|| make_z_expr(span));
            // §28.12: a net whose drivers carry strengths resolves them by
            // strength — `$__sres(width, pair, ctl, value, ...)`, the
            // resolution `%v` reports. The level chains above only order
            // whole strength classes, so a tristate's `H` beside a pull or an
            // asymmetric pair (`strong0, weak1`) came out wrong.
            let rhs = match elab.strength_drivers.get(&name) {
                Some(drivers) => {
                    let w = resolved_cells.get(&name).copied().or_else(|| elab.signals.get(&name).map(|s| s.width)).unwrap_or(1).max(1);
                    let mut args = vec![
                        const_value_literal(&Value::from_u64(u64::from(w), 32), span)
                            .expect("width literal"),
                    ];
                    // §6.6.4: any driver overrides a trireg's charge, the
                    // last entry, so a large charge does not resolve above
                    // a weak driver.
                    let charge = matches!(
                        elab.resolved_net_kinds.get(&name),
                        Some(ResolvedNetKind::ChargeStorage(_))
                    )
                    .then(|| drivers.len() - 1);
                    if charge.is_some()
                        && let Some(&t) = elab.charge_decays.get(&name)
                    {
                        let ds = drivers.to_vec();
                        let held = charge_decay_stage(elab, &name, w, &ds, t, span);
                        if let Some(last) = elab.strength_drivers.get_mut(&name).and_then(|d| d.last_mut()) {
                            last.value = held;
                        }
                    }
                    let drivers = &elab.strength_drivers[&name];
                    for (i, d) in drivers.iter().enumerate() {
                        let code = if charge == Some(i) { 2 * 8 + 2 } else { d.s0 * 8 + d.s1 };
                        args.push(strength_code_literal(code, span));
                        args.push(d.ctl.clone().unwrap_or_else(|| make_fill_expr(true, span)));
                        args.push(d.value.clone());
                    }
                    let operation = match elab.resolved_net_kinds.get(&name) {
                        Some(ResolvedNetKind::Wand) => "$__sres_and",
                        Some(ResolvedNetKind::Wor) => "$__sres_or",
                        _ => "$__sres",
                    };
                    make_syscall(operation, args, span)
                }
                None => rhs,
            };
            elab.continuous_assigns.push(ContinuousAssignment::with_extras(
                acc.lhs,
                rhs,
                acc.delay,
                // A multi-driver fold merges driver expressions from several
                // scopes (§23.3.3.7 strand resolution); the merged `$__wres`/
                // `$__wor` reads are already bound in their own scopes. Mark it
                // parent-scoped so the simulator does NOT re-infer a parent
                // scope hint from the folded LHS (`l.n`) and requalify a bare
                // driver read that collides with a child declaration into the
                // folded net itself (self-read -> x).
                true,
                acc.delay_fall,
                acc.delay_off,
                acc.gate_delay_fall,
                None,
                None,
                None,
            ));
        }
    }
    set_undriven_z(elab);
    clear_elaboration_scratch_tables(elab);
}

/// §28.16.2.1: the charge a decaying trireg `net` holds. Each bit has a
/// flag, `<net>$decay<i>`, that rises `decay` ticks after the drivers leave
/// the bit at z and falls at once when one drives it again; the flag's
/// inertial delay drops a release shorter than the decay time. While it is
/// set the bit holds x. The drivers, all but the last entry of `drivers`,
/// are resolved without the charge onto `<net>$chargedrv`.
fn charge_decay_stage(
    elab: &mut ElaboratedModule,
    net: &str,
    w: u32,
    drivers: &[StrengthDriver],
    decay: u64,
    span: Span,
) -> Expression {
    let hidden = |elab: &mut ElaboratedModule, name: &str, width: u32, value: Value| {
        elab.signals.insert(
            name.to_string(),
            Signal {
                name: name.to_string().into(),
                width,
                is_signed: false,
                is_real: false,
                is_const: false,
                direction: None,
                value: value.into(),
                type_name: None,
            },
        );
        elab.nets.insert(name.to_string());
    };
    let only = format!("{net}$chargedrv");
    hidden(elab, &only, w, Value::all_z(w));
    let rhs = match &drivers[..drivers.len().saturating_sub(1)] {
        [] => make_z_fill(w, span),
        ds => {
            let mut args = vec![const_value_literal(&Value::from_u64(u64::from(w), 32), span)
                .expect("width literal")];
            for d in ds {
                args.push(strength_code_literal(d.s0 * 8 + d.s1, span));
                args.push(d.ctl.clone().unwrap_or_else(|| make_fill_expr(true, span)));
                args.push(d.value.clone());
            }
            let wired = match elab.resolved_net_kinds.get(net) {
                Some(ResolvedNetKind::Wand) => "$__sres_and",
                Some(ResolvedNetKind::Wor) => "$__sres_or",
                _ => "$__sres",
            };
            make_syscall(wired, args, span)
        }
    };
    elab.continuous_assigns
        .push(ContinuousAssignment::plain(make_ident_expr(&only), rhs));
    let mut flags = Vec::with_capacity(w as usize);
    for i in 0..w {
        let flag = format!("{net}$decay{i}");
        hidden(elab, &flag, 1, Value::zero(1));
        let undriven = Expression::new(
            ExprKind::Binary {
                op: BinaryOp::CaseEq,
                left: Box::new(make_bit_sel_idx(&only, i64::from(i))),
                right: Box::new(make_z_fill(1, span)),
            },
            span,
        );
        elab.continuous_assigns.push(ContinuousAssignment::with_extras(
            make_ident_expr(&flag),
            undriven,
            decay,
            false,
            Some(0),
            None,
            None,
            None,
            None,
            None,
        ));
        flags.push(make_ident_expr(&flag));
    }
    flags.reverse();
    let decayed = Expression::new(
        ExprKind::Binary {
            op: BinaryOp::BitAnd,
            left: Box::new(Expression::new(ExprKind::Concatenation(flags), span)),
            right: Box::new(const_value_literal(&Value::all_x(w), span).expect("x literal")),
        },
        span,
    );
    Expression::new(
        ExprKind::Binary {
            op: BinaryOp::BitXor,
            left: Box::new(make_ident_expr(net)),
            right: Box::new(decayed),
        },
        span,
    )
}

/// The §28.12 resolution marker for a packed strength pair `s0 * 8 + s1`.
fn marker_for_code(code: u8) -> &'static str {
    match (code / 8).max(code % 8) {
        7 if code == 63 => "$__supply",
        0..=3 => "$__weak",
        4..=5 => "$__pull",
        _ => "$__drive",
    }
}

/// A driver expression wrapped in the marker for `code`.
fn drive_at_code(value: Expression, code: u8, span: Span) -> Expression {
    make_syscall(
        marker_for_code(code),
        vec![value, strength_code_literal(code, span)],
        span,
    )
}

/// The packed strength pair a driver carries; an unmarked driver is strong.
fn driver_strength_code(value: &Expression) -> u8 {
    match &value.kind {
        ExprKind::SystemCall(sc)
            if matches!(sc.name.as_str(), "$__supply" | "$__drive" | "$__pull" | "$__weak")
                && sc.args.len() >= 2 =>
        {
            const_eval_i64_with_params(&sc.args[1], None)
                .map(|c| c as u8)
                .unwrap_or(6 * 8 + 6)
        }
        _ => 6 * 8 + 6,
    }
}

/// IEEE 1800 §28.13/§28.14: the strength a switch passes. A resistive
/// switch applies Table 28-8 once per hop; a nonresistive switch passes
/// the strength unchanged except that supply reduces to strong.
fn passed_strength_code(code: u8, hops: usize, resistive: bool) -> u8 {
    const REDUCED: [u8; 8] = [0, 1, 1, 2, 2, 3, 5, 5];
    let reduce = |level: u8| {
        if resistive {
            (0..hops.min(5)).fold(level, |level, _| REDUCED[level as usize])
        } else {
            level.min(6)
        }
    };
    reduce((code / 8).min(7)) * 8 + reduce(code % 8)
}

/// IEEE 1800 §28.8 and §28.13/§28.14: pass one driver through a switch,
/// reducing its strength as the switch kind requires. A value that leaves
/// the switch strong takes no marker: that is what an unmarked driver is.
fn attenuate_switch_driver(
    value: &Expression,
    hops: usize,
    resistive: bool,
    span: Span,
    gate: impl FnOnce(Expression) -> Expression,
) -> Expression {
    let inner = super::nettypes::unmarked_driver(value).unwrap_or(value).clone();
    drive_unless_strong(gate(inner), passed_strength_code(driver_strength_code(value), hops, resistive), span)
}

/// `value` driven at `code`, left unmarked at the default strong pair.
fn drive_unless_strong(value: Expression, code: u8, span: Span) -> Expression {
    if code == 6 * 8 + 6 {
        value
    } else {
        drive_at_code(value, code, span)
    }
}

/// The strength pair a net carries by its declaration alone (§28.15).
fn implicit_strength_code(kind: Option<&ResolvedNetKind>) -> Option<u8> {
    match kind? {
        ResolvedNetKind::Supply0 | ResolvedNetKind::Supply1 => Some(63),
        ResolvedNetKind::Tri0 | ResolvedNetKind::Tri1 => Some(5 * 8 + 5),
        &ResolvedNetKind::ChargeStorage(charge) => Some(charge * 8 + charge),
        _ => None,
    }
}

/// The two strength pairs' larger level for each value.
fn stronger_code(a: u8, b: u8) -> u8 {
    (a / 8).max(b / 8) * 8 + (a % 8).max(b % 8)
}

/// The value and data terminal of a MOS output tagged by gate lowering, and
/// whether the switch is resistive.
fn mos_tag(e: &Expression) -> Option<(&Expression, &Expression, bool)> {
    match &e.kind {
        ExprKind::SystemCall(sc) if sc.name == "$__mos" || sc.name == "$__rmos" => {
            Some((sc.args.first()?, sc.args.get(1)?, sc.name == "$__rmos"))
        }
        _ => None,
    }
}

/// §28.7, Table 28-6: high-impedance data leaves a MOS output at z for every
/// control, an unknown one included, where `ctl ? data : 'z` merges two z
/// branches to x (§11.4.11, Table 11-21). Turn the switch off for such data.
fn mos_tristate(value: &Expression, data: &Expression) -> Expression {
    let ExprKind::Conditional {
        condition,
        then_expr,
        else_expr,
    } = &value.kind
    else {
        return value.clone();
    };
    let span = value.span;
    let binary = |op, left, right| {
        Expression::new(
            ExprKind::Binary {
                op,
                left: Box::new(left),
                right: Box::new(right),
            },
            span,
        )
    };
    let driven = binary(BinaryOp::CaseNeq, data.clone(), (**else_expr).clone());
    let condition = binary(BinaryOp::LogAnd, (**condition).clone(), driven);
    make_tristate(condition, (**then_expr).clone(), span)
}

/// §28.13/§28.14: a MOS switch passes its data terminal's strength —
/// supply reduced to strong through `nmos`/`pmos`/`cmos`, Table 28-8
/// through the resistive forms. Gate lowering tags the output
/// `$__mos(value, data)` / `$__rmos(value, data)`; here, with every driver
/// in hand, the tag becomes the strength marker the data net carries.
///
/// The strength follows the net back through other MOS switches, through
/// bidirectional switches and through port connections. Where the drivers of
/// a net differ in strength, each value takes the strongest level any of
/// them gives it, which is the level the winning driver has. An output that
/// is strong keeps the plain tristate form: it needs no strength resolution,
/// and its delays and its unknown control (§28.7) stay on the usual path.
pub fn resolve_mos_strengths(elab: &mut ElaboratedModule) {
    let tagged = elab
        .continuous_assigns
        .iter()
        .any(|ca| ca.as_full().is_some_and(|f| mos_tag(&f.rhs).is_some()))
        || elab.pending_cont_assign.iter().any(|p| mos_tag(&p.rhs_source).is_some());
    if !tagged {
        return;
    }
    type NetSpan = (String, u32, u32);
    /// How a strength reaches a net from another one.
    #[derive(Clone, Copy)]
    enum Via {
        Switch { resistive: bool },
        Port,
    }
    impl Via {
        fn pass(self, code: u8) -> u8 {
            match self {
                Via::Switch { resistive } => passed_strength_code(code, 1, resistive),
                Via::Port => code,
            }
        }
    }
    // An inlined instance's MOS switch may still be pending.
    let mut pending: Vec<Option<PendingContAssign>> = Vec::new();
    for p in std::mem::take(&mut elab.pending_cont_assign) {
        if mos_tag(&p.rhs_source).is_some() {
            let ca = p.materialize(&elab.parameters);
            elab.continuous_assigns.push(ca);
        } else {
            pending.push(Some(p));
        }
    }
    let mut assigns_of: HashMap<String, Vec<usize>> = HashMap::default();
    for (i, ca) in elab.continuous_assigns.iter().enumerate() {
        if let Some((net, _, _)) = cont_assign_driver_span(&ca.lhs_expr(), elab) {
            assigns_of.entry(net).or_default().push(i);
        }
    }
    let mut pending_of: HashMap<String, Vec<usize>> = HashMap::default();
    for (i, p) in pending.iter().enumerate() {
        if let Some((net, _, _)) = p
            .as_ref()
            .and_then(|p| cont_assign_driver_span(&p.materialize_lhs(), elab))
        {
            pending_of.entry(net).or_default().push(i);
        }
    }
    let root = format!("{}.", elab.name);
    let terminal = |e: &Expression, elab: &ElaboratedModule| -> Option<NetSpan> {
        cont_assign_driver_span(e, elab).or_else(|| {
            let name = ident_flat_name(e)?;
            let local = name.strip_prefix(root.as_str())?;
            cont_assign_driver_span(&make_ident_expr(local), elab)
        })
    };
    let mut switches_of: HashMap<String, Vec<(NetSpan, NetSpan, bool)>> = HashMap::default();
    for sw in &elab.tran_switches {
        if let (Some(a), Some(b)) = (terminal(&sw.a, elab), terminal(&sw.b, elab)) {
            switches_of
                .entry(a.0.clone())
                .or_default()
                .push((a.clone(), b.clone(), sw.resistive));
            switches_of.entry(b.0.clone()).or_default().push((b, a, sw.resistive));
        }
    }

    // Walk back from the data terminals: `known` collects the strengths that
    // drivers have of their own, `passed_on` what one net gets from another.
    let mut known: Vec<(NetSpan, u8)> = Vec::new();
    let mut passed_on: HashMap<String, Vec<(NetSpan, NetSpan, Via)>> = HashMap::default();
    let mut visited: HashSet<String> = HashSet::default();
    let mut work: Vec<String> = elab
        .continuous_assigns
        .iter()
        .filter_map(|ca| cont_assign_driver_span(mos_tag(&ca.as_full()?.rhs)?.1, elab))
        .map(|(net, _, _)| net)
        .collect();
    while let Some(net) = work.pop() {
        if !visited.insert(net.clone()) {
            continue;
        }
        for i in pending_of.remove(&net).unwrap_or_default() {
            if let Some(p) = pending[i].take() {
                assigns_of
                    .entry(net.clone())
                    .or_default()
                    .push(elab.continuous_assigns.len());
                let ca = p.materialize(&elab.parameters);
                elab.continuous_assigns.push(ca);
            }
        }
        let width = elab.signals.get(&net).map_or(1, |s| s.width.max(1));
        if let Some(code) = implicit_strength_code(elab.resolved_net_kinds.get(&net)) {
            known.push(((net.clone(), 0, width - 1), code));
        }
        let mut reach = |from: NetSpan, to: NetSpan, via: Via, work: &mut Vec<String>| {
            work.push(from.0.clone());
            passed_on.entry(from.0.clone()).or_default().push((from, to, via));
        };
        for &i in assigns_of.get(&net).map(Vec::as_slice).unwrap_or(&[]) {
            let ca = &elab.continuous_assigns[i];
            let Some(to) = cont_assign_driver_span(&ca.lhs_expr(), elab) else {
                continue;
            };
            let rhs = ca.rhs_expr();
            let source = match mos_tag(&rhs) {
                Some((_, data, resistive)) => cont_assign_driver_span(data, elab)
                    .map(|from| (from, Via::Switch { resistive })),
                // §23.3.3.2: a port connection between nets joins them.
                None if ca.rhs_parent_scoped() && ca.origin().is_none() => {
                    cont_assign_driver_span(&rhs, elab).map(|from| (from, Via::Port))
                }
                None => None,
            };
            match source {
                Some((from, via)) => reach(from, to, via, &mut work),
                None => {
                    // A MOS switch whose data terminal is a variable or an
                    // expression passes a strong value.
                    let code = match mos_tag(&rhs) {
                        Some((_, _, resistive)) => passed_strength_code(6 * 8 + 6, 1, resistive),
                        None => driver_strength_code(&rhs),
                    };
                    known.push((to, code));
                }
            }
        }
        for (to, from, resistive) in switches_of.remove(&net).unwrap_or_default() {
            reach(from, to, Via::Switch { resistive }, &mut work);
        }
    }
    elab.pending_cont_assign = pending.into_iter().flatten().collect();

    // Pass the known strengths forward. A net's level only ever rises, so
    // this settles, also around a ring of switches.
    let overlap = |a: &NetSpan, b: &NetSpan| a.0 == b.0 && a.1 <= b.2 && b.1 <= a.2;
    let mut carried: HashMap<String, Vec<(NetSpan, u8)>> = HashMap::default();
    while let Some((span, code)) = known.pop() {
        let entries = carried.entry(span.0.clone()).or_default();
        match entries.iter_mut().find(|(s, _)| *s == span) {
            Some((_, old)) => {
                let raised = stronger_code(*old, code);
                if raised == *old {
                    continue;
                }
                *old = raised;
            }
            None => entries.push((span.clone(), code)),
        }
        for (from, to, via) in passed_on.get(&span.0).map(Vec::as_slice).unwrap_or(&[]) {
            if overlap(from, &span) {
                known.push((to.clone(), via.pass(code)));
            }
        }
    }

    let mut resolved: Vec<(usize, Expression)> = Vec::new();
    for (i, ca) in elab.continuous_assigns.iter().enumerate() {
        let Some(f) = ca.as_full() else { continue };
        let Some((value, data, resistive)) = mos_tag(&f.rhs) else {
            continue;
        };
        // Data that nothing drives is z, whatever its strength.
        let code = cont_assign_driver_span(data, elab)
            .and_then(|span| {
                carried
                    .get(&span.0)?
                    .iter()
                    .filter(|(s, _)| overlap(s, &span))
                    .map(|&(_, code)| code)
                    .reduce(stronger_code)
            })
            .unwrap_or(6 * 8 + 6);
        let code = passed_strength_code(code, 1, resistive);
        let rhs = if code != 6 * 8 + 6 {
            drive_at_code(value.clone(), code, f.rhs.span)
        } else if ident_flat_name(data).is_none_or(|n| {
            // These nets are never z.
            !matches!(
                elab.resolved_net_kinds.get(&n),
                Some(
                    ResolvedNetKind::Supply0
                        | ResolvedNetKind::Supply1
                        | ResolvedNetKind::Tri0
                        | ResolvedNetKind::Tri1
                )
            )
        }) && ca.lhs_ident_name().is_none_or(|n| {
            // The resolution of several drivers tells z data by itself.
            assigns_of.get(n.as_ref()).is_none_or(|a| a.len() < 2) && !pending_of.contains_key(n.as_ref())
        }) {
            mos_tristate(value, data)
        } else {
            value.clone()
        };
        resolved.push((i, rhs));
    }
    for (i, rhs) in resolved {
        elab.continuous_assigns[i].make_full_mut().rhs = rhs;
    }
}

pub fn resolve_bidirectional_switches(elab: &mut ElaboratedModule) {
    let switches = std::mem::take(&mut elab.tran_switches);
    if switches.is_empty() {
        return;
    }
    // A terminal's drivers may live in a sub-module and still be pending. The
    // pass needs every driver of every terminal in hand, so materialize them.
    // Only designs that actually contain a switch pay for this.
    let pending = std::mem::take(&mut elab.pending_cont_assign);
    for p in pending {
        let ca = p.materialize(&elab.parameters);
        elab.continuous_assigns.push(ca);
    }
    // §28.3.6: an array of tran gates can join equally wide slices. Pass
    // each original driver in both directions, never the resolved terminal
    // value (which would feed back and retain a released driver).
    let mut slices: HashMap<String, Vec<(&Expression, &Expression)>> = HashMap::default();
    for sw in &switches {
        if sw.ctl.is_none() && !sw.resistive
            && (matches!(sw.a.kind, ExprKind::RangeSelect(_))
                || matches!(sw.b.kind, ExprKind::RangeSelect(_)))
            && let Some((a, al, ah)) = cont_assign_net_span(&sw.a, elab, None)
            && let Some((b, bl, bh)) = cont_assign_net_span(&sw.b, elab, None)
            && ah - al == bh - bl
        {
            slices.entry(a).or_default().push((&sw.a, &sw.b));
            slices.entry(b).or_default().push((&sw.b, &sw.a));
        }
    }
    if !slices.is_empty() {
        for i in 0..elab.continuous_assigns.len() {
            let ca = &elab.continuous_assigns[i];
            let Some(name) = ca.lhs_ident_name() else { continue };
            let Some(edges) = slices.get(name.as_ref()) else { continue };
            let Some(mut signal) = driver_stage_signal(elab, &name, None) else { continue };
            let mut stage = format!("{name}$tran{i}");
            while elab.signals.contains_key(&stage) {
                stage.push('$');
            }
            signal.name = stage.clone().into();
            signal.direction = None;
            elab.signals.insert(stage.clone(), signal);
            let input = make_ident_expr(&stage);
            let lhs = ca.lhs_expr().into_owned();
            elab.continuous_assigns[i].make_full_mut().lhs = input.clone();
            elab.continuous_assigns.push(ContinuousAssignment::plain(lhs, input.clone()));
            for &(from, to) in edges {
                let mut source = from.clone();
                if let ExprKind::RangeSelect(select) = &mut source.kind {
                    *select.expr = input.clone();
                } else {
                    source = input.clone();
                }
                elab.continuous_assigns.push(ContinuousAssignment::plain(to.clone(), source));
            }
        }
    }
    // A cross-module terminal names the top module explicitly; signals and
    // driver lvalues are keyed without that root.
    let root = format!("{}.", elab.name);
    let norm = |n: String| -> String {
        n.strip_prefix(root.as_str())
            .map(|r| r.to_string())
            .unwrap_or(n)
    };

    struct ParsedSwitch {
        na: String,
        nb: String,
        span: Span,
        ctl: Option<Expression>,
        active_high: bool,
        resistive: bool,
    }
    let mut parsed: Vec<ParsedSwitch> = Vec::with_capacity(switches.len());
    // §28.8: successive switches of one kind between the same two nets (an
    // array) are one, which conducts when any does. Each one folded doubled the drivers.
    let mut controls: Vec<Vec<Option<Expression>>> = Vec::new();
    let mut all_terminals: HashSet<String> = HashSet::default();
    let mut cond_terminals: HashSet<String> = HashSet::default();
    for sw in switches {
        let (Some(na), Some(nb)) = (
            ident_flat_name(&sw.a).map(&norm),
            ident_flat_name(&sw.b).map(&norm),
        ) else {
            continue;
        };
        all_terminals.insert(na.clone());
        all_terminals.insert(nb.clone());
        // A resistive switch reduces the strength of what it passes (§28.8),
        // so its terminals are not one net: like a conditional switch, it
        // keeps its component on the per-switch path.
        if sw.ctl.is_some() || sw.resistive {
            cond_terminals.insert(na.clone());
            cond_terminals.insert(nb.clone());
        }
        if let (Some(last), Some(ctls)) = (parsed.last(), controls.last_mut())
            && ((&last.na, &last.nb) == (&na, &nb) || (&last.na, &last.nb) == (&nb, &na))
            && (last.active_high, last.resistive) == (sw.active_high, sw.resistive)
        {
            ctls.push(sw.ctl);
            continue;
        }
        controls.push(vec![sw.ctl]);
        parsed.push(ParsedSwitch {
            na,
            nb,
            span: sw.a.span,
            ctl: None,
            active_high: sw.active_high,
            resistive: sw.resistive,
        });
    }
    for (sw, ctls) in parsed.iter_mut().zip(controls) {
        // `None` always conducts
        let Some(mut ctls) = ctls.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let op = if sw.active_high { BinaryOp::BitOr } else { BinaryOp::BitAnd };
        while ctls.len() > 1 {
            let mut rest = ctls.into_iter();
            let mut halved = Vec::new();
            while let Some(left) = rest.next() {
                halved.push(match rest.next() {
                    Some(right) => Expression::new(
                        ExprKind::Binary {
                            op,
                            left: Box::new(left),
                            right: Box::new(right),
                        },
                        sw.span,
                    ),
                    None => left,
                });
            }
            ctls = halved;
        }
        sw.ctl = ctls.pop();
    }
    if parsed.is_empty() {
        return;
    }

    // Extract every continuous driver targeting any switch terminal in ONE O(C)
    // pass instead of scanning `continuous_assigns` twice per switch.
    let mut drivers_by_lhs: HashMap<String, Vec<Expression>> = HashMap::default();
    elab.continuous_assigns.retain(|ca| {
        if let Some(lhs) = ca.lhs_ident_name() {
            let key = norm(lhs.into_owned());
            if all_terminals.contains(&key) {
                let mut driver = ca.rhs_expr().into_owned();
                // The drivers move to assignments without an origin. Keep a
                // written `en ? d : 'z` apart from a tristate primitive: with
                // `en` unknown it drives x, not the primitive's `L` or `H`.
                if ca.origin().is_some() {
                    let value = match &mut driver.kind {
                        ExprKind::SystemCall(sc) if super::nettypes::is_strength_marker(&sc.name) => {
                            sc.args.first_mut()
                        }
                        _ => Some(&mut driver),
                    };
                    if let Some(value) = value
                        && matches!(value.kind, ExprKind::Conditional { .. })
                    {
                        let span = value.span;
                        let kind = std::mem::replace(&mut value.kind, ExprKind::Empty);
                        value.kind = ExprKind::Paren(Box::new(Expression::new(kind, span)));
                    }
                }
                drivers_by_lhs.entry(key).or_default().push(driver);
                return false;
            }
        }
        true
    });

    // §28.15: a supply, tri0/tri1 or trireg terminal drives its switch
    // from the net type itself, not from a continuous assignment, so the
    // extraction above never saw that driver and the far terminal read
    // high-impedance. Record each such terminal's implicit driver, at the
    // strength the net type declares, for the terminals it reaches. The net
    // itself gets it from its type: a trireg's own charge must not count as
    // one of its drivers, which override it (§6.6.4). A trireg's charge is
    // its held value; one nothing else drives is high-impedance and passes
    // nothing.
    let mut implicit_drivers: HashMap<String, Expression> = HashMap::default();
    for name in &all_terminals {
        let kind = elab.resolved_net_kinds.get(name);
        let Some(code) = implicit_strength_code(kind) else {
            continue;
        };
        let span = parsed
            .iter()
            .find(|sw| &sw.na == name || &sw.nb == name)
            .map_or(Span::dummy(), |sw| sw.span);
        let value = match kind {
            Some(ResolvedNetKind::ChargeStorage(_)) => {
                if drivers_by_lhs.get(name).is_none_or(|d| d.is_empty()) {
                    continue;
                }
                make_ident_expr(name)
            }
            Some(ResolvedNetKind::Supply1 | ResolvedNetKind::Tri1) => make_fill_expr(true, span),
            _ => make_fill_expr(false, span),
        };
        implicit_drivers.insert(name.clone(), drive_at_code(value, code, span));
    }
    let charge_level = |name: &str| match elab.resolved_net_kinds.get(name) {
        Some(ResolvedNetKind::ChargeStorage(level)) => Some(*level),
        _ => None,
    };
    let drives_at_strength = |drivers: &HashMap<String, Vec<Expression>>, name: &str| {
        (implicit_drivers.contains_key(name) && charge_level(name).is_none())
            || drivers
                .get(name)
                .is_some_and(|ds| ds.iter().any(|d| driver_strength_code(d) != 6 * 8 + 6))
    };
    let carries_strength = |drivers: &HashMap<String, Vec<Expression>>, name: &str| {
        implicit_drivers.contains_key(name) || drives_at_strength(drivers, name)
    };
    // What `terminal` gets from the declaration of `origin`. §6.6.4.1: a
    // smaller charge leaves a larger one as it is.
    let implicit_for = |origin: &str, terminal: &str| {
        implicit_drivers
            .get(origin)
            .filter(|_| charge_level(origin).is_none() || charge_level(terminal) <= charge_level(origin))
    };

    // §28.8: propagate original drivers through each static network that is
    // resistive or carries a strength before resolving any terminal. For one
    // driver, a longer path adds no strength that its least-resistive path
    // did not already deliver. A nonresistive path only reduces supply to
    // strong (§28.13).
    if parsed.iter().any(|sw| {
        sw.ctl.is_none()
            && (sw.resistive
                || carries_strength(&drivers_by_lhs, &sw.na)
                || carries_strength(&drivers_by_lhs, &sw.nb))
    }) {
        use std::collections::VecDeque;
        let mut graph: HashMap<&str, Vec<(&str, usize)>> = HashMap::default();
        let mut dynamic = HashSet::default();
        for sw in &parsed {
            if sw.ctl.is_some() {
                dynamic.insert(sw.na.as_str());
                dynamic.insert(sw.nb.as_str());
            } else {
                let cost = usize::from(sw.resistive);
                graph.entry(&sw.na).or_default().push((&sw.nb, cost));
                graph.entry(&sw.nb).or_default().push((&sw.na, cost));
            }
        }
        let mut visited = HashSet::default();
        let mut resolved = HashSet::default();
        for switch in parsed.iter().filter(|sw| sw.ctl.is_none()) {
            let root = switch.na.as_str();
            if !visited.insert(root) {
                continue;
            }
            let mut members = vec![root];
            let mut cursor = 0;
            while let Some(&name) = members.get(cursor) {
                cursor += 1;
                for &(next, _) in &graph[name] {
                    if visited.insert(next) {
                        members.push(next);
                    }
                }
            }
            if members.iter().any(|name| dynamic.contains(name)) {
                continue;
            }
            // Plain strong networks collapse into one net below.
            let resistive = members.iter().any(|name| graph[name].iter().any(|&(_, cost)| cost != 0));
            if !resistive && !members.iter().any(|name| carries_strength(&drivers_by_lhs, name)) {
                continue;
            }
            members.sort_unstable();
            let originals: Vec<_> = members.iter()
                .map(|&name| (name, drivers_by_lhs.remove(name).unwrap_or_default()))
                .collect();
            for (origin, drivers) in originals {
                if drivers.is_empty() && !implicit_drivers.contains_key(origin) {
                    continue;
                }
                let mut distance = HashMap::default();
                let mut work = VecDeque::from([(origin, 0)]);
                distance.insert(origin, 0);
                while let Some((node, hops)) = work.pop_front() {
                    if distance[node] != hops {
                        continue;
                    }
                    for &(next, cost) in &graph[node] {
                        let candidate = hops + cost;
                        if distance.get(next).is_some_and(|&best| candidate >= best) {
                            continue;
                        }
                        distance.insert(next, candidate);
                        if cost == 0 {
                            work.push_front((next, candidate));
                        } else {
                            work.push_back((next, candidate));
                        }
                    }
                }
                for &terminal in &members {
                    let hops = distance[terminal];
                    let slot = drivers_by_lhs.entry(terminal.to_owned()).or_default();
                    if terminal == origin {
                        slot.extend(drivers.iter().cloned());
                    } else {
                        slot.extend(drivers.iter().chain(implicit_for(origin, terminal)).map(|driver| {
                            attenuate_switch_driver(driver, hops, hops > 0, switch.span, |value| value)
                        }));
                    }
                }
            }
            for name in members {
                resolved.insert(name.to_owned());
                if let Some(drivers) = drivers_by_lhs.remove(name) {
                    for driver in drivers {
                        elab.continuous_assigns.push(ContinuousAssignment::plain_scoped(
                            make_ident_expr(name), driver, true,
                        ));
                    }
                }
            }
        }
        parsed.retain(|sw| !resolved.contains(&sw.na));
    }

    // Build Union-Find over unconditional (`tran`/`rtran`) switches so pure
    // unconditional switch networks collapse to O(N) connected-component nets
    // instead of N quadratic `$__tranif` daisy chains.
    struct Dsu {
        parent: Vec<usize>,
        size: Vec<usize>,
    }
    impl Dsu {
        fn find(&mut self, mut x: usize) -> usize {
            while self.parent[x] != x {
                let p = self.parent[x];
                self.parent[x] = self.parent[p];
                x = p;
            }
            x
        }
        fn union(&mut self, a: usize, b: usize) {
            let (mut ra, mut rb) = (self.find(a), self.find(b));
            if ra == rb {
                return;
            }
            if self.size[ra] < self.size[rb] {
                std::mem::swap(&mut ra, &mut rb);
            }
            self.parent[rb] = ra;
            self.size[ra] += self.size[rb];
        }
    }

    let mut dsu_ids: HashMap<String, usize> = HashMap::default();
    let mut dsu_names: Vec<String> = Vec::new();
    let mut dsu_spans: Vec<Span> = Vec::new();
    let mut dsu = Dsu {
        parent: Vec::new(),
        size: Vec::new(),
    };
    let mut get_dsu_id = |name: &str, span: Span, dsu: &mut Dsu| -> usize {
        if let Some(&id) = dsu_ids.get(name) {
            id
        } else {
            let id = dsu_names.len();
            dsu_names.push(name.to_string());
            dsu_spans.push(span);
            dsu.parent.push(id);
            dsu.size.push(1);
            dsu_ids.insert(name.to_string(), id);
            id
        }
    };
    for sw in &parsed {
        if sw.ctl.is_none() && !sw.resistive {
            let ia = get_dsu_id(&sw.na, sw.span, &mut dsu);
            let ib = get_dsu_id(&sw.nb, sw.span, &mut dsu);
            dsu.union(ia, ib);
        }
    }

    // Any unconditional component containing a conditional-switch terminal stays
    // on the per-switch `$__tranif` path so control switching keeps full fidelity.
    let mut cond_roots: HashSet<usize> = HashSet::default();
    for t in &cond_terminals {
        if let Some(&id) = dsu_ids.get(t) {
            cond_roots.insert(dsu.find(id));
        }
    }

    // Group pure unconditional components by root.
    let mut comp_members: HashMap<usize, Vec<(usize, String)>> = HashMap::default();
    for (id, name) in dsu_names.iter().enumerate() {
        let root_id = dsu.find(id);
        if !cond_roots.contains(&root_id) {
            comp_members
                .entry(root_id)
                .or_default()
                .push((id, name.clone()));
        }
    }
    let mut roots: Vec<usize> = comp_members.keys().copied().collect();
    roots.sort_unstable();
    for r in roots {
        let mut members = comp_members.remove(&r).unwrap();
        let span = dsu_spans[members[0].0];
        members.sort_by(|a, b| a.1.cmp(&b.1));
        let mut all_drivers: Vec<Expression> = Vec::new();
        for &(_, ref name) in &members {
            if let Some(ds) = drivers_by_lhs.remove(name) {
                all_drivers.extend(ds);
            }
        }
        let group_expr = match all_drivers.len() {
            0 => make_z_expr(span),
            1 => all_drivers.into_iter().next().unwrap(),
            _ => make_syscall("$__wres", all_drivers, span),
        };
        let rep_idx = members
            .iter()
            .enumerate()
            .max_by_key(|&(_, (_, name))| {
                (
                    elab.signals.get(name).map_or(1, |s| s.width),
                    std::cmp::Reverse(name),
                )
            })
            .map(|(i, _)| i)
            .unwrap_or(0);
        let rep_name = &members[rep_idx].1;
        elab.continuous_assigns
            .push(ContinuousAssignment::plain_scoped(
                make_ident_expr(rep_name),
                group_expr,
                true,
            ));
        for (idx, (_, name)) in members.iter().enumerate() {
            if idx != rep_idx {
                elab.continuous_assigns
                    .push(ContinuousAssignment::plain_scoped(
                        make_ident_expr(name),
                        make_ident_expr(rep_name),
                        true,
                    ));
            }
        }
    }

    // Remaining switches (conditional switches and any unconditional switches
    // connected to them) use O(1) driver-map lookups instead of Vec::retain.
    let mut emitted_order: Vec<String> = Vec::new();
    let mut emitted_seen: HashSet<String> = HashSet::default();
    let take_drivers = |map: &mut HashMap<String, Vec<Expression>>, name: &str, span: Span| {
        match map.remove(name) {
            None => None,
            Some(mut rhs) if rhs.len() == 1 => rhs.pop(),
            Some(rhs) if rhs.is_empty() => None,
            Some(rhs) => Some(make_syscall("$__wres", rhs, span)),
        }
    };
    // §28.8: in a tree with one driven terminal every other terminal
    // receives the value across its unique path from that source. Emit
    // each edge once, using the parent net rather than cloning its whole
    // driver expression. This also keeps long chains linear in size.
    if parsed.len() > 1 && parsed.iter().any(|s| s.ctl.is_some()) {
        let mut graph: HashMap<&str, Vec<(&str, usize)>> = HashMap::default();
        for (i, sw) in parsed.iter().enumerate() {
            graph.entry(&sw.na).or_default().push((&sw.nb, i));
            graph.entry(&sw.nb).or_default().push((&sw.na, i));
        }
        let mut visited = HashSet::default();
        let mut handled = vec![false; parsed.len()];
        for sw in &parsed {
            for root in [sw.na.as_str(), sw.nb.as_str()] {
                if !drivers_by_lhs.contains_key(root) || !visited.insert(root) {
                    continue;
                }
                let mut queue = vec![root];
                let mut edges = Vec::new();
                let mut eligible = true;
                let mut pos = 0;
                while pos < queue.len() {
                    let node = queue[pos];
                    pos += 1;
                    if (node != root && drivers_by_lhs.contains_key(node))
                        || implicit_drivers.contains_key(node) || charge_level(node).is_some()
                        || carries_strength(&drivers_by_lhs, node)
                    {
                        eligible = false;
                    }
                    for &(next, i) in &graph[node] {
                        if parsed[i].resistive || parsed[i].ctl.is_none() {
                            eligible = false;
                        }
                        if visited.insert(next) {
                            edges.push((node, next, i));
                            queue.push(next);
                        }
                    }
                }
                if !eligible || edges.len() < 2
                    || queue.iter().map(|n| graph[n].len()).sum::<usize>() != edges.len() * 2
                {
                    continue;
                }
                emitted_order.push(root.to_string());
                for (parent, child, i) in edges {
                    let link = &parsed[i];
                    let span = link.span;
                    let rhs = make_syscall(
                        "$__tranif",
                        vec![make_z_expr(span), make_ident_expr(parent),
                             link.ctl.clone().unwrap(), make_fill_expr(link.active_high, span)],
                        span,
                    );
                    drivers_by_lhs.insert(child.to_string(), vec![rhs]);
                    emitted_order.push(child.to_string());
                    handled[i] = true;
                }
            }
        }
        drop(graph);
        let mut keep = handled.into_iter();
        parsed.retain(|_| !keep.next().unwrap());
    }
    for sw in parsed {
        let is_pure_uncond = sw.ctl.is_none()
            && !sw.resistive
            && dsu_ids
                .get(&sw.na)
                .is_some_and(|&id| !cond_roots.contains(&dsu.find(id)));
        if is_pure_uncond {
            continue;
        }
        let span = sw.span;
        // §28.13: a nonresistive switch passes each driver's strength
        // (supply reduced to strong). The `$__tranif` form below resolves
        // values only, which boosted a pull or weak driver to strong and
        // let it fight a stronger driver on the far terminal, so a switch
        // either of whose terminals carries a strength takes the same
        // per-driver path as a resistive switch.
        // The charges of two triregs are shared by `$__tranif_charge` below.
        let two_charges = charge_level(&sw.na).is_some() && charge_level(&sw.nb).is_some();
        let marked = [&sw.na, &sw.nb].iter().any(|name| {
            if two_charges {
                drives_at_strength(&drivers_by_lhs, name)
            } else {
                carries_strength(&drivers_by_lhs, name)
            }
        });
        if sw.resistive || marked {
            // §28.8, §28.14 (Table 28-8): each terminal keeps its own raw
            // drivers (never collapsing distinct strengths via `$__wres`) and
            // receives each driver from the other side reduced in strength.
            let raw_a = drivers_by_lhs.remove(&sw.na).unwrap_or_default();
            let raw_b = drivers_by_lhs.remove(&sw.nb).unwrap_or_default();
            let gated = |v: Expression| match &sw.ctl {
                None => v,
                Some(c) => {
                    let cond = if sw.active_high {
                        c.clone()
                    } else {
                        Expression::new(
                            ExprKind::Unary {
                                op: UnaryOp::LogNot,
                                operand: Box::new(c.clone()),
                            },
                            span,
                        )
                    };
                    make_tristate(cond, v, span)
                }
            };
            let passed = |driver: &Expression| {
                attenuate_switch_driver(driver, 1, sw.resistive, span, gated)
            };
            let sides = [(&sw.na, &raw_a, &sw.nb, &raw_b), (&sw.nb, &raw_b, &sw.na, &raw_a)];
            for (me, own_me, far, other) in sides {
                if emitted_seen.insert(me.clone()) {
                    emitted_order.push(me.clone());
                }
                let slot = drivers_by_lhs.entry(me.clone()).or_default();
                slot.extend(own_me.iter().cloned());
                slot.extend(other.iter().chain(implicit_for(far, me)).map(passed));
            }
            continue;
        }
        let own_a = take_drivers(&mut drivers_by_lhs, &sw.na, span);
        let own_b = take_drivers(&mut drivers_by_lhs, &sw.nb, span);
        let own_a = own_a.unwrap_or_else(|| make_z_expr(span));
        let own_b = own_b.unwrap_or_else(|| make_z_expr(span));

        let ctl = sw.ctl.unwrap_or_else(|| {
            Expression::new(
                ExprKind::Number(Box::new(
                    crate::ast::expr::NumberLiteral::UnbasedUnsized('1'),
                )),
                span,
            )
        });
        let active = Expression::new(
            ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::UnbasedUnsized(
                if sw.active_high { '1' } else { '0' },
            ))),
            span,
        );
        // §6.6.4.1: a capacitive network's trireg terminals share charge
        // by size — the larger charge wins, equal charges with different
        // values resolve to x. The charge itself is only added later, as
        // the fold's self-driver, so a plain `$__tranif` of the raw
        // drivers never sees it (both sides read z while capacitive).
        // Fill each trireg terminal's raw drivers with the net's own
        // held value and let `$__tranif_charge` resolve the two sides
        // by strength: a driven side counts at its drive strength, a
        // capacitive side at its declared charge level (0 for a plain
        // net, whose undriven value is z).
        let (level_a, level_b) = (charge_level(&sw.na), charge_level(&sw.nb));
        let (rhs_a, rhs_b) = if level_a.is_some() || level_b.is_some() {
            let filled = |own: &Expression, name: &str, level: Option<u8>| match level {
                Some(_) => make_syscall(
                    "$__wres_pull",
                    vec![own.clone(), make_ident_expr(name)],
                    span,
                ),
                None => own.clone(),
            };
            let filled_a = filled(&own_a, &sw.na, level_a);
            let filled_b = filled(&own_b, &sw.nb, level_b);
            let level = |l: Option<u8>| strength_code_literal(l.unwrap_or(0), span);
            (
                make_syscall(
                    "$__tranif_charge",
                    vec![
                        filled_a.clone(),
                        filled_b.clone(),
                        ctl.clone(),
                        active.clone(),
                        level(level_a),
                        level(level_b),
                        own_a.clone(),
                        own_b.clone(),
                    ],
                    span,
                ),
                make_syscall(
                    "$__tranif_charge",
                    vec![
                        filled_b,
                        filled_a,
                        ctl,
                        active,
                        level(level_b),
                        level(level_a),
                        own_b,
                        own_a,
                    ],
                    span,
                ),
            )
        } else {
            (
                make_syscall(
                    "$__tranif",
                    vec![own_a.clone(), own_b.clone(), ctl.clone(), active.clone()],
                    span,
                ),
                make_syscall("$__tranif", vec![own_b, own_a, ctl, active], span),
            )
        };
        if emitted_seen.insert(sw.na.clone()) {
            emitted_order.push(sw.na.clone());
        }
        if emitted_seen.insert(sw.nb.clone()) {
            emitted_order.push(sw.nb.clone());
        }
        drivers_by_lhs.entry(sw.na).or_default().push(rhs_a);
        drivers_by_lhs.entry(sw.nb).or_default().push(rhs_b);
    }
    for lhs in emitted_order {
        if let Some(rhss) = drivers_by_lhs.remove(&lhs) {
            for rhs in rhss {
                elab.continuous_assigns
                    .push(ContinuousAssignment::plain_scoped(
                        make_ident_expr(&lhs),
                        rhs,
                        true,
                    ));
            }
        }
    }
}

#[cfg(test)]
mod tran_switch_dsu_tests {
    use super::*;

    #[test]
    fn unconditional_tran_chain_collapses_via_dsu_without_tranif_syscalls() {
        let mut elab = ElaboratedModule::new("top".into());
        let span = Span::dummy();
        let make_wire = |name: &str| crate::elaborate::Signal {
            name: name.to_string().into(),
            width: 1,
            is_signed: false,
            is_real: false,
            is_const: false,
            direction: None,
            value: crate::elaborate::SignalValue::uniform(crate::value::LogicBit::Z, 1, false),
            type_name: None,
        };
        for i in 0..8 {
            let name = format!("n{i}");
            elab.signals.insert(name.clone(), make_wire(&name));
            elab.nets.insert(name);
        }
        elab.continuous_assigns.push(ContinuousAssignment::plain_scoped(
            make_ident_expr("n0"),
            Expression::new(
                ExprKind::Number(Box::new(
                    crate::ast::expr::NumberLiteral::UnbasedUnsized('1'),
                )),
                span,
            ),
            false,
        ));
        for i in 0..7 {
            elab.tran_switches.push(crate::elaborate::TranSwitch {
                a: make_ident_expr(&format!("n{i}")),
                b: make_ident_expr(&format!("n{}", i + 1)),
                ctl: None,
                active_high: true,
                resistive: false,
            });
        }
        resolve_bidirectional_switches(&mut elab);
        assert_eq!(elab.continuous_assigns.len(), 8);
        let has_tranif = elab.continuous_assigns.iter().any(|ca| {
            matches!(&ca.rhs_expr().kind, ExprKind::SystemCall(bx_system_call15) if bx_system_call15.name == "$__tranif")
        });
        assert!(!has_tranif, "pure unconditional tran chain should collapse via DSU");

        // Mixed unconditional + conditional chain preserves `$__tranif` handling.
        let mut mixed = ElaboratedModule::new("top".into());
        for name in ["a", "b", "c", "en"] {
            mixed.signals.insert(name.to_string(), make_wire(name));
            mixed.nets.insert(name.to_string());
        }
        mixed.tran_switches.push(crate::elaborate::TranSwitch {
            a: make_ident_expr("a"),
            b: make_ident_expr("b"),
            ctl: None,
            active_high: true,
            resistive: false,
        });
        mixed.tran_switches.push(crate::elaborate::TranSwitch {
            a: make_ident_expr("b"),
            b: make_ident_expr("c"),
            ctl: Some(make_ident_expr("en")),
            active_high: true,
            resistive: false,
        });
        resolve_bidirectional_switches(&mut mixed);
        let tranif_count = mixed
            .continuous_assigns
            .iter()
            .filter(|ca| {
                matches!(&ca.rhs_expr().kind, ExprKind::SystemCall(bx_system_call16) if bx_system_call16.name == "$__tranif")
            })
            .count();
        assert!(tranif_count >= 2, "conditional island must keep $__tranif");
    }

    /// §28.8: switches between the same two nets are one switch, so
    /// their number does not grow the drivers.
    #[test]
    fn parallel_switches_are_one_switch() {
        for active_high in [true, false] {
            let mut elab = ElaboratedModule::new("top".into());
            for i in 0..8 {
                let (a, b) = if i % 2 == 0 { ("a", "b") } else { ("b", "a") };
                elab.tran_switches.push(crate::elaborate::TranSwitch {
                    a: make_ident_expr(a),
                    b: make_ident_expr(b),
                    ctl: Some(make_ident_expr(&format!("en{i}"))),
                    active_high,
                    resistive: false,
                });
            }
            resolve_bidirectional_switches(&mut elab);
            assert_eq!(elab.continuous_assigns.len(), 2);
            for ca in &elab.continuous_assigns {
                let rhs = format!("{:?}", ca.rhs_expr());
                assert_eq!(rhs.matches("$__tranif").count(), 1, "{rhs}");
                assert_eq!(rhs.matches(if active_high { "BitOr" } else { "BitAnd" }).count(), 7, "{rhs}");
                assert!((0..8).all(|i| rhs.contains(&format!("en{i}"))), "{rhs}");
            }
        }
    }

    /// §28.8: a later switch between the same nets also passes the
    /// drivers that a switch in between brought.
    #[test]
    fn a_repeated_switch_passes_what_came_between() {
        let mut elab = ElaboratedModule::new("top".into());
        elab.continuous_assigns.push(ContinuousAssignment::plain_scoped(
            make_ident_expr("c"),
            make_ident_expr("d"),
            false,
        ));
        for (a, b, en) in [("a", "b", "e1"), ("b", "c", "e2"), ("a", "b", "e3")] {
            elab.tran_switches.push(crate::elaborate::TranSwitch {
                a: make_ident_expr(a),
                b: make_ident_expr(b),
                ctl: Some(make_ident_expr(en)),
                active_high: true,
                resistive: false,
            });
        }
        resolve_bidirectional_switches(&mut elab);
        let a = elab.continuous_assigns.iter().find(|ca| ca.lhs_ident_name().as_deref() == Some("a"));
        let rhs = format!("{:?}", a.unwrap().rhs_expr());
        assert!(["\"d\"", "\"e2\"", "\"e3\""].iter().all(|n| rhs.contains(n)), "{rhs}");
    }
}
