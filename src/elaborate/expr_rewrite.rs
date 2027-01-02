use super::*;
use std::borrow::Cow;

/// Internal key prefix for split parameter member paths. A dotted escaped
/// identifier is a single name and retains its ordinary key in the map.
pub(super) const PARAM_MEMBER_KEY_PREFIX: char = '\0';

fn param_member_replacement<'a>(
    port_map: &'a HashMap<String, Expression>,
    path: impl Iterator<Item = impl AsRef<str>>,
) -> Option<&'a Expression> {
    let mut key = String::from(PARAM_MEMBER_KEY_PREFIX);
    for (i, part) in path.enumerate() {
        if i != 0 {
            key.push('.');
        }
        key.push_str(part.as_ref());
    }
    port_map.get(&key)
}

/// The declared bounds of the net `name` when it is a packed vector whose
/// selects name single bits.
pub(super) fn single_bit_bounds(name: &str, elab: &ElaboratedModule) -> Option<(i64, i64)> {
    let sig = elab
        .signals
        .get(name)
        .filter(|s| !s.is_real && s.width > 0)?;
    if elab.arrays.contains_key(name)
        || elab.arrays_2d.contains_key(name)
        || elab.arrays_nd.contains_key(name)
        || elab
            .packed_signal_elem_widths
            .get(name)
            .is_some_and(|&w| w > 1)
    {
        return None;
    }
    match elab.packed_full_dims.get(name) {
        Some(d) if d.len() == 1 => Some(d[0]),
        Some(_) => None,
        None => Some((i64::from(sig.width) - 1, 0)),
    }
}

/// §23.3.3.3, §11.5.1: the single-bit nets behind an INOUT port connected to a
/// concatenation or a part-select, as `{msb, .., lsb}[left:right]` with the
/// port's own bounds. The body drives bits of the port (`assign p[0] = v`),
/// and a select of a concatenation or of a part-select (`m[3:0][2]`) is not an
/// lvalue, so a select of the port must name the net itself. `None` where a
/// part has no such form; the port keeps its actual.
pub(super) fn inout_concat_bits(
    actual: &Expression,
    formal: &str,
    params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
) -> Option<Expression> {
    fn bit(base: &Expression, label: i64) -> Expression {
        Expression::new(
            ExprKind::Index {
                expr: Box::new(base.clone()),
                index: Box::new(make_i64_literal(label, base.span)),
            },
            base.span,
        )
    }
    fn labels(l: i64, r: i64) -> Box<dyn Iterator<Item = i64>> {
        if l >= r {
            Box::new((r..=l).rev())
        } else {
            Box::new(l..=r)
        }
    }
    // The bounds of `base`, a packed vector whose selects name single bits: a
    // whole net, or one element of a packed or unpacked array.
    fn base_bounds(
        base: &Expression,
        params: &HashMap<String, Value>,
        elab: &ElaboratedModule,
    ) -> Option<(i64, i64)> {
        if let Some(name) = whole_net_ident_name(base) {
            return single_bit_bounds(&name, elab);
        }
        let (mut root, mut indices) = (base, 0usize);
        while let ExprKind::Index { expr, .. } = &root.kind {
            root = expr;
            indices += 1;
        }
        let name = whole_net_ident_name(root)?;
        // §7.4.5: the first indices pick the element of an unpacked array.
        let unpacked = if let Some(&(_, _, width)) = elab.arrays.get(&name) {
            Some((1, width))
        } else if let Some(&(_, _, width)) = elab.arrays_2d.get(&name) {
            Some((2, width))
        } else {
            elab.arrays_nd
                .get(&name)
                .map(|(dims, width)| (dims.len(), *width))
        };
        if let Some((rank, width)) = unpacked {
            let dims = match elab.packed_full_dims.get(&name) {
                Some(dims) => dims.to_vec(),
                None => vec![(i64::from(width) - 1, 0)],
            };
            return match dims.get(indices.checked_sub(rank)?..)? {
                [one] => Some(*one),
                _ => None,
            };
        }
        match actual_raw_packed_dims(base, elab, params)?.as_slice() {
            [one] => Some(*one),
            _ => None,
        }
    }
    fn push(
        e: &Expression,
        params: &HashMap<String, Value>,
        elab: &ElaboratedModule,
        width: u64,
        out: &mut Vec<Expression>,
    ) -> Option<()> {
        let konst = |e: &Expression| {
            const_eval_i64_with_params(e, Some(params))
                .or_else(|| const_eval_i64_with_params(e, Some(&elab.parameters)))
        };
        match &e.kind {
            ExprKind::Paren(inner) => push(inner, params, elab, width, out)?,
            ExprKind::Concatenation(parts) => {
                for p in parts {
                    push(p, params, elab, width, out)?;
                }
            }
            ExprKind::Ident(_) => {
                let name = whole_net_ident_name(e)?;
                let (l, r) = single_bit_bounds(&name, elab)?;
                if elab.signals.get(name.as_str())?.width == 1 {
                    out.push(e.clone());
                } else {
                    out.extend(labels(l, r).map(|i| bit(e, i)));
                }
            }
            ExprKind::Index { expr: base, index } => {
                single_bit_bounds(&whole_net_ident_name(base)?, elab)?;
                konst(index)?;
                out.push(e.clone());
            }
            ExprKind::RangeSelect(bx_range_select) => {
                let (base, kind, left, right) =
                    (&bx_range_select.expr, &bx_range_select.kind, &bx_range_select.left, &bx_range_select.right);
                let (msb, lsb) = base_bounds(base, params, elab)?;
                let (left, right) = (konst(left)?, konst(right)?);
                // §11.5.1: `[base +: width]` and `[base -: width]` select
                // towards the larger and the smaller labels.
                let (lo, hi) = match kind {
                    RangeKind::Constant => (left.min(right), left.max(right)),
                    RangeKind::IndexedUp => (left, left.checked_add(right)?.checked_sub(1)?),
                    RangeKind::IndexedDown => (left.checked_sub(right)?.checked_add(1)?, left),
                };
                // More bits than the port has: no table (and no expansion).
                if lo > hi || hi.abs_diff(lo) >= width {
                    return None;
                }
                let (l, r) = if msb >= lsb { (hi, lo) } else { (lo, hi) };
                out.extend(labels(l, r).map(|i| bit(base, i)));
            }
            _ => return None,
        }
        Some(())
    }
    let mut inner = actual;
    while let ExprKind::Paren(e) = &inner.kind {
        inner = e;
    }
    if !matches!(
        inner.kind,
        ExprKind::Concatenation(_) | ExprKind::RangeSelect(_)
    ) {
        return None;
    }
    let (l, r) = single_bit_bounds(formal, elab)?;
    let width = l.abs_diff(r) + 1;
    let mut bits = Vec::new();
    push(inner, params, elab, width, &mut bits)?;
    if bits.len() as u64 != width {
        return None;
    }
    let span = actual.span;
    Some(Expression::new(
        ExprKind::RangeSelect(Box::new(RangeSelectData {
            expr: Box::new(Expression::new(ExprKind::Concatenation(bits), span)),
            kind: RangeKind::Constant,
            left: Box::new(make_i64_literal(l, span)),
            right: Box::new(make_i64_literal(r, span)),
        })),
        span,
    ))
}

/// §23.3.3.2, §11.4.12: how an INPUT port connected to a concatenation is
/// laid out, as `{parts}[left:right]` with the port's own `bounds`, so that
/// `select_input_concat` can take a select of the port from the part it falls
/// in. Each part of the actual has one entry in `parts`: the range `l:r` of
/// the labels it has in its net, or its width when it is only taken whole;
/// `parts` is empty when every part is a single bit, as in a netlist.
///
/// Substituting the whole actual under a select (`{..}[3]`) copies all its
/// parts for each bit that the body reads, and multiplies them again at each
/// level of hierarchy that the bus goes through.
///
/// `None` where the width of a part is not known here; the port keeps its
/// actual.
pub(super) fn input_concat_parts(
    actual: &Expression,
    (left, right): (i64, i64),
    params: &HashMap<String, Value>,
    elab: &ElaboratedModule,
) -> Option<Expression> {
    let span = actual.span;
    let konst = |e: &Expression| {
        const_eval_i64_with_params(e, Some(params))
            .or_else(|| const_eval_i64_with_params(e, Some(&elab.parameters)))
    };
    // The labels of a part in its net, or the width of one taken whole.
    let layout = |e: &Expression| -> Option<Result<(i64, i64), u32>> {
        match &e.kind {
            ExprKind::Ident(_) => {
                let name = whole_net_ident_name(e)?;
                let sig = elab.signals.get(name.as_str())?;
                if sig.width == 1 {
                    // §11.8.1: a select is unsigned, and so must the net be.
                    return (!sig.is_signed && !sig.is_real).then_some(Err(1));
                }
                single_bit_bounds(&name, elab).map(Ok)
            }
            ExprKind::Index { expr, index } => {
                single_bit_bounds(&whole_net_ident_name(expr)?, elab)?;
                konst(index).map(|_| Err(1))
            }
            ExprKind::RangeSelect(rs) if rs.kind == RangeKind::Constant => {
                let (msb, lsb) = single_bit_bounds(&whole_net_ident_name(&rs.expr)?, elab)?;
                let (l, r) = (konst(&rs.left)?, konst(&rs.right)?);
                (l == r || (l > r) == (msb > lsb)).then_some(Ok((l, r)))
            }
            ExprKind::Number(n) => match &**n {
                crate::ast::expr::NumberLiteral::Integer {
                    size: Some(size),
                    signed: false,
                    ..
                } if *size > 0 => Some(Err(*size)),
                _ => None,
            },
            _ => None,
        }
    };
    let actual_parts = concat_parts(actual)?;
    let layouts: Vec<_> = actual_parts
        .iter()
        .map(|p| layout(p))
        .collect::<Option<_>>()?;
    let width: u64 = layouts
        .iter()
        .map(|p| match p {
            Ok((l, r)) => l.abs_diff(*r) + 1,
            Err(w) => u64::from(*w),
        })
        .sum();
    if width != left.abs_diff(right) + 1 {
        return None;
    }
    let number = |v: i64| make_i64_literal(v, span);
    let parts = match layouts.iter().all(|p| *p == Err(1)) {
        true => Vec::new(),
        false => layouts
            .iter()
            .map(|p| match p {
                Ok((l, r)) => Expression::new(
                    ExprKind::Range(Box::new(number(*l)), Box::new(number(*r))),
                    span,
                ),
                Err(w) => number(i64::from(*w)),
            })
            .collect(),
    };
    Some(Expression::new(
        ExprKind::RangeSelect(Box::new(RangeSelectData {
            expr: Box::new(Expression::new(ExprKind::Concatenation(parts), span)),
            kind: RangeKind::Constant,
            left: Box::new(number(left)),
            right: Box::new(number(right)),
        })),
        span,
    ))
}

/// Key of the `input_concat_parts` table entry for the port `name`.
pub(super) fn port_parts_key(name: &str) -> String {
    format!("{PARAM_MEMBER_KEY_PREFIX}parts{PARAM_MEMBER_KEY_PREFIX}{name}")
}

/// The parts of a concatenation, those of the concatenations in it included:
/// a part that is itself a port has been replaced by its own actual.
fn concat_parts(e: &Expression) -> Option<Vec<&Expression>> {
    fn push<'a>(e: &'a Expression, out: &mut Vec<&'a Expression>) {
        match &e.kind {
            ExprKind::Paren(inner) => push(inner, out),
            ExprKind::Concatenation(parts) => parts.iter().for_each(|p| push(p, out)),
            _ => out.push(e),
        }
    }
    let mut inner = e;
    while let ExprKind::Paren(e) = &inner.kind {
        inner = e;
    }
    if !matches!(inner.kind, ExprKind::Concatenation(_)) {
        return None;
    }
    let mut out = Vec::new();
    push(inner, &mut out);
    Some(out)
}

/// The bits that a constant select of the input port `h` reads, from the
/// layout of `input_concat_parts`: `None` for a select that is not constant,
/// is out of range or splits a part that is only taken whole.
fn select_input_concat(
    h: &HierarchicalIdentifier,
    kind: RangeKind,
    left: &Expression,
    right: &Expression,
    port_map: &HashMap<String, Expression>,
    span: Span,
) -> Option<Expression> {
    if h.root.is_some() || h.path.len() != 1 || h.module_scoped || genvar_hidden(h.bound) {
        return None;
    }
    let name = h.path[0].name.name.as_str();
    let actual = port_map.get(name)?;
    if !matches!(actual.kind, ExprKind::Concatenation(_) | ExprKind::Paren(_)) {
        return None;
    }
    let ExprKind::RangeSelect(entry) = &port_map.get(&port_parts_key(name))?.kind else {
        return None;
    };
    let ExprKind::Concatenation(layout) = &entry.expr.kind else {
        return None;
    };
    if gen_renamed(h.bound, name, |_| true).is_some() {
        return None;
    }
    let konst = |e: &Expression| const_eval_i64_with_params(e, None);
    let (first, last) = select_positions(
        kind,
        (konst(left)?, konst(right)?),
        (konst(&entry.left)?, konst(&entry.right)?),
    )?;
    let actual = concat_parts(actual)?;
    if layout.is_empty() && first == last {
        return actual.get(first).map(|e| (*e).clone());
    }
    // Positions count from the leftmost bit of the port, as the parts do.
    let mut pieces = Vec::new();
    let mut start = 0usize;
    for (i, &part) in actual.iter().enumerate() {
        let labels = match layout.get(i).map(|p| &p.kind) {
            Some(ExprKind::Range(l, r)) => Some((konst(l)?, konst(r)?)),
            _ => None,
        };
        let width = match (labels, layout.get(i)) {
            (Some((l, r)), _) => l.abs_diff(r) as usize + 1,
            (None, Some(w)) => usize::try_from(konst(w)?).ok()?,
            (None, None) => 1,
        };
        let end = start + width - 1;
        if start > last {
            break;
        }
        if end >= first {
            let (from, to) = (first.max(start) - start, last.min(end) - start);
            pieces.push(match labels {
                Some((l, r)) => {
                    let base = match &part.kind {
                        ExprKind::RangeSelect(rs) => &*rs.expr,
                        _ => part,
                    };
                    let label = |at: usize| {
                        let at = at as i64;
                        Box::new(make_i64_literal(if l >= r { l - at } else { l + at }, span))
                    };
                    let expr = Box::new(base.clone());
                    let kind = match from == to {
                        true => ExprKind::Index {
                            expr,
                            index: label(from),
                        },
                        false => ExprKind::RangeSelect(Box::new(RangeSelectData {
                            expr,
                            kind: RangeKind::Constant,
                            left: label(from),
                            right: label(to),
                        })),
                    };
                    Expression::new(kind, span)
                }
                None if from == 0 && to + 1 == width => part.clone(),
                None => return None,
            });
        }
        start = end + 1;
    }
    match pieces.len() {
        0 => None,
        1 => pieces.pop(),
        _ => Some(Expression::new(ExprKind::Concatenation(pieces), span)),
    }
}

/// §11.5.1: the positions, from the leftmost bit, of the first and the last
/// bit that a constant select reads of a vector with the bounds `pl:pr`.
fn select_positions(
    kind: RangeKind,
    (left, right): (i64, i64),
    (pl, pr): (i64, i64),
) -> Option<(usize, usize)> {
    let pos = |label: i64| {
        (pl.min(pr)..=pl.max(pr))
            .contains(&label)
            .then(|| label.abs_diff(pl) as usize)
    };
    // An indexed select runs towards the larger (`+:`) or the smaller (`-:`)
    // labels; its leftmost bit follows the port's direction.
    let (lo, hi) = match kind {
        RangeKind::Constant => (left, right),
        RangeKind::IndexedUp => (left, left.checked_add(right)?.checked_sub(1)?),
        RangeKind::IndexedDown => (left.checked_sub(right)?.checked_add(1)?, left),
    };
    let (left, right) = match kind {
        RangeKind::Constant => (left, right),
        _ if lo > hi => return None,
        _ if pl >= pr => (hi, lo),
        _ => (lo, hi),
    };
    let (first, last) = (pos(left)?, pos(right)?);
    (first <= last).then_some((first, last))
}

/// Key of the `inout_concat_bits` table entry for the port `name`.
pub(super) fn port_bits_key(name: &str) -> String {
    format!("{PARAM_MEMBER_KEY_PREFIX}bits{PARAM_MEMBER_KEY_PREFIX}{name}")
}

/// Key of the value of the instance's parameter `name` (`u1.P`), recorded
/// beside the tables of `inout_concat_bits` for the selects that read it.
pub(super) fn param_value_key(name: &str) -> String {
    format!("{PARAM_MEMBER_KEY_PREFIX}param{PARAM_MEMBER_KEY_PREFIX}{name}")
}

/// `e`, already rewritten, with the parameters it reads replaced by values.
fn with_param_values(e: &Expression, port_map: &HashMap<String, Expression>) -> Expression {
    let sub = |e: &Expression| Box::new(with_param_values(e, port_map));
    let kind = match &e.kind {
        ExprKind::Ident(_) => {
            return whole_net_ident_name(e)
                .and_then(|n| port_map.get(&param_value_key(&n)))
                .unwrap_or(e)
                .clone();
        }
        ExprKind::Paren(inner) => ExprKind::Paren(sub(inner)),
        ExprKind::Unary { op, operand } => ExprKind::Unary {
            op: *op,
            operand: sub(operand),
        },
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: sub(left),
            right: sub(right),
        },
        _ => return e.clone(),
    };
    Expression::new(kind, e.span)
}

/// The nets a constant select of the port `h` (`[left:right]`, `[left +:
/// right]` or `[left -: right]`) names, from the table of
/// `inout_concat_bits`.
fn select_inout_concat_bits(
    h: &HierarchicalIdentifier,
    kind: RangeKind,
    left: &Expression,
    right: &Expression,
    port_map: &HashMap<String, Expression>,
    span: Span,
) -> Option<Expression> {
    if h.root.is_some() || h.path.len() != 1 || genvar_hidden(h.bound) {
        return None;
    }
    let name = h.path[0].name.name.as_str();
    let mut actual = port_map.get(name)?;
    while let ExprKind::Paren(e) = &actual.kind {
        actual = e;
    }
    let part_select = matches!(actual.kind, ExprKind::RangeSelect(_));
    if !(part_select || matches!(actual.kind, ExprKind::Concatenation(_)))
        || gen_renamed(h.bound, name, |_| true).is_some()
    {
        return None;
    }
    let ExprKind::RangeSelect(bx_range_select1) = &port_map.get(&port_bits_key(name))?.kind
    else {
        return None;
    };
    let (expr, pl, pr) = (&bx_range_select1.expr, &bx_range_select1.left, &bx_range_select1.right);
    let ExprKind::Concatenation(bits) = &expr.kind else {
        return None;
    };
    let konst = |e: &Expression| const_eval_i64_with_params(&with_param_values(e, port_map), None);
    let (pl, pr) = (konst(pl)?, konst(pr)?);
    let (first, last) = select_positions(kind, (konst(left)?, konst(right)?), (pl, pr))?;
    Some(match &bits[first..=last] {
        [one] => one.clone(),
        // Bits of one part-select are a part-select of its base.
        [left, .., right]
            if part_select
                && let ExprKind::Index {
                    expr: base,
                    index: l,
                } = &left.kind
                && let ExprKind::Index { index: r, .. } = &right.kind =>
        {
            Expression::new(
                ExprKind::RangeSelect(Box::new(RangeSelectData {
                    expr: base.clone(),
                    kind: RangeKind::Constant,
                    left: l.clone(),
                    right: r.clone(),
                })),
                span,
            )
        }
        many => Expression::new(ExprKind::Concatenation(many.to_vec()), span),
    })
}

/// The nets that a constant select of a port connected to a concatenation
/// names.
fn select_port_concat(
    h: &HierarchicalIdentifier,
    kind: RangeKind,
    left: &Expression,
    right: &Expression,
    port_map: &HashMap<String, Expression>,
    span: Span,
) -> Option<Expression> {
    select_inout_concat_bits(h, kind, left, right, port_map, span)
        .or_else(|| select_input_concat(h, kind, left, right, port_map, span))
}

/// Rewrite `expr` for an instance/generate/port substitution. Ordinararily
/// returns `Cow::Owned` with the rebuilt expression; when the whole subtree is
/// provably unchanged by this substitution it returns `Cow::Borrowed(expr)` so
/// callers reuse the original instead of deep-cloning it (item 4.2: unchanged
/// AST subtrees are not cloned across every instance/generate/port
/// substitution). `Cow::Borrowed(expr)` is ONLY ever returned when the result
/// would equal `&*expr` exactly (same shape, spans, selects and members), which
/// the structural arms establish by returning `Cow::Borrowed` for every child.
pub(super) fn rewrite_expr_impl<'a>(
    expr: &'a Expression,
    prefix: &str,
    port_map: &HashMap<String, Expression>,
    local_names: &std::collections::HashSet<String>,
    interface_map: &HashMap<String, String>,
) -> Cow<'a, Expression> {
    let new_kind = match &expr.kind {
        ExprKind::Ident(bx_ident) => {
            let hier = &**bx_ident;
            if hier.root.is_some() {
                return Cow::Borrowed(expr);
            }
            if hier.path.is_empty() {
                return Cow::Borrowed(expr);
            }
            // §3.12.1: `$unit::x` carries the qualifier as the reserved name
            // `$unit::x`, which only EXISTS in a scope that shadows `x` with a
            // declaration of its own. Where nothing shadows it the $unit
            // variable was injected under its plain name, so drop the
            // qualifier and let the normal port-map / local-name handling
            // below bind (and prefix) it like any other reference.
            // A generate block that declares `x` hides the plain name there:
            // the qualified name is rooted, so no later rewrite strips it and
            // the run time reads the unit's `x`.
            if let Some(bare) = crate::sv_parser::strip_unit_scope_name(&hier.path[0].name.name) {
                // §3.12.1: the unit's one storage, held by the hierarchy root.
                if let Some(e) = unit_storage::qualified(hier, bare, prefix, expr.span, &|s| {
                    rewrite_expr_impl(s, prefix, port_map, local_names, interface_map).into_owned()
                }) {
                    return Cow::Owned(e);
                }
                if gen_rename_declares(bare) {
                    let mut rooted = hier.clone();
                    rooted.root = Some(crate::ast::expr::HierRoot::Root);
                    return Cow::Owned(Expression::new(
                        ExprKind::Ident(Box::new(rooted)),
                        expr.span,
                    ));
                }
                if !local_names.contains(hier.path[0].name.name.as_str()) {
                    let mut new_hier = hier.clone();
                    new_hier.path[0].name.name = bare.to_string();
                    new_hier.cached_signal_id = crate::ast::cache::SignalCache::new(None);
                    new_hier.cached_resolved_name = crate::ast::cache::NameCache::new();
                    let bare_expr = Expression::new(ExprKind::Ident(Box::new(new_hier)), expr.span);
                    return Cow::Owned(
                        rewrite_expr_impl(&bare_expr, prefix, port_map, local_names, interface_map)
                            .into_owned(),
                    );
                }
            }
            let name = &hier.path[0].name.name;
            if let Some(if_prefix) = interface_map
                .get(name)
                .filter(|_| hier.bound != Bound::NO_TARGET)
            {
                if let Some(view) = interface_arrays::view(interface_map, name) {
                    let mut selected = hier.clone();
                    for segment in &mut selected.path {
                        for index in &mut segment.selects {
                            *index = rewrite_expr_impl(
                                index,
                                prefix,
                                port_map,
                                local_names,
                                interface_map,
                            )
                            .into_owned();
                        }
                    }
                    return Cow::Owned(view.rewrite_hier(&selected, expr.span));
                }
                // §25.5.4: a modport EXPRESSION member (`.b(word[7:0])`)
                // stands for an expression over the interface instance's
                // signals — substitute it (registered by
                // `register_modport_expressions`), applying any selects the
                // reference carried on the member.
                if hier.path.len() == 2 && hier.path[0].selects.is_empty() {
                    // §25.5.4: this port's modport binding wins over the
                    // instance-wide key (another modport may reuse the
                    // member name for a different expression).
                    let port_key = format!("{}{}.{}", prefix, name, hier.path[1].name.name);
                    let hit = MODPORT_PORT_EXPR_TLS
                        .with(|m| m.borrow().get(&port_key).cloned())
                        .or_else(|| {
                            let key = format!("{}.{}", if_prefix, hier.path[1].name.name);
                            MODPORT_EXPR_TLS.with(|m| m.borrow().get(&key).cloned())
                        });
                    if let Some(mut e) = hit {
                        for sel in &hier.path[1].selects {
                            e = Expression::new(
                                ExprKind::Index {
                                    expr: Box::new(e),
                                    index: Box::new(
                                        rewrite_expr_impl(
                                            sel,
                                            prefix,
                                            port_map,
                                            local_names,
                                            interface_map,
                                        )
                                        .into_owned(),
                                    ),
                                },
                                expr.span,
                            );
                        }
                        MODPORT_SUBST_FLAG.with(|f| f.set(true));
                        return Cow::Owned(e);
                    }
                }
                let mut new_hier = hier.clone();
                new_hier.path[0].name.name = if_prefix.clone();
                return Cow::Owned(Expression::new(
                    ExprKind::Ident(Box::new(new_hier)),
                    expr.span,
                ));
            }
            // §6.20.2: `Cfg.VLEN` names a MEMBER of a packed-struct
            // parameter, mapped under its dotted spelling. Substitute the
            // member's constant whole; substituting the head alone left the
            // struct's literal with a dangling `.VLEN`.
            if prefix.is_empty()
                && !port_map.is_empty()
                && hier.path.len() >= 2
                && hier.path.iter().all(|s| s.selects.is_empty())
                && let Some(mapped) = param_member_replacement(
                    port_map,
                    hier.path.iter().map(|s| s.name.name.as_str()),
                )
            {
                return Cow::Owned(mapped.clone());
            }
            // §23.9, §27.6: a name bound to a declaration of the generate
            // block being renamed takes the declaration's key. A whole name
            // is a new one, without a source span.
            if let Some(key) = gen_renamed(hier.bound, name, |_| true) {
                let mut h = hier.clone();
                // A path through a nested block's label keeps the head's
                // place, where a diagnostic about the path points.
                let span = match gen_renamed_label(hier.bound) {
                    true => hier.path[0].name.span,
                    false => Span::dummy(),
                };
                h.path[0].name = Identifier { name: key, span };
                h.cached_signal_id = crate::ast::cache::SignalCache::new(None);
                h.cached_resolved_name = crate::ast::cache::NameCache::new();
                if h.path.len() > 1 || !h.path[0].selects.is_empty() {
                    return Cow::Owned(Expression::new(ExprKind::Ident(Box::new(h)), expr.span));
                }
                h.span = Span::dummy();
                return Cow::Owned(Expression::new(ExprKind::Ident(Box::new(h)), Span::dummy()));
            }
            if let Some(mapped) = port_map.get(name).filter(|_| !genvar_hidden(hier.bound)) {
                // §11.13: a free identifier of a design-element `let` body
                // binds in its declaring scope — the caller's shadow-renamed
                // local of the same bare name must NOT substitute it.
                if !hier.module_scoped {
                    // §25.5.4: `p.b` through a modport-typed port whose actual is
                    // an interface instance — a modport EXPRESSION member
                    // substitutes its registered expression (see
                    // `register_modport_expressions`).
                    if hier.path.len() == 2 && hier.path[0].selects.is_empty() {
                        if let Some(inst) = whole_net_ident_name(mapped) {
                            let port_key =
                                format!("{}{}.{}", prefix, name, hier.path[1].name.name);
                            let hit = MODPORT_PORT_EXPR_TLS
                                .with(|m| m.borrow().get(&port_key).cloned())
                                .or_else(|| {
                                    let key =
                                        format!("{}.{}", inst, hier.path[1].name.name);
                                    MODPORT_EXPR_TLS.with(|m| m.borrow().get(&key).cloned())
                                });
                            if let Some(mut e) = hit {
                                for sel in &hier.path[1].selects {
                                    e = Expression::new(
                                        ExprKind::Index {
                                            expr: Box::new(e),
                                            index: Box::new(
                                                rewrite_expr_impl(
                                                    sel,
                                                    prefix,
                                                    port_map,
                                                    local_names,
                                                    interface_map,
                                                )
                                                .into_owned(),
                                            ),
                                        },
                                        expr.span,
                                    );
                                }
                                MODPORT_SUBST_FLAG.with(|f| f.set(true));
                                return Cow::Owned(e);
                            }
                        }
                    }
                    // Preserve any trailing path segments and first-segment selects:
                    // `a.b.c` parsed as one ident with path=[a,b,c] where `a` is the
                    // port-mapped name must become `<mapped>.b.c`, not just
                    // `<mapped>`. Dropping the tail silently mis-resolved black-parrot
                    // coherence-NoC multi-segment port references (the 6th write /
                    // header-length field).
                    let has_tail = hier.path.len() > 1 || !hier.path[0].selects.is_empty();
                    // §23.3.3 (issue #128): the substituted actual's bare name may
                    // ALSO be declared by this child (`.v_node(out_val)` into a
                    // module whose own output port is `out_val`). Pasted un-rooted
                    // into the child's body, the name re-resolves child-first
                    // under the child's scope hint, so the block reads its own
                    // output and the parent feedback path is silently severed.
                    // Root exactly the colliding whole-net substitutions — the
                    // rewritten actual is already the absolute parent name — and
                    // leave every other actual on the plain machinery
                    // (`whole_net_ident_name` is root-tolerant, so port_aliases
                    // and interface path collapsing still see these).
                    // Gate on the mapped LEAF differing from the key's leaf: a
                    // generate-scope RENAME map (`vec` → `gen_arbiter.vec`, and
                    // from a nested scope `g.u` → `g.inner.u`) flows through this
                    // same function, its values are not yet instance-prefixed,
                    // and rooting them freezes the un-prefixed name (every genfor
                    // CA write vanished). A rename keeps the leaf; a genuine
                    // port-actual collision (`v_node` → `out_val`) changes it.
                    // A dotted key is a nested rename only when the mapped name
                    // also keeps its first segment; an escaped port name such as
                    // `\foo.bar ` bound to the parent's `bar` keeps only the leaf.
                    let collides = whole_net_ident_name(mapped).is_some_and(|an| {
                        let leaf = an.rsplit('.').next().unwrap_or(an.as_str());
                        let key_leaf = match name.split_once('.') {
                            Some((head, _)) if an.split('.').next() == Some(head) => {
                                name.rsplit('.').next().unwrap_or(name.as_str())
                            }
                            _ => name.as_str(),
                        };
                        leaf != key_leaf
                            && (local_names.contains(leaf) || port_map.contains_key(leaf))
                            && !an
                                .split_once('.')
                                .is_some_and(|(head, _)| design_package(head))
                    });
                    if !has_tail {
                        let mut m = mapped.clone();
                        if collides {
                            mark_actual_rooted(&mut m, &|_| false);
                        }
                        return Cow::Owned(m);
                    }
                    // Graft only when the mapped target's last segment carries NO
                    // selects of its own: stacking the port reference's select
                    // after a part-select connection (`.p(arr[15:0])` used as
                    // `p[11]`) makes `arr[15:0][11]` read as bit-11-of-a-16-bit-
                    // slice instead of ELEMENT 11 (§11.5.1 keeps element labels).
                    // Selected connections fall through to the Index-node path
                    // below, which the evaluator normalizes correctly.
                    if let ExprKind::Ident(bx_ident1) = mapped.kind.clone() {
                        let mut mhier = *bx_ident1;
                        // Colliding actual under a member/select tail: root the
                        // grafted head too — the appended segments name FIELDS of
                        // the actual's net, so the whole path stays absolute.
                        if collides && mhier.root.is_none() {
                            mhier.root = Some(crate::ast::expr::HierRoot::Root);
                        }
                        // Graft seg0's selects onto the mapped target's last
                        // segment, then append the trailing segments verbatim
                        // (each keeps its own selects).
                        if !hier.path[0].selects.is_empty() {
                            if let Some(last) = mhier.path.last_mut() {
                                // §11.5.1: a constant part-select keeps the
                                // original labels, so indexing THROUGH a ranged
                                // connection selects the same element of the
                                // underlying signal: `p[11]` over `.p(arr[15:0])`
                                // is `arr[11]`. Stacking the selects instead
                                // (`arr[15:0][11]`) read bit 11 of a 16-bit
                                // slice — a one-hot arbiter granted element 0
                                // forever. Drop the redundant range before
                                // grafting an index select.
                                if last.selects.len() == 1
                                    && matches!(last.selects[0].kind, ExprKind::Range(..))
                                    && !hier.path[0]
                                        .selects
                                        .iter()
                                        .any(|s| matches!(s.kind, ExprKind::Range(..)))
                                {
                                    last.selects.clear();
                                } else if last.selects.len() == 1
                                    && hier.path[0].selects.len() == 1
                                    && same_const_range(&last.selects[0], &hier.path[0].selects[0])
                                {
                                    // §11.5.1: an IDENTICAL constant part-select
                                    // over a part-select connection selects the
                                    // very same bits, so it is a no-op. Stacking
                                    // it built `net[7:0][7:0]`, which resolves to
                                    // nothing — with a part-select actual at TWO
                                    // nested levels a `.*`-bound interface output
                                    // stopped aliasing the port net and every
                                    // reader below read z instead of the driven
                                    // value. One level was fine (a single select);
                                    // it took two to stack. Drop the redundant
                                    // repeat and keep a single select.
                                    last.selects.clear();
                                }
                                last.selects.extend(hier.path[0].selects.iter().cloned());
                            }
                        }
                        for seg in &hier.path[1..] {
                            mhier.path.push(seg.clone());
                        }
                        // The grafted path is this reference, not the mapped
                        // target: give it the reference's span. With the
                        // target's, every `p.<member>` of a renamed local shared
                        // one span, and a cache keyed by it answered `p.b.size()`
                        // with `p.a`'s queue (§6.21).
                        mhier.span = hier.span;
                        return Cow::Owned(Expression::new(
                            ExprKind::Ident(Box::new(mhier)),
                            expr.span,
                        ));
                    }
                    // Non-ident mapped target (e.g. an Index/part-select/concat
                    // connection): rebuild the reference over the mapped
                    // expression. Every segment's SELECTS must be preserved as
                    // Index nodes — dropping them turned `p[11]` through a
                    // `.p(arr[15:0])` connection into plain `arr[15:0]`, which
                    // reads ELEMENT 0 instead of element 11 (a one-hot arbiter
                    // granted bank 0 forever).
                    // §23.3.3.3: a single-bit select of an INOUT port whose
                    // actual is a concatenation must name the net behind that
                    // bit, not a select of the concatenation (which is not an
                    // lvalue).
                    if let [sel] = hier.path[0].selects.as_slice()
                        && hier.path.len() == 1
                    {
                        let sel = rewrite_expr_impl(sel, prefix, port_map, local_names, interface_map);
                        let (l, r) = match &sel.kind {
                            ExprKind::Range(l, r) => (&**l, &**r),
                            _ => (&*sel, &*sel),
                        };
                        if let Some(e) =
                            select_port_concat(hier, RangeKind::Constant, l, r, port_map, expr.span)
                        {
                            return Cow::Owned(e);
                        }
                    }
                    let mut acc = mapped.clone();
                    for sel in &hier.path[0].selects {
                        acc = Expression::new(
                            ExprKind::Index {
                                expr: Box::new(acc),
                                index: Box::new(
                                    rewrite_expr_impl(
                                        sel,
                                        prefix,
                                        port_map,
                                        local_names,
                                        interface_map,
                                    )
                                    .into_owned(),
                                ),
                            },
                            expr.span,
                        );
                    }
                    for seg in &hier.path[1..] {
                        acc = Expression::new(
                            ExprKind::MemberAccess(Box::new(MemberAccessData {
                                scoped: seg.scoped,
                                expr: Box::new(acc),
                                member: seg.name.clone(),
                            })),
                            expr.span,
                        );
                        for sel in &seg.selects {
                            acc = Expression::new(
                                ExprKind::Index {
                                    expr: Box::new(acc),
                                    index: Box::new(
                                        rewrite_expr_impl(
                                            sel,
                                            prefix,
                                            port_map,
                                            local_names,
                                            interface_map,
                                        )
                                        .into_owned(),
                                    ),
                                },
                                expr.span,
                            );
                        }
                    }
                    return Cow::Owned(acc);
                }
            }
            if local_names.contains(name) {
                let mut new_hier = hier.clone();
                new_hier.path[0].name.name = cat2(&prefix, &name);
                ExprKind::Ident(Box::new(new_hier))
            } else if let Some(e) = unit_storage::bare(hier, prefix, expr.span, &|s| {
                rewrite_expr_impl(s, prefix, port_map, local_names, interface_map).into_owned()
            }) {
                // §3.12.1: a compilation-unit variable or net is declared
                // once, in the hierarchy root.
                return Cow::Owned(e);
            } else if let Some(key) = upward_subroutine_key(hier, prefix) {
                let mut new_hier = hier.clone();
                new_hier.path[0].name.name = key;
                new_hier.cached_signal_id = crate::ast::cache::SignalCache::new(None);
                new_hier.cached_resolved_name = crate::ast::cache::NameCache::new();
                ExprKind::Ident(Box::new(new_hier))
            } else {
                // A hierarchy qualifier does not change the scope in which
                // its subscripts are evaluated (including genvar constants).
                let mut path = upward_scope_rewrite(hier, prefix)
                    .unwrap_or_else(|| expr.kind.clone());
                if let ExprKind::Ident(h) = &mut path {
                    for segment in &mut h.path {
                        for index in &mut segment.selects {
                            if let Cow::Owned(value) = rewrite_expr_impl(
                                index, prefix, port_map, local_names, interface_map,
                            ) {
                                *index = value;
                            }
                        }
                    }
                }
                path
            }
        }
        ExprKind::Unary { op, operand } => {
            match rewrite_expr_impl(operand, prefix, port_map, local_names, interface_map) {
                Cow::Borrowed(_) => return Cow::Borrowed(expr),
                Cow::Owned(o) => ExprKind::Unary {
                    op: *op,
                    operand: Box::new(o),
                },
            }
        }
        ExprKind::Binary { op, left, right } => {
            let l = rewrite_expr_impl(left, prefix, port_map, local_names, interface_map);
            let r = rewrite_expr_impl(right, prefix, port_map, local_names, interface_map);
            if matches!(&l, Cow::Borrowed(_)) && matches!(&r, Cow::Borrowed(_)) {
                return Cow::Borrowed(expr);
            }
            ExprKind::Binary {
                op: *op,
                left: Box::new(l.into_owned()),
                right: Box::new(r.into_owned()),
            }
        }
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => {
            let c = rewrite_expr_impl(condition, prefix, port_map, local_names, interface_map);
            let t = rewrite_expr_impl(then_expr, prefix, port_map, local_names, interface_map);
            let e = rewrite_expr_impl(else_expr, prefix, port_map, local_names, interface_map);
            if matches!(&c, Cow::Borrowed(_))
                && matches!(&t, Cow::Borrowed(_))
                && matches!(&e, Cow::Borrowed(_))
            {
                return Cow::Borrowed(expr);
            }
            ExprKind::Conditional {
                condition: Box::new(c.into_owned()),
                then_expr: Box::new(t.into_owned()),
                else_expr: Box::new(e.into_owned()),
            }
        }
        ExprKind::Concatenation(parts) => {
            let parts: Vec<Cow<'_, Expression>> = parts
                .iter()
                .map(|p| rewrite_expr_impl(p, prefix, port_map, local_names, interface_map))
                .collect();
            if parts.iter().all(|c| matches!(c, Cow::Borrowed(_))) {
                return Cow::Borrowed(expr);
            }
            ExprKind::Concatenation(parts.into_iter().map(|c| c.into_owned()).collect())
        }
        // §11.4.13: the tested operand and the set members are references
        // like any other — `bus.addr inside {[LO:HI]}` over an interface
        // port kept the port name and read x, so the test was always false.
        ExprKind::Inside(bx_inside) => {
            let (e, ranges) = (&bx_inside.expr, &bx_inside.ranges);
            let in_expr = rewrite_expr_impl(e, prefix, port_map, local_names, interface_map);
            let ranges: Vec<Cow<'_, Expression>> = ranges
                .iter()
                .map(|r| rewrite_expr_impl(r, prefix, port_map, local_names, interface_map))
                .collect();
            if matches!(in_expr, Cow::Borrowed(_))
                && ranges.iter().all(|c| matches!(c, Cow::Borrowed(_)))
            {
                return Cow::Borrowed(expr);
            }
            ExprKind::Inside(Box::new(InsideData {
                expr: Box::new(in_expr.into_owned()),
                ranges: ranges.into_iter().map(|c| c.into_owned()).collect(),
            }))
        }
        ExprKind::Range(lo, hi) => {
            let l = rewrite_expr_impl(lo, prefix, port_map, local_names, interface_map);
            let h = rewrite_expr_impl(hi, prefix, port_map, local_names, interface_map);
            if matches!(&l, Cow::Borrowed(_)) && matches!(&h, Cow::Borrowed(_)) {
                return Cow::Borrowed(expr);
            }
            ExprKind::Range(Box::new(l.into_owned()), Box::new(h.into_owned()))
        }
        ExprKind::Replication(bx_replication) => {
            let (count, exprs) = (&bx_replication.count, &bx_replication.exprs);
            let count_c = rewrite_expr_impl(count, prefix, port_map, local_names, interface_map);
            let exprs: Vec<Cow<'_, Expression>> = exprs
                .iter()
                .map(|e| rewrite_expr_impl(e, prefix, port_map, local_names, interface_map))
                .collect();
            if matches!(count_c, Cow::Borrowed(_))
                && exprs.iter().all(|c| matches!(c, Cow::Borrowed(_)))
            {
                return Cow::Borrowed(expr);
            }
            ExprKind::Replication(Box::new(ReplicationData {
                count: Box::new(count_c.into_owned()),
                exprs: exprs.into_iter().map(|c| c.into_owned()).collect(),
            }))
        }
        ExprKind::Index { expr: base, index } => {
            if let Some(view) = interface_arrays::bare_view(interface_map, base) {
                let index = rewrite_expr_impl(index, prefix, port_map, local_names, interface_map);
                return Cow::Owned(view.element(index.into_owned(), expr.span));
            }
            let ni = rewrite_expr_impl(index, prefix, port_map, local_names, interface_map);
            // §23.3.3.3: a bit-select of an INOUT port whose actual is a
            // concatenation must name the net behind that bit, not a select of
            // the concatenation (which is not an lvalue), and one of an input
            // port reads that bit. Looked up before `base` is rewritten, which
            // copies the whole actual.
            if let ExprKind::Ident(h) = &base.kind
                && h.path.len() == 1
                && h.path[0].selects.is_empty()
                && let Some(e) =
                    select_port_concat(h, RangeKind::Constant, &ni, &ni, port_map, expr.span)
            {
                return Cow::Owned(e);
            }
            MODPORT_SUBST_FLAG.with(|f| f.set(false));
            let nb = rewrite_expr_impl(base, prefix, port_map, local_names, interface_map);
            let from_modport = MODPORT_SUBST_FLAG.with(|f| f.replace(false));
            // §11.5.1: a bit-select of a CONSTANT part-select (`word[7:0][k]`,
            // which is what a modport-expression member `.b(word[7:0])`
            // rewrites `p.b[k]` into) addresses bit `min(l,r) + k` of the
            // base — fold it so the select stays a plain, assignable
            // bit-select instead of an index over a part-select value.
            if from_modport
                && let ExprKind::RangeSelect(rs) = &nb.kind
                && matches!(
                    &**rs,
                    RangeSelectData {
                        kind: RangeKind::Constant,
                        ..
                    }
                )
            {
                let lit = |e: &Expression| match &e.kind {
                    ExprKind::Number(bx_number)
                        if matches!(&**bx_number, NumberLiteral::Integer { .. }) =>
                    {
                        let NumberLiteral::Integer { value, .. } = &**bx_number else {
                            unreachable!()
                        };
                        value.parse::<i64>().ok()
                    }
                    _ => None,
                };
                if let (Some(l), Some(r)) = (lit(&rs.left), lit(&rs.right)) {
                    let lo = l.min(r);
                    let idx = match lit(ni.as_ref()) {
                        Some(k) => make_i64_literal(lo + k, ni.span),
                        None => Expression::new(
                            ExprKind::Binary {
                                op: BinaryOp::Add,
                                left: Box::new(make_i64_literal(lo, ni.span)),
                                right: Box::new(ni.clone().into_owned()),
                            },
                            ni.span,
                        ),
                    };
                    return Cow::Owned(Expression::new(
                        ExprKind::Index {
                            expr: Box::new(rs.expr.as_ref().clone()),
                            index: Box::new(idx),
                        },
                        expr.span,
                    ));
                }
            }
            ExprKind::Index {
                expr: Box::new(nb.into_owned()),
                index: Box::new(ni.into_owned()),
            }
        }
        ExprKind::RangeSelect(bx_range_select2) => {
            let (base, kind, left, right) = (&bx_range_select2.expr, &bx_range_select2.kind, &bx_range_select2.left, &bx_range_select2.right);
            if *kind == RangeKind::Constant
                && let Some(view) = interface_arrays::bare_view(interface_map, base)
            {
                let left = rewrite_expr_impl(left, prefix, port_map, local_names, interface_map);
                let right = rewrite_expr_impl(right, prefix, port_map, local_names, interface_map);
                return Cow::Owned(view.range(left.into_owned(), right.into_owned(), expr.span));
            }
            let nl = rewrite_expr_impl(left, prefix, port_map, local_names, interface_map);
            let nr = rewrite_expr_impl(right, prefix, port_map, local_names, interface_map);
            // §23.3.3.3: a constant select of an INOUT port whose actual is a
            // concatenation must name the nets behind those bits, not a select
            // of the concatenation (which is not an lvalue).
            if let ExprKind::Ident(h) = &base.kind
                && h.path.len() == 1
                && h.path[0].selects.is_empty()
                && let Some(e) = select_port_concat(h, *kind, &nl, &nr, port_map, expr.span)
            {
                return Cow::Owned(e);
            }
            let nb = rewrite_expr_impl(base, prefix, port_map, local_names, interface_map);
            // §11.5.1: substituting a part-select actual THROUGH another
            // part-select connection stacks the two selects. When the inner
            // one denotes the SAME constant range the repeat is a no-op, and
            // stacking it built `net[7:0][7:0]`, which resolves to nothing:
            // with a part-select actual at TWO nested levels a `.*`-bound
            // interface output stopped aliasing the port net and every reader
            // below read z instead of the driven value. ONE level was fine —
            // it takes two to stack. Differently-bounded ranges are left
            // alone; they genuinely re-select.
            if let ExprKind::RangeSelect(bx_range_select3) = &nb.kind {
                let (ik, il, ir) = (&bx_range_select3.kind, &bx_range_select3.left, &bx_range_select3.right);
                if ik == kind
                    && same_const_expr(il, nl.as_ref())
                    && same_const_expr(ir, nr.as_ref())
                {
                    return nb;
                }
            }
            ExprKind::RangeSelect(Box::new(RangeSelectData {
                expr: Box::new(nb.into_owned()),
                kind: *kind,
                left: Box::new(nl.into_owned()),
                right: Box::new(nr.into_owned()),
            }))
        }
        ExprKind::Specialization(bx_specialization) => {
            let (base, type_args_text) = (&bx_specialization.base, &bx_specialization.type_args_text);
            ExprKind::Specialization(Box::new(SpecializationData {
                base: Box::new(module_class_scope::specialized_receiver(
                    base,
                    prefix,
                    port_map,
                    local_names,
                    interface_map,
                )),
                type_args_text: module_class_scope::spec_args_text(
                    type_args_text,
                    prefix,
                    port_map,
                    local_names,
                ),
            }))
        }
        ExprKind::MemberAccess(bx_member_access) => {
            let (base, member) = (&bx_member_access.expr, &bx_member_access.member);
            // §6.20.2: `Cfg.VLEN` as member access on a packed-struct
            // parameter — the member is mapped under its dotted spelling
            // (see the Ident arm); take it whole.
            if prefix.is_empty()
                && !port_map.is_empty()
                && let ExprKind::Ident(bx_ident2) = &base.kind
                && (&**bx_ident2).root.is_none()
                && (&**bx_ident2).path.iter().all(|s| s.selects.is_empty())
                && let Some(mapped) = param_member_replacement(
                    port_map,
                    (&**bx_ident2)
                        .path
                        .iter()
                        .map(|s| s.name.name.as_str())
                        .chain(std::iter::once(member.name.as_str())),
                )
            {
                let _h = &**bx_ident2;
                return Cow::Owned(mapped.clone());
            }
            // §25.5.4: the port name as written, before the base rewrites
            // to the bound interface instance — the port binding for a
            // same-named modport expression member is keyed by it.
            let orig_base_name = match &base.kind {
                ExprKind::Ident(h) if h.path.len() == 1 && h.path[0].selects.is_empty() => {
                    Some(h.path[0].name.name.clone())
                }
                _ => None,
            };
            let rewritten_base =
                rewrite_expr_impl(base, prefix, port_map, local_names, interface_map);
            // §8.15: `super.m` names the parent's `m` and nothing else, also when
            // the parent declares none (`super.pre_randomize()`, §18.6.2). As one
            // path it was looked up as a call through `this`.
            let on_super = matches!(&base.kind, ExprKind::Ident(h)
                if h.root.is_none() && h.path.len() == 1 && h.path[0].name.name == "super");
            // `flatten_pkg_member_refs`: only a package-headed `P::m` folds.
            let keep = on_super
                || gen_in_class()
                || PKG_FLATTEN_ONLY.with(|s| {
                    s.borrow().as_ref().is_some_and(|pkgs| {
                        !matches!(&rewritten_base.kind, ExprKind::Ident(h)
                            if h.root.is_none()
                                && h.path.len() == 1
                                && h.path[0].selects.is_empty()
                                && pkgs.contains(&h.path[0].name.name))
                    })
                });
            if keep {
                return Cow::Owned(Expression::new(
                    ExprKind::MemberAccess(Box::new(MemberAccessData {
                        scoped: bx_member_access.scoped,
                        expr: Box::new(rewritten_base.into_owned()),
                        member: member.clone(),
                    })),
                    expr.span,
                ));
            }
            match &rewritten_base.kind {
                // §25.5.4 / §23.8: fold `base.member` into the dotted
                // identifier path, doing the modport-member substitution or
                // upward-scope rewrite the head needs.
                ExprKind::Ident(b2) => {
                    let mut hier = (**b2).clone();
                    // §25.5.4: `p.b` where `p` rewrote to an interface
                    // instance and `b` is a modport EXPRESSION member —
                    // substitute the registered expression.
                    if hier.path.len() == 1 && hier.path[0].selects.is_empty() {
                        // This port's modport binding wins over the
                        // instance-wide key (another modport may reuse the
                        // member name for a different expression).
                        let hit = orig_base_name
                            .as_ref()
                            .and_then(|port| {
                                let port_key = format!("{}{}.{}", prefix, port, member.name);
                                MODPORT_PORT_EXPR_TLS
                                    .with(|m| m.borrow().get(&port_key).cloned())
                            })
                            .or_else(|| {
                                let key =
                                    format!("{}.{}", hier.path[0].name.name, member.name);
                                MODPORT_EXPR_TLS.with(|m| m.borrow().get(&key).cloned())
                            });
                        if let Some(e) = hit {
                            MODPORT_SUBST_FLAG.with(|f| f.set(true));
                            return Cow::Owned(e);
                        }
                    }
                    hier.path.push(HierPathSegment {
                        scoped: bx_member_access.scoped,
                        name: member.clone(),
                        selects: Vec::new(),
                    });
                    // §23.8: `node1.req1` parses as a member access on the
                    // bare `node1`; folded into one path, its head may name
                    // an enclosing scope (see `upward_scope_rewrite`). A
                    // head the body declares was prefixed above and is
                    // skipped there.
                    match upward_scope_rewrite(&hier, prefix) {
                        Some(upward) => upward,
                        None => ExprKind::Ident(Box::new(hier)),
                    }
                }
                _ => ExprKind::MemberAccess(Box::new(MemberAccessData {
                    scoped: bx_member_access.scoped,
                    expr: Box::new(rewritten_base.into_owned()),
                    member: member.clone(),
                })),
            }
        }
        ExprKind::Paren(inner) => {
            match rewrite_expr_impl(inner, prefix, port_map, local_names, interface_map) {
                Cow::Borrowed(_) => return Cow::Borrowed(expr),
                Cow::Owned(o) => ExprKind::Paren(Box::new(o)),
            }
        }
        ExprKind::Call(bx_call) => {
            let (func, args) = (&bx_call.func, &bx_call.args);
            let func_c = rewrite_expr_impl(func, prefix, port_map, local_names, interface_map);
            let args: Vec<Cow<'_, Expression>> = args
                .iter()
                .map(|a| rewrite_expr_impl(a, prefix, port_map, local_names, interface_map))
                .collect();
            if matches!(func_c, Cow::Borrowed(_))
                && args.iter().all(|c| matches!(c, Cow::Borrowed(_)))
            {
                return Cow::Borrowed(expr);
            }
            ExprKind::Call(Box::new(CallData {
                func: Box::new(func_c.into_owned()),
                args: args.into_iter().map(|c| c.into_owned()).collect(),
            }))
        }
        ExprKind::SystemCall(bx_system_call) => {
            let (name, args) = (&bx_system_call.name, &bx_system_call.args);
            // `$bits(T)` / `$left(T)` / … on a bound type parameter fold here,
            // before the ident could be prefixed into a nonexistent signal.
            if let Some(v) = query_of_bound_type_param(name, args) {
                return Cow::Owned(make_i64_literal(v, expr.span));
            }
            let mut args: Vec<Cow<'_, Expression>> = args
                .iter()
                .map(|a| rewrite_expr_impl(a, prefix, port_map, local_names, interface_map))
                .collect();
            if name == "$__xz_named_cast"
                && args.len() == 2
                && let Some(scoped) =
                    bound_type_param_cast_target(&bx_system_call.args[0], &args[0], prefix)
            {
                args[0] = Cow::Owned(scoped);
            }
            if args.iter().all(|c| matches!(c, Cow::Borrowed(_))) {
                return Cow::Borrowed(expr);
            }
            ExprKind::SystemCall(Box::new(SystemCallData {
                name: name.clone(),
                args: args.into_iter().map(|c| c.into_owned()).collect(),
            }))
        }
        // LRM §16.5 SVA property body — substitute formal-arg
        // references in both the clock signal and the body. Without
        // this, a checker like
        //   `assert property (@(posedge clk) in_a |=> in_b);`
        // would keep references to formal `in_a`/`in_b` after the
        // port-substitution pass, causing the sva site to read
        // non-existent signals.
        ExprKind::SvaClocked(bx_sva_clocked) => {
            let (events, body) = (&bx_sva_clocked.events, &bx_sva_clocked.body);
            let events = events
                .iter()
                // §16.8, §17.2: an event formal stands for the terms of the
                // event expression bound to it.
                .flat_map(|event| {
                    super::stmt_rewrite::bound_event_terms(EventExpr {
                        expr: rewrite_expr_impl(
                            &event.expr,
                            prefix,
                            port_map,
                            local_names,
                            interface_map,
                        )
                        .into_owned(),
                        edge: event.edge,
                        iff: event.iff.as_ref().map(|g| {
                            rewrite_expr_impl(g, prefix, port_map, local_names, interface_map)
                                .into_owned()
                        }),
                        span: event.span,
                    })
                })
                .collect();
            ExprKind::SvaClocked(Box::new(SvaClockedData {
                events,
                body: Box::new(
                    rewrite_expr_impl(body, prefix, port_map, local_names, interface_map)
                        .into_owned(),
                ),
            }))
        }
        // §10.9.2: an assignment pattern is an EXPRESSION, and its items name
        // parameters and signals of the module it was written in. Falling
        // through to `other.clone()` left every one of them unprefixed, so once
        // the instance was inlined they resolved to nothing in the parent scope
        // and read 0:
        //
        //     module ch #(parameter real P = 3.5) (output S o);
        //       assign o = '{P, 1.0};        // o.a read 0, not 3.5
        //
        // A plain `assign direct = P;` in the same module was always correct,
        // which is what made this look like a struct bug rather than a
        // port-rewriting one. Member NAMES in `Named` items are field
        // identifiers, not references, so only the value side is rewritten; a
        // `Keyed` item's key IS an expression (associative-array index) and is.
        ExprKind::AssignmentPattern(items) => ExprKind::AssignmentPattern(
            items
                .iter()
                .map(|it| {
                    use crate::ast::expr::AssignmentPatternItem as Api;
                    let rw = |e: &Expression| {
                        rewrite_expr_impl(e, prefix, port_map, local_names, interface_map)
                            .into_owned()
                    };
                    match it {
                        Api::Ordered(e) => {
                            let mut rewritten = rw(e);
                            // §10.9.2: substituting a genvar/port or folding a
                            // type query must not admit a nonliteral count to
                            // literal-only structure expansion. Parentheses
                            // retain its value for the existing handling.
                            if let ExprKind::Replication(bx_replication1) = &e.kind
                                && !matches!(
                                    &bx_replication1.count.kind,
                                    ExprKind::Number(__ni)
                                        if matches!(&**__ni, NumberLiteral::Integer { .. })
                                )
                                && let ExprKind::Replication(bx_replication2) = &mut rewritten.kind
                                && matches!(
                                    &bx_replication2.count.kind,
                                    ExprKind::Number(__ni)
                                        if matches!(&**__ni, NumberLiteral::Integer { .. })
                                )
                            {
                                let count = &bx_replication1.count;
                                let new_count = &mut bx_replication2.count;
                                **new_count =
                                    Expression::new(ExprKind::Paren(new_count.clone()), count.span);
                            }
                            Api::Ordered(rewritten)
                        }
                        Api::Named(n, e) => {
                            let mut n = n.clone();
                            let typedef = |k| {
                                matches!(
                                    k,
                                    crate::ast::binding::DeclKind::Typedef
                                        | crate::ast::binding::DeclKind::Class
                                )
                            };
                            if let Some(key) = gen_renamed(n.bound, n.type_key_name(), typedef) {
                                n.type_key = Some(key.into_boxed_str());
                            }
                            if !prefix.is_empty() {
                                let lookup = n.type_key_name();
                                if !lookup.contains("::")
                                    && (local_names.contains(lookup)
                                        || TYPE_BIND_TYPES_TLS.with(|c| {
                                            c.borrow()
                                                .as_ref()
                                                .is_some_and(|m| m.contains_key(lookup))
                                        }))
                                {
                                    n.type_key = Some(format!("{prefix}{lookup}").into_boxed_str());
                                }
                            }
                            Api::Named(n, rw(e))
                        }
                        Api::Typed(t, e) => Api::Typed(
                            rewrite_typed_pattern_type(
                                t,
                                prefix,
                                port_map,
                                local_names,
                                interface_map,
                            ),
                            rw(e),
                        ),
                        Api::Default(e) => Api::Default(rw(e)),
                        Api::Keyed(k, e) => Api::Keyed(rw(k), rw(e)),
                    }
                })
                .collect(),
        ),
        // `$bits(logic [W-1:0])`: the type's bounds name this instance's
        // parameters like any other expression. Left bare, they resolved
        // against the root module's (or none, under the multi-top wrapper).
        ExprKind::TypeLiteral(dt) => {
            ExprKind::TypeLiteral(Box::new(module_class_scope::data_type(
                &rewrite_data_type_scoped(dt, prefix, port_map, local_names, interface_map),
                prefix,
                port_map,
            )))
        }
        ExprKind::TypedPattern { ty, pattern } => {
            // Always rebuild: `rewrite_typed_pattern_type` may replace the
            // type even when the pattern is unchanged, so the node cannot be
            // borrowed solely from the pattern's result.
            ExprKind::TypedPattern {
                ty: Box::new(rewrite_typed_pattern_type(
                    ty,
                    prefix,
                    port_map,
                    local_names,
                    interface_map,
                )),
                pattern: Box::new(
                    rewrite_expr_impl(pattern, prefix, port_map, local_names, interface_map)
                        .into_owned(),
                ),
            }
        }
        // A named class-parameter value `#(.W(N))`: `N` is scoped like any
        // positional value.
        ExprKind::NamedArg(bx_named_arg) => {
            let (name, inner) = (&bx_named_arg.name, &bx_named_arg.expr);
            match inner {
                None => return Cow::Borrowed(expr),
                Some(x) => match rewrite_expr_impl(x, prefix, port_map, local_names, interface_map)
                {
                    Cow::Borrowed(_) => return Cow::Borrowed(expr),
                    Cow::Owned(o) => ExprKind::NamedArg(Box::new(NamedArgData {
                        name: name.clone(),
                        expr: Some(Box::new(o)),
                    })),
                },
            }
        }
        // §7.12 / §18.7 / §18.12: an array method's `with (expr)` clause and
        // a `randomize(...) with { ... }` call name the instance's own objects
        // like any other operand, so they take the instance prefix (see
        // `rescope_expr`). Cloning them verbatim left their operands as bare
        // leaf names: in a child instance `std::randomize(arr) with {...}`
        // solved the top module's same-named `arr`, or no array at all, and
        // the constraints and `arr.sum() with (...)` read the wrong storage.
        ExprKind::WithClause { .. } => {
            return Cow::Owned(rescope_expr(
                expr,
                prefix,
                port_map,
                local_names,
                interface_map,
            ));
        }
        ExprKind::RandomizeWith(bx_randomize_with) => {
            let (call, constraints) = (&bx_randomize_with.call, &bx_randomize_with.constraints);
            ExprKind::RandomizeWith(Box::new(RandomizeWithData {
                call: Box::new(rescope_expr(
                    call,
                    prefix,
                    port_map,
                    local_names,
                    interface_map,
                )),
                constraints: constraints
                    .iter()
                    .map(|c| {
                        rewrite_constraint_item(c, prefix, port_map, local_names, interface_map)
                    })
                    .collect(),
            }))
        }
        // §11.3.6: an assignment used as an expression (`i = i + 1` as a
        // `for` step, `(a += 1)`) names its target and operand like the
        // assignment statement does. Cloned verbatim, a renamed block local
        // (§6.21) used as a loop variable kept its old name in the step,
        // which wrote another variable, and the loop never ended.
        ExprKind::AssignExpr { lvalue, rvalue } => ExprKind::AssignExpr {
            lvalue: Box::new(rewrite_expr(
                lvalue,
                prefix,
                port_map,
                local_names,
                interface_map,
            )),
            rvalue: Box::new(rewrite_expr(
                rvalue,
                prefix,
                port_map,
                local_names,
                interface_map,
            )),
        },
        // §12.6: `expr matches pattern` names the instance's objects too.
        ExprKind::Matches { expr: e, pattern } => ExprKind::Matches {
            expr: Box::new(
                rewrite_expr_impl(e, prefix, port_map, local_names, interface_map).into_owned(),
            ),
            pattern: Box::new(rewrite_pattern(
                pattern,
                prefix,
                port_map,
                local_names,
                interface_map,
            )),
        },
        // §11.4.14: a streaming concatenation's operands (and slice size)
        // name variables like any operand. Cloned verbatim, a renamed block
        // local (§6.21) inside `{<<{a}}` kept its old name.
        ExprKind::StreamOp(bx_stream_op) => {
            let (left_to_right, slice_size, exprs) =
                (&bx_stream_op.left_to_right, &bx_stream_op.slice_size, &bx_stream_op.exprs);
            ExprKind::StreamOp(Box::new(StreamOpData {
                left_to_right: *left_to_right,
                slice_size: slice_size.as_ref().map(|e| {
                    Box::new(rewrite_expr(
                        e,
                        prefix,
                        port_map,
                        local_names,
                        interface_map,
                    ))
                }),
                exprs: exprs
                    .iter()
                    .map(|e| rewrite_expr(e, prefix, port_map, local_names, interface_map))
                    .collect(),
            }))
        }
        // §8.12: so does the object a shallow copy (`new a`) copies.
        ExprKind::ShallowCopy { source } => ExprKind::ShallowCopy {
            source: Box::new(rewrite_expr(
                source,
                prefix,
                port_map,
                local_names,
                interface_map,
            )),
        },
        // §11.9: and a tagged union expression's member value.
        ExprKind::Tagged(tagged) => ExprKind::Tagged(Box::new(TaggedData {
            tag: tagged.tag.clone(),
            inner: tagged.inner.as_ref().map(|e| {
                Box::new(rewrite_expr(
                    e,
                    prefix,
                    port_map,
                    local_names,
                    interface_map,
                ))
            }),
        })),
        other => other.clone(),
    };
    Cow::Owned(Expression::new(new_kind, expr.span))
}

/// Instance rewrite of an operand of a `with` clause or an inline-constraint
/// block that keeps the expression's SHAPE: only identifiers are renamed (by
/// `rewrite_expr_impl`), and every other node is rebuilt around its rewritten
/// children. The generic rewrite flattens `a.m` into the dotted identifier
/// `a.m`; the randomize call (`std::randomize`, `obj.randomize`), the
/// constraint solver (`arr.size()`, `arr.sum()`) and the `with` evaluation
/// recognize these constructs by their member-access form.
fn rescope_expr(
    e: &Expression,
    prefix: &str,
    port_map: &HashMap<String, Expression>,
    local_names: &std::collections::HashSet<String>,
    interface_map: &HashMap<String, String>,
) -> Expression {
    let rx = |x: &Expression| rescope_expr(x, prefix, port_map, local_names, interface_map);
    let bx = |x: &Expression| Box::new(rx(x));
    let kind = match &e.kind {
        ExprKind::Ident(bx_ident3) => {
            let h = &**bx_ident3;
            let mut h = h.clone();
            // The selects held on the path name instance objects too; a
            // port-mapped head is substituted whole below instead, which
            // rewrites its selects itself.
            let mapped = h.root.is_none()
                && h.path
                    .first()
                    .is_some_and(|s| port_map.contains_key(&s.name.name));
            if !mapped {
                for seg in &mut h.path {
                    for sel in &mut seg.selects {
                        *sel = rx(sel);
                    }
                }
            }
            // §18.7.1 `local::name` binds in the scope of the randomize()
            // call: the instance's own object when the instance declares it.
            if h.root.as_deref() == Some(LOCAL_SCOPE_ROOT) {
                if let Some(seg) = h.path.first_mut() {
                    if local_names.contains(seg.name.name.as_str()) {
                        seg.name.name = cat2(prefix, &seg.name.name);
                    }
                }
                return Expression::new(ExprKind::Ident(Box::new(h)), e.span);
            }
            let renamed = Expression::new(ExprKind::Ident(Box::new(h)), e.span);
            return rewrite_expr_impl(&renamed, prefix, port_map, local_names, interface_map)
                .into_owned();
        }
        ExprKind::MemberAccess(bx_member_access1) => {
            let (base, member) = (&bx_member_access1.expr, &bx_member_access1.member);
            ExprKind::MemberAccess(Box::new(MemberAccessData {
                scoped: bx_member_access1.scoped,
                expr: bx(base),
                member: member.clone(),
            }))
        }
        ExprKind::WithClause { expr: base, filter } => {
            // The iterator (`item`, or the method's single identifier
            // argument) is a declaration bound by the clause: it is left as
            // written and shadows a same-named instance object in the filter.
            let iter_arg = match &base.kind {
                ExprKind::Call(bx_call1) => {
                    let args = &bx_call1.args;
                    match args.as_slice() {
                        [a] => match &a.kind {
                            ExprKind::Ident(bx_ident4)
                                if (&**bx_ident4).root.is_none()
                                    && (&**bx_ident4).path.len() == 1
                                    && (&**bx_ident4).path[0].selects.is_empty() =>
                            {
                                let h = &**bx_ident4;
                                Some(h.path[0].name.name.clone())
                            }
                            _ => None,
                        },
                        _ => None,
                    }
                }
                _ => None,
            };
            let base_out = match (&base.kind, &iter_arg) {
                (ExprKind::Call(cd), Some(_)) => Expression::new(
                    ExprKind::Call(Box::new(CallData {
                        func: bx(cd.func.as_ref()),
                        args: cd.args.clone(),
                    })),
                    base.span,
                ),
                _ => rx(base),
            };
            let iter = iter_arg.unwrap_or_else(|| "item".to_string());
            let filter_out = with_shadowed(&[iter.as_str()], port_map, local_names, |pm, ln| {
                rescope_expr(filter, prefix, pm, ln, interface_map)
            });
            ExprKind::WithClause {
                expr: Box::new(base_out),
                filter: Box::new(filter_out),
            }
        }
        ExprKind::Call(bx_call2) => {
            let (func, args) = (&bx_call2.func, &bx_call2.args);
            ExprKind::Call(Box::new(CallData {
                func: bx(func),
                args: args.iter().map(rx).collect(),
            }))
        }
        ExprKind::Unary { op, operand } => ExprKind::Unary {
            op: *op,
            operand: bx(operand),
        },
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: bx(left),
            right: bx(right),
        },
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => ExprKind::Conditional {
            condition: bx(condition),
            then_expr: bx(then_expr),
            else_expr: bx(else_expr),
        },
        ExprKind::Concatenation(parts) => ExprKind::Concatenation(parts.iter().map(rx).collect()),
        ExprKind::Replication(bx_replication3) => {
            let (count, exprs) = (&bx_replication3.count, &bx_replication3.exprs);
            ExprKind::Replication(Box::new(ReplicationData {
                count: bx(count),
                exprs: exprs.iter().map(rx).collect(),
            }))
        }
        ExprKind::Inside(bx_inside1) => {
            let (x, ranges) = (&bx_inside1.expr, &bx_inside1.ranges);
            ExprKind::Inside(Box::new(InsideData {
                expr: bx(x),
                ranges: ranges.iter().map(rx).collect(),
            }))
        }
        ExprKind::Range(lo, hi) => ExprKind::Range(bx(lo), bx(hi)),
        // §23.3.3.5: select in the formal's index space before rebuilding
        // a method receiver. Rewriting the base alone creates a whole-array
        // slice, then applies the formal label to the actual slice.
        ExprKind::Index { expr: x, index } => {
            if let Some(view) = interface_arrays::bare_view(interface_map, x) {
                return view.element(rx(index), e.span);
            }
            ExprKind::Index {
                expr: bx(x),
                index: bx(index),
            }
        }
        ExprKind::RangeSelect(bx_range_select4) => {
            let (x, kind, left, right) = (&bx_range_select4.expr, &bx_range_select4.kind, &bx_range_select4.left, &bx_range_select4.right);
            if *kind == RangeKind::Constant
                && let Some(view) = interface_arrays::bare_view(interface_map, x)
            {
                return view.range(rx(left), rx(right), e.span);
            }
            ExprKind::RangeSelect(Box::new(RangeSelectData {
                expr: bx(x),
                kind: *kind,
                left: bx(left),
                right: bx(right),
            }))
        }
        ExprKind::Paren(x) => ExprKind::Paren(bx(x)),
        ExprKind::SystemCall(bx_system_call2)
            if query_of_bound_type_param(&bx_system_call2.name, &bx_system_call2.args).is_none() =>
        {
            let (name, args) = (&bx_system_call2.name, &bx_system_call2.args);
            ExprKind::SystemCall(Box::new(SystemCallData {
                name: name.clone(),
                args: args.iter().map(rx).collect(),
            }))
        }
        _ => {
            return rewrite_expr_impl(e, prefix, port_map, local_names, interface_map).into_owned();
        }
    };
    Expression::new(kind, e.span)
}

/// Run `f` with `bound` names removed from the instance's local names and
/// port map: names a construct binds itself (a `with` iterator, a constraint
/// `foreach` loop variable) shadow the instance's same-named objects. The
/// sets are only cloned when a bound name actually collides.
pub(super) fn with_shadowed<R>(
    bound: &[&str],
    port_map: &HashMap<String, Expression>,
    local_names: &std::collections::HashSet<String>,
    f: impl FnOnce(&HashMap<String, Expression>, &std::collections::HashSet<String>) -> R,
) -> R {
    // §13.3: the formals are not scopes either (`upward_scope_rewrite`).
    let _stmt_locals = push_stmt_locals(bound.iter().map(|b| (*b).to_string()).collect());
    let ln = without_declared(local_names, bound.iter().copied());
    let pm = if bound.iter().any(|b| port_map.contains_key(*b)) {
        let mut m = port_map.clone();
        for b in bound {
            m.remove(*b);
        }
        Some(m)
    } else {
        None
    };
    f(
        pm.as_ref().unwrap_or(port_map),
        ln.as_ref().unwrap_or(local_names),
    )
}

/// Rewrite one inline-constraint item (§18.5) of a `randomize() with` for the
/// instance: every operand takes the instance prefix, and a `foreach` loop
/// variable shadows a same-named instance object inside its body.
pub(super) fn rewrite_constraint_item(
    c: &ConstraintItem,
    prefix: &str,
    port_map: &HashMap<String, Expression>,
    local_names: &std::collections::HashSet<String>,
    interface_map: &HashMap<String, String>,
) -> ConstraintItem {
    let rx = |e: &Expression| rescope_expr(e, prefix, port_map, local_names, interface_map);
    let ri = |i: &ConstraintItem| {
        Box::new(rewrite_constraint_item(
            i,
            prefix,
            port_map,
            local_names,
            interface_map,
        ))
    };
    match c {
        ConstraintItem::Expr(e) => ConstraintItem::Expr(rx(e)),
        ConstraintItem::Inside {
            expr,
            range,
            is_dist,
            dist_weights,
            span,
        } => ConstraintItem::Inside {
            expr: rx(expr),
            range: range
                .iter()
                .map(|r| match r {
                    ConstraintRange::Value(v) => ConstraintRange::Value(rx(v)),
                    ConstraintRange::Range { lo, hi } => ConstraintRange::Range {
                        lo: rx(lo),
                        hi: rx(hi),
                    },
                })
                .collect(),
            is_dist: *is_dist,
            dist_weights: dist_weights
                .iter()
                .map(|w| {
                    w.as_ref().map(|w| match w {
                        DistWeight::Each(e) => DistWeight::Each(rx(e)),
                        DistWeight::Total(e) => DistWeight::Total(rx(e)),
                        DistWeight::Default(e) => DistWeight::Default(rx(e)),
                    })
                })
                .collect(),
            span: *span,
        },
        ConstraintItem::Implication {
            condition,
            constraint,
            span,
        } => ConstraintItem::Implication {
            condition: rx(condition),
            constraint: ri(constraint),
            span: *span,
        },
        ConstraintItem::IfElse {
            condition,
            then_item,
            else_item,
            span,
        } => ConstraintItem::IfElse {
            condition: rx(condition),
            then_item: ri(then_item),
            else_item: else_item.as_ref().map(|e| ri(e)),
            span: *span,
        },
        ConstraintItem::Foreach {
            array,
            vars,
            item,
            span,
        } => {
            let bound: Vec<&str> = vars.iter().flatten().map(|v| v.name.as_str()).collect();
            let body = with_shadowed(&bound, port_map, local_names, |pm, ln| {
                rewrite_constraint_item(item, prefix, pm, ln, interface_map)
            });
            ConstraintItem::Foreach {
                array: rx(array),
                vars: vars.clone(),
                item: Box::new(body),
                span: *span,
            }
        }
        ConstraintItem::Solve {
            before,
            after,
            before_paths,
            after_paths,
            span,
        } => {
            // §18.5.10: the operands name random variables — for a
            // `std::randomize` call, the instance's own objects.
            let rid = |id: &Identifier| {
                let mut id = id.clone();
                if local_names.contains(id.name.as_str()) && !port_map.contains_key(&id.name) {
                    id.name = cat2(prefix, &id.name);
                }
                id
            };
            ConstraintItem::Solve {
                before: before.iter().map(rid).collect(),
                after: after.iter().map(rid).collect(),
                before_paths: before_paths.iter().map(rx).collect(),
                after_paths: after_paths.iter().map(rx).collect(),
                span: *span,
            }
        }
        ConstraintItem::Soft(inner) => ConstraintItem::Soft(ri(inner)),
        ConstraintItem::Block(items) => ConstraintItem::Block(
            items
                .iter()
                .map(|i| rewrite_constraint_item(i, prefix, port_map, local_names, interface_map))
                .collect(),
        ),
        ConstraintItem::Unique { exprs, span } => ConstraintItem::Unique {
            exprs: exprs.iter().map(rx).collect(),
            span: *span,
        },
        ConstraintItem::DisableSoft { expr, span } => ConstraintItem::DisableSoft {
            expr: rx(expr),
            span: *span,
        },
    }
}

/// Rewrite the constant-expression leaves of a §12.6 pattern for an instance.
/// Tag names and `.v` binding names are not signals and are left alone.
pub(super) fn rewrite_pattern(
    p: &crate::ast::stmt::Pattern,
    prefix: &str,
    port_map: &HashMap<String, Expression>,
    local_names: &std::collections::HashSet<String>,
    interface_map: &HashMap<String, String>,
) -> crate::ast::stmt::Pattern {
    use crate::ast::stmt::Pattern as P;
    match p {
        P::Wildcard => P::Wildcard,
        P::Binding(id) => P::Binding(id.clone()),
        P::Tagged { tag, inner } => P::Tagged {
            tag: tag.clone(),
            inner: inner.as_ref().map(|i| {
                Box::new(rewrite_pattern(
                    i,
                    prefix,
                    port_map,
                    local_names,
                    interface_map,
                ))
            }),
        },
        P::Expr(e) => P::Expr(rewrite_expr(
            e,
            prefix,
            port_map,
            local_names,
            interface_map,
        )),
        P::Struct(ms) => P::Struct(
            ms.iter()
                .map(|(n, sp)| {
                    (
                        n.clone(),
                        rewrite_pattern(sp, prefix, port_map, local_names, interface_map),
                    )
                })
                .collect(),
        ),
    }
}
