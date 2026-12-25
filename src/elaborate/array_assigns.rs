use super::*;

/// §10.6.2: a WHOLE-ARRAY continuous assignment between two UNPACKED arrays
/// (`assign dst = src;`). An unpacked array has no single backing signal — its
/// ELEMENTS are the signals — so this was pushed as one scalar assignment that
/// matched no target and silently did nothing: `dst` stayed x for the entire
/// run and never responded to a change in `src`. The per-element spelling
/// (`assign dst[i] = src[i];`) always worked, so expand into that.
///
/// Returns true when it consumed the assignment. Only the plain
/// `<ident> = <ident>` shape between two same-sized unpacked arrays is
/// expanded; anything else keeps its existing path.
/// The per-element assignments a whole-array continuous assign expands to, or
/// None when this is not that shape. Pure so both the eager and the streaming
/// pending-drain can share it.
pub fn whole_array_assign_parts(
    lhs: &Expression,
    rhs: &Expression,
    delay: u64,
    arrays: &HashMap<String, (i64, i64, u32)>,
) -> Option<Vec<ContinuousAssignment>> {
    whole_array_assign_parts_dir(lhs, rhs, delay, arrays, None, None)
}

/// `whole_array_assign_parts`, knowing each array's declared dimensions:
/// `descending` names the 1-D arrays declared `[hi:lo]`, and `decl_dims`
/// gives the declared `(left, right)` of every unpacked dimension. An
/// assignment pattern's first item goes to the LEFT bound (§10.9, §7.4.6).
pub fn whole_array_assign_parts_dir(
    lhs: &Expression,
    rhs: &Expression,
    delay: u64,
    arrays: &HashMap<String, (i64, i64, u32)>,
    descending: Option<&HashSet<String>>,
    decl_dims: Option<&crate::shared_names::SharedSliceMap<(i64, i64)>>,
) -> Option<Vec<ContinuousAssignment>> {
    whole_array_assign_parts_dir_with_params(lhs, rhs, delay, arrays, descending, decl_dims, None)
}

/// §10.9.1: pattern keys and replication counts use the design's parameter
/// bindings even when expansion happens after loading a compiled artifact.
pub fn whole_array_assign_parts_dir_with_params(
    lhs: &Expression,
    rhs: &Expression,
    delay: u64,
    arrays: &HashMap<String, (i64, i64, u32)>,
    descending: Option<&HashSet<String>>,
    decl_dims: Option<&crate::shared_names::SharedSliceMap<(i64, i64)>>,
    params: Option<&HashMap<String, Value>>,
) -> Option<Vec<ContinuousAssignment>> {
    let pattern = peel_unpacked_typed_pattern(rhs);
    if let ExprKind::AssignmentPattern(_) = &pattern.kind {
        return pattern_array_assign_parts(
            lhs, pattern, delay, arrays, descending, decl_dims, params, None, None, None,
        );
    }
    let (ExprKind::Ident(lh), ExprKind::Ident(rh)) = (&lhs.kind, &rhs.kind) else {
        return None;
    };
    // A hierarchical side (`ifc.arr`, `u.arr`) is registered under its
    // dotted name.
    let dotted = |h: &HierarchicalIdentifier| {
        h.path.iter().all(|s| s.selects.is_empty()).then(|| {
            h.path
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join(".")
        })
    };
    let ln = &dotted(lh)?;
    let rn = &dotted(rh)?;
    let &(llo, lhi, _) = arrays.get(ln)?;
    let &(rlo, rhi, _) = arrays.get(rn)?;
    // Same element COUNT is what matters; the index ranges may differ.
    if lhi < llo || rhi < rlo || (lhi - llo) != (rhi - rlo) {
        return None;
    }
    let n = lhi - llo;
    if n > 4096 {
        return None; // pathological; leave it alone
    }
    // §7.6: elements pair up left to right, whatever each range's direction.
    let desc = |nm: &str| descending.is_some_and(|d| d.contains(nm));
    let (ld, rd) = (desc(ln), desc(rn));
    Some(
        (0..=n)
            .map(|k| {
                ContinuousAssignment::with_delay(
                    index_expr(lhs.clone(), if ld { lhi - k } else { llo + k }),
                    index_expr(rhs.clone(), if rd { rhi - k } else { rlo + k }),
                    delay,
                )
            })
            .collect(),
    )
}

/// §7.4.6 (§7.4.5 in 1800-2023), §7.6, §10.3: a continuous assignment of a
/// SLICE of a one-dimensional unpacked array, or to one: `assign cw =
/// w[58 +: 6];`, `assign a[0 +: 6] = b;`, `assign d[2:7] = w[i -: 6];`.
/// Like a whole array, a slice has no signal of its own, so the assignment
/// drove nothing (aionhw/xezim#867). It becomes one assignment per element,
/// the elements paired left to right. A target slice needs constant bounds
/// (§10.3.1); a source slice may have a variable base, which becomes the
/// element index `base + k`, so each element assignment follows the base.
pub fn slice_array_assign_parts(
    lhs: &Expression,
    rhs: &Expression,
    delay: u64,
    arrays: &HashMap<String, (i64, i64, u32)>,
    descending: Option<&HashSet<String>>,
    decl_dims: Option<&crate::shared_names::SharedSliceMap<(i64, i64)>>,
    params: &HashMap<String, Value>,
) -> Option<Vec<ContinuousAssignment>> {
    if !matches!(lhs.kind, ExprKind::RangeSelect(_))
        && !matches!(rhs.kind, ExprKind::RangeSelect(_))
    {
        return None;
    }
    let lhs_elems = slice_side_elems(lhs, arrays, descending, decl_dims, params, true)?;
    let rhs_elems = slice_side_elems(rhs, arrays, descending, decl_dims, params, false)?;
    if lhs_elems.len() != rhs_elems.len() || lhs_elems.is_empty() || lhs_elems.len() > 4096 {
        return None;
    }
    Some(
        lhs_elems
            .into_iter()
            .zip(rhs_elems)
            .map(|(l, r)| ContinuousAssignment::with_delay(l, r, delay))
            .collect(),
    )
}

/// The array tables [`concat_array_assign_parts`] reads.
pub struct UnpackedArrayTables<'a> {
    pub arrays: &'a HashMap<String, (i64, i64, u32)>,
    pub arrays_2d: &'a HashMap<String, ((i64, i64), (i64, i64), u32)>,
    pub arrays_nd: &'a HashMap<String, (Vec<(i64, i64)>, u32)>,
    pub descending: &'a HashSet<String>,
    pub decl_dims: &'a crate::shared_names::SharedSliceMap<(i64, i64)>,
    pub params: &'a HashMap<String, Value>,
    typedef_types: &'a HashMap<String, DataType>,
    /// Whether a name is a dynamic array, a queue or an associative array.
    pub other_array: &'a dyn Fn(&str) -> bool,
}

impl ElaboratedModule {
    /// `f` with this module's [`UnpackedArrayTables`].
    pub fn with_unpacked_array_tables<R>(
        &self,
        f: impl FnOnce(&UnpackedArrayTables<'_>) -> R,
    ) -> R {
        let other = |n: &str| {
            self.dynamic_arrays.contains(n)
                || self.queue_vars.contains(n)
                || self.associative_arrays.contains_key(n)
        };
        f(&UnpackedArrayTables {
            arrays: &self.arrays,
            arrays_2d: &self.arrays_2d,
            arrays_nd: &self.arrays_nd,
            descending: &self.descending_arrays,
            decl_dims: &self.unpacked_decl_dims,
            params: &self.parameters,
            typedef_types: &self.typedef_types,
            other_array: &other,
        })
    }
}

/// §10.3, §10.10: a continuous assignment of an unpacked array concatenation
/// to a whole one-dimensional fixed unpacked array, `assign a = {x, w, m[i],
/// s[0 +: 2]};`. Like a whole array, the concatenation has no signal of its
/// own, so the assignment drove nothing. It becomes one assignment per
/// element, the items' elements paired left to right with the target's: a
/// whole one-dimensional array or a slice of one contributes each of its
/// elements, a row `m[i]` of a two-dimensional array each element of that
/// row (§7.4.4), and any other item one element. `None` for any other shape,
/// or when the counts differ.
pub fn concat_array_assign_parts(
    lhs: &Expression,
    rhs: &Expression,
    delay: u64,
    t: &UnpackedArrayTables<'_>,
) -> Option<Vec<ContinuousAssignment>> {
    let ExprKind::Concatenation(items) = &rhs.kind else {
        return None;
    };
    let ExprKind::Ident(lh) = &lhs.kind else {
        return None;
    };
    let whole_name = |h: &HierarchicalIdentifier| {
        h.path.iter().all(|s| s.selects.is_empty()).then(|| {
            h.path
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join(".")
        })
    };
    let names_array = |n: &str| {
        t.arrays.contains_key(n)
            || t.arrays_2d.contains_key(n)
            || t.arrays_nd.contains_key(n)
            || (t.other_array)(n)
    };
    let lname = whole_name(lh)?;
    if (t.other_array)(&lname) {
        return None;
    }
    let side = |e: &Expression, target: bool| {
        slice_side_elems(
            e,
            t.arrays,
            Some(t.descending),
            Some(t.decl_dims),
            t.params,
            target,
        )
    };
    let lhs_elems = side(lhs, true)?;
    let mut rhs_elems: Vec<Expression> = Vec::with_capacity(lhs_elems.len());
    for item in items {
        match &item.kind {
            ExprKind::Ident(bx_ident) => { let h = &**bx_ident; match whole_name(h) {
                Some(n) if names_array(&n) => rhs_elems.extend(side(item, false)?),
                Some(_) => rhs_elems.push(item.clone()),
                None => return None,
            } },
            ExprKind::RangeSelect(bx_range_select) => { let base = &bx_range_select.expr; match &base.kind {
                ExprKind::Ident(bx_ident1) if whole_name(&**bx_ident1).is_some_and(|n| names_array(&n)) => { let _h = &**bx_ident1;
                    rhs_elems.extend(side(item, false)?)
                }
                // A part-select of a packed vector is one element.
                ExprKind::Ident(bx_ident2) if whole_name(&**bx_ident2).is_some() => { let _h = &**bx_ident2; rhs_elems.push(item.clone()) },
                _ => return None,
            } },
            ExprKind::Index { .. } => {
                // The selects down to the array (`m[i][j]` has two).
                let mut base = item;
                let mut selects = 0;
                while let ExprKind::Index { expr, .. } = &base.kind {
                    selects += 1;
                    base = expr;
                }
                let ExprKind::Ident(h) = &base.kind else {
                    return None;
                };
                let n = whole_name(h)?;
                if selects > 1 {
                    // An element of a two-dimensional array, or a select
                    // of an element: one element. A sub-array of a deeper
                    // array is not spread here.
                    if t.arrays_nd.contains_key(&n) {
                        return None;
                    }
                    rhs_elems.push(item.clone());
                } else if let Some(&(_, inner, _)) = t.arrays_2d.get(&n) {
                    let (l, r) = match t.decl_dims.get(&n) {
                        Some(d) if d.len() == 2 => d[1],
                        _ => inner,
                    };
                    let idx: Vec<i64> = if l >= r {
                        (r..=l).rev().collect()
                    } else {
                        (l..=r).collect()
                    };
                    rhs_elems.extend(idx.into_iter().map(|j| index_expr(item.clone(), j)));
                } else if t.arrays_nd.contains_key(&n) {
                    return None;
                } else {
                    rhs_elems.push(item.clone());
                }
            }
            // §10.10.1: a typed unpacked-array assignment pattern
            // (`AI3'{5, 6, 7}`) contributes its element values in order, as
            // an array operand's elements do, instead of being treated as
            // one scalar value (#1875). The item's own type fixes how many
            // elements it contributes.
            ExprKind::TypedPattern { ty, .. } => {
                let n = super::instance_arrays::ai_typedef_unpacked_dims(ty, t.params)
                    .and_then(|dims| {
                        dims.iter().try_fold(1usize, |n, &(l, r)| {
                            let len = usize::try_from(l.abs_diff(r)).ok()?.checked_add(1)?;
                            n.checked_mul(len)
                        })
                    })?;
                if n > lhs_elems.len().saturating_sub(rhs_elems.len()) || n > 4096 {
                    return None;
                }
                let elem_type = concat_pattern_element_type(ty, t);
                let pat = peel_unpacked_typed_pattern(item);
                let ExprKind::AssignmentPattern(its) = &pat.kind else {
                    return None;
                };
                let mut elems: Vec<&Expression> = Vec::with_capacity(n);
                let mut default: Option<&Expression> = None;
                for it in its {
                    match it {
                        crate::ast::expr::AssignmentPatternItem::Ordered(e) => elems.push(e),
                        crate::ast::expr::AssignmentPatternItem::Default(e) => default = Some(e),
                        _ => return None,
                    }
                }
                if elems.len() > n {
                    return None;
                }
                for i in 0..n {
                    let value = elems.get(i).copied().or(default)?;
                    let span = value.span;
                    // The operand converts each expression to its own element
                    // type before the concatenation assigns it to the target.
                    let target = Expression::new(
                        ExprKind::TypeLiteral(Box::new(elem_type.clone())),
                        span,
                    );
                    rhs_elems.push(Expression::new(
                        ExprKind::SystemCall(Box::new(SystemCallData {
                            name: "$__xz_type_cast".to_string(),
                            args: vec![target, value.clone()],
                        })),
                        span,
                    ));
                }
            }
            ExprKind::AssignmentPattern(_) => return None,
            ExprKind::MemberAccess(_bx_member_access) => return None,
            // §10.10.3: nested braces are a self-determined concatenation
            // evaluated as one element, just like other scalar expressions.
            _ => rhs_elems.push(item.clone()),
        }
    }
    if rhs_elems.len() != lhs_elems.len() || lhs_elems.is_empty() || lhs_elems.len() > 4096 {
        return None;
    }
    Some(
        lhs_elems
            .into_iter()
            .zip(rhs_elems)
            .map(|(l, r)| ContinuousAssignment::with_delay(l, r, delay))
            .collect(),
    )
}

/// The unpacked dimensions belong to the pattern operand. Keep any packed
/// dimensions that were added by an alias of its element type.
fn concat_pattern_element_type(
    ty: &DataType,
    tables: &UnpackedArrayTables<'_>,
) -> DataType {
    let base = resolve_typedef_chain(ty, tables.typedef_types);
    let width = super::packed_type_width_const(ty, tables.params, None, tables.typedef_types);
    let base_width =
        super::packed_type_width_const(base, tables.params, None, tables.typedef_types);
    let signed = is_type_signed_resolved(ty, tables.typedef_types);
    if width == 0
        || base_width == 0
        || (width == base_width && signed == is_type_signed_resolved(base, tables.typedef_types))
    {
        return base.clone();
    }
    vector_type(width, signed, is_type_two_state_resolved(ty, tables.typedef_types))
}

/// `logic [width-1:0]`, or its signed or 2-state form.
pub(super) fn vector_type(width: u32, signed: bool, two_state: bool) -> DataType {
    let kind = if two_state { IntegerVectorType::Bit } else { IntegerVectorType::Logic };
    let span = Span::dummy();
    DataType::IntegerVector {
        kind,
        signing: signed.then_some(Signing::Signed),
        dimensions: vec![PackedDimension::Range {
            left: Box::new(make_udp_int_expr(i64::from(width - 1))),
            right: Box::new(make_udp_int_expr(0)),
            span,
        }],
        span,
    }
}

/// The element expressions of one side of `slice_array_assign_parts`, left
/// to right: a whole 1-D unpacked array, or a slice of one. `target` asks for
/// constant bounds.
fn slice_side_elems(
    e: &Expression,
    arrays: &HashMap<String, (i64, i64, u32)>,
    descending: Option<&HashSet<String>>,
    decl_dims: Option<&crate::shared_names::SharedSliceMap<(i64, i64)>>,
    params: &HashMap<String, Value>,
    target: bool,
) -> Option<Vec<Expression>> {
    let name_of = |h: &HierarchicalIdentifier| {
        h.path.iter().all(|s| s.selects.is_empty()).then(|| {
            h.path
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join(".")
        })
    };
    // The declared (left, right) of the array's one dimension.
    let bounds = |name: &str| -> Option<(i64, i64)> {
        let &(lo, hi, _) = arrays.get(name)?;
        if hi < lo {
            return None;
        }
        Some(match decl_dims.and_then(|d| d.get(name)) {
            Some(d) if d.len() == 1 => d[0],
            Some(_) => return None,
            None if descending.is_some_and(|d| d.contains(name)) => (hi, lo),
            None => (lo, hi),
        })
    };
    let konst = |x: &Expression| -> Option<i64> {
        if eval_const_expr_val(x, params).has_xz() {
            return None;
        }
        const_eval_i64_with_params(x, Some(params))
    };
    match &e.kind {
        ExprKind::Ident(bx_ident3) => { let h = &**bx_ident3;
            let name = name_of(h)?;
            let (left, right) = bounds(&name)?;
            let idx: Vec<i64> = if left >= right {
                (right..=left).rev().collect()
            } else {
                (left..=right).collect()
            };
            Some(idx.into_iter().map(|i| index_expr(e.clone(), i)).collect())
        }
        ExprKind::RangeSelect(bx_range_select1) => {let (base, kind, sl, sr) = (&bx_range_select1.expr, &bx_range_select1.kind, &bx_range_select1.left, &bx_range_select1.right);
            let ExprKind::Ident(h) = &base.kind else {
                return None;
            };
            let name = name_of(h)?;
            let (left, right) = bounds(&name)?;
            let desc = left >= right;
            let (lo_d, hi_d) = (left.min(right), left.max(right));
            match kind {
                RangeKind::Constant => {
                    let (l, r) = (konst(sl)?, konst(sr)?);
                    if l.min(r) < lo_d || l.max(r) > hi_d {
                        return None;
                    }
                    let idx: Vec<i64> = if l >= r {
                        (r..=l).rev().collect()
                    } else {
                        (l..=r).collect()
                    };
                    Some(
                        idx.into_iter()
                            .map(|i| index_expr((**base).clone(), i))
                            .collect(),
                    )
                }
                RangeKind::IndexedUp | RangeKind::IndexedDown => {
                    let w = konst(sr)?;
                    if w <= 0 || w > 4096 {
                        return None;
                    }
                    let up = matches!(kind, RangeKind::IndexedUp);
                    // The offset from the base of the k-th element, left to
                    // right: `[b +: w]` covers b .. b+w-1 and `[b -: w]`
                    // covers b-w+1 .. b, read in the array's direction.
                    let offset = |k: i64| -> i64 {
                        match (up, desc) {
                            (true, true) => w - 1 - k,
                            (true, false) => k,
                            (false, true) => -k,
                            (false, false) => k - (w - 1),
                        }
                    };
                    match konst(sl) {
                        Some(b) => {
                            let idx: Vec<i64> = (0..w).map(|k| b + offset(k)).collect();
                            if idx.iter().any(|&i| i < lo_d || i > hi_d) {
                                return None;
                            }
                            Some(
                                idx.into_iter()
                                    .map(|i| index_expr((**base).clone(), i))
                                    .collect(),
                            )
                        }
                        // §10.3.1: a continuous assignment's target has
                        // constant selects.
                        None if target => None,
                        None => Some(
                            (0..w)
                                .map(|k| {
                                    let off = offset(k);
                                    let index = if off == 0 {
                                        (**sl).clone()
                                    } else {
                                        Expression::new(
                                            ExprKind::Binary {
                                                op: if off > 0 {
                                                    BinaryOp::Add
                                                } else {
                                                    BinaryOp::Sub
                                                },
                                                left: sl.clone(),
                                                right: Box::new(make_udp_int_expr(off.abs())),
                                            },
                                            sl.span,
                                        )
                                    };
                                    Expression::new(
                                        ExprKind::Index {
                                            expr: base.clone(),
                                            index: Box::new(index),
                                        },
                                        e.span,
                                    )
                                })
                                .collect(),
                        ),
                    }
                }
            }
        }
        _ => None,
    }
}

/// §7.6: `assign dst = src[row];` drives a 1-D unpacked array from one row of
/// a 2-D unpacked array with the same inner count, element by element. Like
/// the 1-D form, it has no single target signal to assign.
#[allow(clippy::too_many_arguments)]
pub fn whole_array_row_assign_parts(
    lhs: &Expression,
    rhs: &Expression,
    delay: u64,
    arrays: &HashMap<String, (i64, i64, u32)>,
    arrays_2d: &HashMap<String, ((i64, i64), (i64, i64), u32)>,
    params: &HashMap<String, Value>,
    descending: Option<&HashSet<String>>,
    decl_dims: Option<&crate::shared_names::SharedSliceMap<(i64, i64)>>,
) -> Option<Vec<ContinuousAssignment>> {
    let (ExprKind::Ident(lh), ExprKind::Index { expr, index }) = (&lhs.kind, &rhs.kind) else {
        return None;
    };
    let ExprKind::Ident(rh) = &expr.kind else {
        return None;
    };
    let ([l], [r]) = (lh.path.as_slice(), rh.path.as_slice()) else {
        return None;
    };
    if !l.selects.is_empty() || !r.selects.is_empty() {
        return None;
    }
    let (ln, rn) = (&l.name.name, &r.name.name);
    let &(llo, lhi, _) = arrays.get(ln)?;
    let &((olo, ohi), (ilo, ihi), _) = arrays_2d.get(rn)?;
    if lhi < llo || ihi < ilo || (lhi - llo) != (ihi - ilo) {
        return None;
    }
    if eval_const_expr_val(index, params).has_xz() {
        return None;
    }
    let row = const_eval_i64_with_params(index, Some(params))?;
    if row < olo.min(ohi) || row > olo.max(ohi) {
        return None;
    }
    let n = lhi - llo;
    if n > 4096 {
        return None;
    }
    let desc = |nm: &str, dim: usize| match decl_dims.and_then(|d| d.get(nm)?.get(dim)) {
        Some(&(left, right)) => left > right,
        None => dim == 0 && descending.is_some_and(|d| d.contains(nm)),
    };
    let (ld, rd) = (desc(ln, 0), desc(rn, 1));
    Some(
        (0..=n)
            .map(|k| {
                ContinuousAssignment::with_delay(
                    make_index_expr(ln, if ld { lhi - k } else { llo + k }),
                    make_multi_index_expr(rn, &[row, if rd { ihi - k } else { ilo + k }]),
                    delay,
                )
            })
            .collect(),
    )
}

impl ElaboratedModule {
    /// Whether a continuous assignment `driver` can be lowered directly to a
    /// bulk array-copy entry (`CombItem::BulkArrayCopy`) without expanding
    /// into per-element AST nodes.
    pub fn is_bulk_array_copy_candidate(&self, driver: &ContinuousAssignment) -> bool {
        if driver.delay() != 0 || driver.delay_exprs().is_some() {
            return false;
        }
        let lhs = driver.lhs_expr();
        let rhs = driver.rhs_expr();
        let dotted = |h: &HierarchicalIdentifier| {
            h.root.is_none()
                && h.path.iter().all(|s| s.selects.is_empty())
                && !h.path.is_empty()
        };
        let dotted_name = |h: &HierarchicalIdentifier| -> String {
            h.path
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join(".")
        };
        let is_plain_fixed = |n: &str| -> bool {
            if self.dynamic_arrays.contains(n)
                || self.queue_vars.contains(n)
                || self.associative_arrays.contains_key(n)
                || self.resolved_net_kinds.contains_key(n)
            {
                return false;
            }
            if let Some(dt) = self.var_decl_types.get(n) {
                let r = resolve_typedef_chain(dt, &self.typedef_types);
                if matches!(r, DataType::Struct(su) if !su.packed) {
                    return false;
                }
            }
            true
        };
        let fixed_dims_lens = |n: &str| -> Option<Vec<usize>> {
            if let Some(&(lo, hi, _)) = self.arrays.get(n) {
                if hi < lo {
                    return None;
                }
                return Some(vec![(hi - lo + 1) as usize]);
            }
            if let Some(&((lo1, hi1), (lo2, hi2), _)) = self.arrays_2d.get(n) {
                if hi1 < lo1 || hi2 < lo2 {
                    return None;
                }
                return Some(vec![(hi1 - lo1 + 1) as usize, (hi2 - lo2 + 1) as usize]);
            }
            if let Some((shape, _)) = self.arrays_nd.get(n) {
                if shape.iter().any(|&(lo, hi)| hi < lo) {
                    return None;
                }
                return Some(shape.iter().map(|&(lo, hi)| (hi - lo + 1) as usize).collect());
            }
            None
        };
        // Case 1: whole-array `assign dst = src;` (1-D, 2-D, or N-D).
        if let (ExprKind::Ident(bx_ident4), ExprKind::Ident(bx_ident5)) = (&lhs.kind, &rhs.kind)
            && dotted(&**bx_ident4)
            && dotted(&**bx_ident5)
        { let lh = &**bx_ident4; let rh = &**bx_ident5;
            let ln = dotted_name(lh);
            let rn = dotted_name(rh);
            if is_plain_fixed(&ln)
                && is_plain_fixed(&rn)
                && let (Some(ld), Some(rd)) = (fixed_dims_lens(&ln), fixed_dims_lens(&rn))
                && ld == rd
                && !ld.is_empty()
            {
                return true;
            }
        }
        // Case 2: constant 1-D slice `assign dst[a:b] = src[c:d];` (or whole 1-D side).
        if matches!(lhs.kind, ExprKind::RangeSelect(_))
            || matches!(rhs.kind, ExprKind::RangeSelect(_))
        {
            let side_const_len = |e: &Expression| -> Option<(String, usize)> {
                match &e.kind {
                    ExprKind::Ident(bx_ident6) if dotted(&**bx_ident6) => { let h = &**bx_ident6;
                        let n = dotted_name(h);
                        if !is_plain_fixed(&n) {
                            return None;
                        }
                        let &(lo, hi, _) = self.arrays.get(&n)?;
                        if hi < lo {
                            return None;
                        }
                        Some((n, (hi - lo + 1) as usize))
                    }
                    ExprKind::RangeSelect(bx_range_select2) => {let (base, kind, left, right) = (&bx_range_select2.expr, &bx_range_select2.kind, &bx_range_select2.left, &bx_range_select2.right);
                        let ExprKind::Ident(h) = &base.kind else {
                            return None;
                        };
                        if !dotted(h) {
                            return None;
                        }
                        let n = dotted_name(h);
                        if !is_plain_fixed(&n) {
                            return None;
                        }
                        let &(lo, hi, _) = self.arrays.get(&n)?;
                        if hi < lo {
                            return None;
                        }
                        if eval_const_expr_val(left, &self.parameters).has_xz()
                            || eval_const_expr_val(right, &self.parameters).has_xz()
                        {
                            return None;
                        }
                        let lv = const_eval_i64_with_params(left, Some(&self.parameters))?;
                        let rv = const_eval_i64_with_params(right, Some(&self.parameters))?;
                        match kind {
                            RangeKind::Constant => {
                                if lv.min(rv) < lo || lv.max(rv) > hi {
                                    return None;
                                }
                                Some((n, (lv.abs_diff(rv) + 1) as usize))
                            }
                            RangeKind::IndexedUp | RangeKind::IndexedDown => {
                                if rv <= 0 {
                                    return None;
                                }
                                let (slo, shi) = if matches!(kind, RangeKind::IndexedUp) {
                                    (lv, lv + rv - 1)
                                } else {
                                    (lv - rv + 1, lv)
                                };
                                if slo < lo || shi > hi {
                                    return None;
                                }
                                Some((n, rv as usize))
                            }
                        }
                    }
                    _ => None,
                }
            };
            if let (Some((_, ll)), Some((_, rl))) = (side_const_len(&lhs), side_const_len(&rhs))
                && ll == rl
                && ll > 0
            {
                return true;
            }
        }
        // Case 3: constant row `assign dst = src[row];`.
        if let (ExprKind::Ident(bx_ident7), ExprKind::Index { expr, index }) = (&lhs.kind, &rhs.kind)
            && let ExprKind::Ident(bx_ident8) = &expr.kind
            && let ([l], [r]) = ((&**bx_ident7).path.as_slice(), (&**bx_ident8).path.as_slice())
            && l.selects.is_empty()
            && r.selects.is_empty()
        { let _lh = &**bx_ident7; let _rh = &**bx_ident8;
            let (ln, rn) = (&l.name.name, &r.name.name);
            if is_plain_fixed(ln)
                && is_plain_fixed(rn)
                && let (Some(&(llo, lhi, _)), Some(&((olo, ohi), (ilo, ihi), _))) =
                    (self.arrays.get(ln), self.arrays_2d.get(rn))
                && lhi >= llo
                && ihi >= ilo
                && (lhi - llo) == (ihi - ilo)
                && !eval_const_expr_val(index, &self.parameters).has_xz()
                && let Some(row) = const_eval_i64_with_params(index, Some(&self.parameters))
                && row >= olo.min(ohi)
                && row <= olo.max(ohi)
            {
                return true;
            }
        }
        false
    }

    /// §10.9.1: retain the declared packed element type when an inherited
    /// default reaches the leaves of a continuous unpacked-array driver.
    pub fn whole_array_driver_parts(
        &self,
        lhs: &Expression,
        rhs: &Expression,
        delay: u64,
        decl_dims: &crate::shared_names::SharedSliceMap<(i64, i64)>,
    ) -> Option<Vec<ContinuousAssignment>> {
        let pattern = peel_unpacked_typed_pattern(rhs);
        if matches!(pattern.kind, ExprKind::AssignmentPattern(_)) {
            let name = whole_net_ident_name(lhs)?;
            let name_has_unpacked_dims = self.unpacked_decl_dims.get(&name).is_some_and(|d| !d.is_empty());
            let element = self.var_decl_types.get(&name).filter(|ty| {
                // An unpacked array typedef (`row_t` of `typedef int row_t[2]`)
                // has its dimensions in the unpacked-array tables, so
                // `pattern_slot_is_aggregate` sees only the scalar leaf and
                // says false — but the whole-array `'{row_t: ...}` pattern
                // still must expand over the LHS's own unpacked dims.
                let is_unpacked_array = match ty {
                    DataType::TypeReference { name, .. } => {
                        self.typedef_unpacked_dims.contains_key(&*name.name.name)
                    }
                    _ => false,
                } || name_has_unpacked_dims;
                is_unpacked_array
                    || (pattern_slot_is_aggregate(ty, &self.typedef_types) == Some(true)
                        && !matches!(
                            resolve_typedef_chain(ty, &self.typedef_types),
                            DataType::Struct(s) if !s.packed
                        ))
            });
            return pattern_array_assign_parts(
                lhs,
                pattern,
                delay,
                &self.arrays,
                Some(&self.descending_arrays),
                Some(decl_dims),
                Some(&self.parameters),
                element,
                element,
                Some(self),
            );
        }
        whole_array_assign_parts_dir_with_params(
            lhs,
            rhs,
            delay,
            &self.arrays,
            Some(&self.descending_arrays),
            Some(decl_dims),
            Some(&self.parameters),
        )
        .or_else(|| self.nd_whole_array_assign_parts(lhs, rhs, delay, decl_dims))
    }

    /// §7.6 / §10.3: fallback element-wise expansion for 2-D/N-D whole-array
    /// continuous assignments (`assign cm2 = cm1;`) when not lowered as a bulk
    /// copy (e.g. delayed drivers or unpacked-struct elements).
    fn nd_whole_array_assign_parts(
        &self,
        lhs: &Expression,
        rhs: &Expression,
        delay: u64,
        decl_dims: &crate::shared_names::SharedSliceMap<(i64, i64)>,
    ) -> Option<Vec<ContinuousAssignment>> {
        let (ExprKind::Ident(lh), ExprKind::Ident(rh)) = (&lhs.kind, &rhs.kind) else {
            return None;
        };
        let dotted = |h: &HierarchicalIdentifier| {
            h.root.is_none()
                && h.path.iter().all(|s| s.selects.is_empty())
                && !h.path.is_empty()
                && Some(
                    h.path
                        .iter()
                        .map(|s| s.name.name.as_str())
                        .collect::<Vec<_>>()
                        .join("."),
                )
                .is_some()
        };
        if !dotted(lh) || !dotted(rh) {
            return None;
        }
        let name_of = |h: &HierarchicalIdentifier| -> String {
            h.path
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join(".")
        };
        let ln = name_of(lh);
        let rn = name_of(rh);
        let dims_of = |n: &str| -> Option<Vec<(i64, i64)>> {
            if let Some(d) = decl_dims.get(n) && d.len() >= 2 {
                return Some(d.to_vec());
            }
            if let Some(&((l1, r1), (l2, r2), _)) = self.arrays_2d.get(n) {
                return Some(vec![(l1, r1), (l2, r2)]);
            }
            self.arrays_nd.get(n).map(|(sh, _)| sh.clone())
        };
        let ld = dims_of(&ln)?;
        let rd = dims_of(&rn)?;
        if ld.len() != rd.len() || ld.len() < 2 {
            return None;
        }
        let l_lens: Vec<i64> = ld.iter().map(|&(l, r)| (l - r).abs() + 1).collect();
        let r_lens: Vec<i64> = rd.iter().map(|&(l, r)| (l - r).abs() + 1).collect();
        if l_lens != r_lens {
            return None;
        }
        let total: i64 = l_lens.iter().try_fold(1i64, |a, &n| a.checked_mul(n))?;
        if total <= 0 || total > 4096 {
            return None;
        }
        fn collect_tuples(dims: &[(i64, i64)], prefix: &mut Vec<i64>, out: &mut Vec<Vec<i64>>) {
            let Some(&(l, r)) = dims.first() else {
                out.push(prefix.clone());
                return;
            };
            if l <= r {
                for i in l..=r {
                    prefix.push(i);
                    collect_tuples(&dims[1..], prefix, out);
                    prefix.pop();
                }
            } else {
                for i in (r..=l).rev() {
                    prefix.push(i);
                    collect_tuples(&dims[1..], prefix, out);
                    prefix.pop();
                }
            }
        }
        let mut lt = Vec::with_capacity(total as usize);
        let mut rt = Vec::with_capacity(total as usize);
        collect_tuples(&ld, &mut Vec::new(), &mut lt);
        collect_tuples(&rd, &mut Vec::new(), &mut rt);
        let multi = |base: &Expression, idx: &[i64]| -> Expression {
            let mut e = base.clone();
            for &i in idx {
                e = Expression::new(
                    ExprKind::Index {
                        expr: Box::new(e),
                        index: Box::new(make_udp_int_expr(i)),
                    },
                    Span::dummy(),
                );
            }
            e
        };
        Some(
            lt.into_iter()
                .zip(rt)
                .map(|(li, ri)| {
                    ContinuousAssignment::with_delay(multi(lhs, &li), multi(rhs, &ri), delay)
                })
                .collect(),
        )
    }
}

/// §10.3 / §10.9: `assign arr = '{...};` — a continuous assignment of an
/// assignment pattern to a whole unpacked array drives each element with
/// its item: positional (`'{3, 4}`, the first item at the LEFT bound),
/// replicated (`'{2{x}}`), index-keyed and `default:`, nested one pattern
/// per dimension (`'{'{1, 2}, '{3, 4}}`). Other shapes (named or typed
/// keys, an element that is itself an aggregate) are left as they were.
fn pattern_array_assign_parts(
    lhs: &Expression,
    rhs: &Expression,
    delay: u64,
    arrays: &HashMap<String, (i64, i64, u32)>,
    descending: Option<&HashSet<String>>,
    decl_dims: Option<&crate::shared_names::SharedSliceMap<(i64, i64)>>,
    params: Option<&HashMap<String, Value>>,
    packed_element: Option<&DataType>,
    // §10.9.1 type-key expansion on unpacked-array slots needs the declared
    // element type and the typedef tables, e.g. `typedef int row_t[2];
    // row_t m[2] = '{row_t: '{7, 8}}`. Neither is available on the
    // load-after-compile path, where a type key simply cannot be resolved.
    element_dt: Option<&DataType>,
    elab: Option<&ElaboratedModule>,
) -> Option<Vec<ContinuousAssignment>> {
    let ExprKind::Ident(lh) = &lhs.kind else {
        return None;
    };
    if lh.path.len() != 1 || !lh.path[0].selects.is_empty() {
        return None;
    }
    let ln = &lh.path[0].name.name;
    let dims: Vec<(i64, i64)> = match decl_dims.and_then(|d| d.get(ln)) {
        Some(d) if !d.is_empty() => d.to_vec(),
        _ => {
            let &(lo, hi, _) = arrays.get(ln)?;
            if descending.is_some_and(|d| d.contains(ln)) {
                vec![(hi, lo)]
            } else {
                vec![(lo, hi)]
            }
        }
    };
    let total: i64 = dims
        .iter()
        .map(|&(l, r)| (l - r).abs() + 1)
        .try_fold(1i64, |a, n| a.checked_mul(n))?;
    if total > 4096 {
        return None;
    }
    let mut out: Vec<(Vec<i64>, Expression, bool)> = Vec::new();
    pattern_leaves(rhs, &dims, &mut Vec::new(), &mut out, params, element_dt, elab)?;
    Some(
        out.into_iter()
            .map(|(idx, e, inherited)| {
                ContinuousAssignment::with_delay(
                    make_multi_index_expr(ln, &idx),
                    if inherited {
                        packed_default_value(e, packed_element)
                    } else {
                        e
                    },
                    delay,
                )
            })
            .collect(),
    )
}

/// Put the leaf in a one-element packed array of its own type. Applying
/// `default:` to that element lets the ordinary packed pattern evaluator
/// store a matching value whole or descend into its members (§10.9.1).
fn packed_default_value(value: Expression, element: Option<&DataType>) -> Expression {
    let Some(mut ty) = element.cloned() else {
        return value;
    };
    let dimensions = match &mut ty {
        DataType::IntegerVector { dimensions, .. }
        | DataType::Implicit { dimensions, .. }
        | DataType::TypeReference { dimensions, .. } => dimensions,
        DataType::Struct(s) => &mut s.dimensions,
        DataType::Enum(e) => &mut e.dimensions,
        _ => return value,
    };
    let span = value.span;
    dimensions.insert(
        0,
        PackedDimension::Range {
            left: Box::new(make_udp_int_expr(0)),
            right: Box::new(make_udp_int_expr(0)),
            span,
        },
    );
    Expression::new(
        ExprKind::TypedPattern {
            ty: Box::new(ty),
            pattern: Box::new(Expression::new(
                ExprKind::AssignmentPattern(vec![AssignmentPatternItem::Default(value)]),
                span,
            )),
        },
        span,
    )
}

/// The element assignments of pattern `e` over the dimensions `dims`
/// (declared `(left, right)`, outermost first), below index prefix `idx`.
fn pattern_leaves(
    e: &Expression,
    dims: &[(i64, i64)],
    idx: &mut Vec<i64>,
    out: &mut Vec<(Vec<i64>, Expression, bool)>,
    params: Option<&HashMap<String, Value>>,
    element_dt: Option<&DataType>,
    elab: Option<&ElaboratedModule>,
) -> Option<()> {
    let Some(&(l, r)) = dims.first() else {
        if matches!(e.kind, ExprKind::AssignmentPattern(_))
            && !element_dt.is_some_and(|dt| {
                elab.is_some_and(|el| {
                    pattern_slot_is_aggregate(dt, &el.typedef_types) == Some(true)
                })
            })
        {
            return None;
        }
        out.push((idx.clone(), e.clone(), false));
        return Some(());
    };
    let ExprKind::AssignmentPattern(items) = &peel_unpacked_typed_pattern(e).kind else {
        return None;
    };
    if items.is_empty() {
        return None;
    }
    let n = ((l - r).abs() + 1) as usize;
    let index_at = |k: usize| if l > r { l - k as i64 } else { l + k as i64 };
    let mut elems: Vec<Option<&Expression>> = vec![None; n];
    let mut flat: Vec<&Expression> = Vec::new();
    let mut default: Option<&Expression> = None;
    let ordered = items
        .iter()
        .all(|it| matches!(it, AssignmentPatternItem::Ordered(_)));
    if ordered {
        if let [AssignmentPatternItem::Ordered(only)] = items.as_slice()
            && let ExprKind::Replication(bx_replication) = &only.kind
        {let (count, exprs) = (&bx_replication.count, &bx_replication.exprs);
            let c = const_eval_i64_with_params(count, params)?;
            for _ in 0..c.max(0) {
                flat.extend(exprs.iter());
            }
        } else {
            flat.extend(items.iter().map(|it| it.expr()));
        }
        if flat.len() != n {
            return None;
        }
        for (k, x) in flat.into_iter().enumerate() {
            elems[k] = Some(x);
        }
    } else {
        // §10.9.1/§10.9.2: a `type:` key fills the whole element this level
        // leaves unset by an explicit index, ahead of `default:`. For an unpacked
        // subarray whose WHOLE type the key names (`typedef int row_t[2];
        // row_t m[2] = '{row_t: '{7, 8}}`), the key must match the element
        // type with its own unpacked dimensions, not just a leaf scalar.
        let empty_params: HashMap<String, Value> = HashMap::default();
        let pl: &dyn ParamLookup = params
            .map(|p| p as &dyn ParamLookup)
            .unwrap_or(&empty_params);
        let mut local_types: Vec<(DataType, &Expression)> = Vec::new();
        for it in items {
            if let Some(elab) = elab {
                if let Some((kt, v)) = super::pattern_item_type_key(
                    it,
                    &elab.typedef_types,
                    pl,
                    "",
                    &|_| false,
                ) {
                    local_types.push((kt, v));
                    continue;
                }
            }
            match it {
                AssignmentPatternItem::Default(x) => default = Some(x),
                AssignmentPatternItem::Keyed(key, x) => {
                    let ix = const_eval_pattern_index(key, params, (l, r))?;
                    if ix < l.min(r) || ix > l.max(r) {
                        return None;
                    }
                    elems[(ix - l).unsigned_abs() as usize] = Some(x);
                }
                _ => return None,
            }
        }
        // A `type:` key matches level `k` when its typedef's unpacked shape
        // equals the remaining (sub-element) dimensions at that level.
        let matched_type = local_types.iter().rev().find_map(|(kt, v)| match elab {
            Some(e) if !dims[1..].is_empty()
                && element_dt.is_some_and(|dt| type_key_matches_rest(kt, dt, &dims[1..], e, params)) =>
            {
                Some(*v)
            }
            _ => None,
        });
        for (k, x) in elems.into_iter().enumerate() {
            idx.push(index_at(k));
            if let Some(item) = x.or(matched_type) {
                pattern_leaves(item, &dims[1..], idx, out, params, element_dt, elab)?;
            } else if let Some(d) = default {
                // §10.9.1: only unmatched slots reach `default:`.
                if matches!(peel_unpacked_typed_pattern(d).kind, ExprKind::AssignmentPattern(_)) {
                    pattern_leaves(d, &dims[1..], idx, out, params, element_dt, elab)?;
                } else {
                    default_leaves(d, &dims[1..], idx, out);
                }
            } else {
                return None;
            }
            idx.pop();
        }
        return Some(());
    }
    for (k, x) in elems.into_iter().enumerate() {
        idx.push(index_at(k));
        match (x, default) {
            (Some(x), _) => pattern_leaves(x, &dims[1..], idx, out, params, element_dt, elab)?,
            // §10.9.1: `default:` reaches every leaf of a missing element.
            (None, Some(d))
                if !matches!(
                    peel_unpacked_typed_pattern(d).kind,
                    ExprKind::AssignmentPattern(_)
                ) =>
            {
                default_leaves(d, &dims[1..], idx, out)
            }
            (None, Some(d)) => pattern_leaves(d, &dims[1..], idx, out, params, element_dt, elab)?,
            (None, None) => return None,
        }
        idx.pop();
    }
    Some(())
}

/// Whether a `type:` key (a bare unpacked-array typedef, e.g. `row_t` of
/// `typedef int row_t[2]`) names the WHOLE element below this level, so it
/// fills every row. `rest` is the remaining unpacked dimensions of the array
/// being assigned (already normalized `(left, right)` tuples), outermost
/// first.
fn type_key_matches_rest(
    key_dt: &DataType,
    element_dt: &DataType,
    rest: &[(i64, i64)],
    elab: &ElaboratedModule,
    params: Option<&HashMap<String, Value>>,
) -> bool {
    let DataType::TypeReference {
        name, dimensions, ..
    } = key_dt
    else {
        return false;
    };
    if !dimensions.is_empty() {
        return false;
    }
    let Some(unpacked) = lookup_scoped_type(name, &elab.typedef_unpacked_dims) else {
        return false;
    };
    if unpacked.len() != rest.len() {
        return false;
    }
    for (u, &(rl, rr)) in unpacked.iter().zip(rest.iter()) {
        let got = match u {
            UnpackedDimension::Range { left, right, .. } => {
                let l = const_eval_i64_with_params(left, params);
                let r = const_eval_i64_with_params(right, params);
                l.zip(r)
            }
            // `[N]` is shorthand for `[N-1:0]` (§6.4.2): a size-`N` element.
            UnpackedDimension::Expression { expr, .. } => {
                const_eval_i64_with_params(expr, params).map(|n| (n - 1, 0))
            }
            _ => None,
        };
        let Some((ul, ur)) = got else {
            return false;
        };
        // Direction-insensitive: `(0,1)` and `(1,0)` are the same size-2 dim.
        if (ul.min(ur), ul.max(ur)) != (rl.min(rr), rl.max(rr)) {
            return false;
        }
    }
    let Some(leaf) = lookup_scoped_type(name, &elab.typedef_types) else {
        return false;
    };
    let empty = HashMap::default();
    let params: &dyn ParamLookup = params.unwrap_or(&empty);
    match (
        pattern_type_signature(leaf, &elab.typedef_types, params),
        pattern_type_signature(element_dt, &elab.typedef_types, params),
    ) {
        (Some(key), Some(element)) => key == element,
        _ => false,
    }
}

/// Every leaf below index prefix `idx` takes the `default:` value `d`.
fn default_leaves(
    d: &Expression,
    dims: &[(i64, i64)],
    idx: &mut Vec<i64>,
    out: &mut Vec<(Vec<i64>, Expression, bool)>,
) {
    let Some(&(l, r)) = dims.first() else {
        out.push((idx.clone(), d.clone(), true));
        return;
    };
    for i in l.min(r)..=l.max(r) {
        idx.push(i);
        default_leaves(d, &dims[1..], idx, out);
        idx.pop();
    }
}

/// `name[i0][i1]...` with constant indices.
fn make_multi_index_expr(name: &str, idx: &[i64]) -> Expression {
    let Some((&first, rest)) = idx.split_first() else {
        return make_ident_expr(name);
    };
    let mut e = make_index_expr(name, first);
    for &i in rest {
        e = Expression::new(
            ExprKind::Index {
                expr: Box::new(e),
                index: Box::new(make_udp_int_expr(i)),
            },
            Span::dummy(),
        );
    }
    e
}

/// Declared dimensions in left-to-right order and the packed element width.
pub(super) fn fixed_array_shape(
    elab: &ElaboratedModule,
    name: &str,
) -> Option<(Vec<(i64, i64)>, u32)> {
    if elab.dynamic_arrays.contains(name)
        || elab.queue_vars.contains(name)
        || elab.associative_arrays.contains_key(name)
    {
        return None;
    }
    let (mut dims, width) = if let Some(&(lo, hi, width)) = elab.arrays.get(name) {
        let bounds = if elab.descending_arrays.contains(name) { (hi, lo) } else { (lo, hi) };
        (vec![bounds], width)
    } else if let Some(&(outer, inner, width)) = elab.arrays_2d.get(name) {
        (vec![outer, inner], width)
    } else {
        let (dims, width) = elab.arrays_nd.get(name)?;
        (dims.clone(), *width)
    };
    if let Some(declared) = elab.unpacked_decl_dims.get(name)
        && declared.len() == dims.len()
    {
        dims.copy_from_slice(declared);
    }
    Some((dims, width))
}

pub(super) fn fixed_array_indices(
    elab: &ElaboratedModule,
    expr: &Expression,
) -> Option<(String, Vec<i64>)> {
    let mut cur = expr;
    let mut indices = Vec::new();
    while let ExprKind::Index { expr, index } = &cur.kind {
        if !is_const_expr(index, &elab.parameters) {
            return None;
        }
        indices.push(eval_const_expr_val(index, &elab.parameters).to_index()?);
        cur = expr;
    }
    indices.reverse();
    Some((whole_net_ident_name(cur)?, indices))
}

type FixedSlice = (String, Vec<i64>, Vec<(i64, i64)>);

fn fixed_slice_layout(elab: &ElaboratedModule, expr: &Expression) -> Option<FixedSlice> {
    let range = if let ExprKind::RangeSelect(select) = &expr.kind { Some(select) } else { None };
    let (name, indices) = fixed_array_indices(elab, range.map_or(expr, |r| &r.expr))?;
    let (dims, _) = fixed_array_shape(elab, &name)?;
    let remaining = dims.get(indices.len()..)?;
    if remaining.is_empty()
        || !indices.iter().zip(&dims).all(|(&i, &(l, r))| (l.min(r)..=l.max(r)).contains(&i))
    {
        return None;
    }
    let mut remaining = remaining.to_vec();
    if let Some(select) = range {
        let bound = |expr| {
            is_const_expr(expr, &elab.parameters)
                .then(|| eval_const_expr_val(expr, &elab.parameters))?
                .to_index()
        };
        let (left, right) = (bound(&select.left)?, bound(&select.right)?);
        let (dl, dr) = remaining[0];
        let (l, r) = match select.kind {
            RangeKind::Constant => (left, right),
            RangeKind::IndexedUp | RangeKind::IndexedDown if right > 0 => {
                let (lo, hi) = if matches!(select.kind, RangeKind::IndexedUp) {
                    (left, left.checked_add(right - 1)?)
                } else {
                    (left.checked_sub(right - 1)?, left)
                };
                if dl <= dr { (lo, hi) } else { (hi, lo) }
            }
            _ => return None,
        };
        if l.min(r) < dl.min(dr) || l.max(r) > dl.max(dr) {
            return None;
        }
        remaining[0] = (l, r);
    }
    Some((name, indices, remaining))
}

/// §7.4.6, §10.3.1 and §10.9.1: lower a fixed unpacked slice into
/// independent element drivers before resolving nets. Otherwise a slice
/// assignment can overwrite another driver's contribution to a shared cell.
fn fixed_slice_assign_parts(
    elab: &ElaboratedModule,
    lhs: &Expression,
    rhs: &Expression,
    delay: u64,
) -> Option<Vec<ContinuousAssignment>> {
    if !matches!(lhs.kind, ExprKind::RangeSelect(_))
        && !matches!(rhs.kind, ExprKind::RangeSelect(_))
    {
        return None;
    }
    // Keep the existing 1-D bulk-copy lowering and its dynamic RHS handling.
    let one_dimensional = |e| {
        fixed_slice_layout(elab, e)
            .is_some_and(|(_, prefix, dims)| prefix.is_empty() && dims.len() == 1)
    };
    if one_dimensional(lhs) && one_dimensional(rhs) {
        return None;
    }
    fixed_array_assign_parts(elab, lhs, rhs, delay)
}

/// One driver per element of a fixed array, row or slice whose source is
/// another of the same shape, or an assignment pattern (§7.6, §10.9.1).
pub(super) fn fixed_array_assign_parts(
    elab: &ElaboratedModule,
    lhs: &Expression,
    rhs: &Expression,
    delay: u64,
) -> Option<Vec<ContinuousAssignment>> {
    let (name, prefix, dims) = fixed_slice_layout(elab, lhs)?;
    let shape = |dims: &[(i64, i64)]| -> Option<Vec<u64>> {
        let lengths: Vec<_> = dims.iter().map(|&(l, r)| l.abs_diff(r).checked_add(1)).collect::<Option<_>>()?;
        let total = lengths.iter().try_fold(1u64, |a, &b| a.checked_mul(b))?;
        (total <= 4096).then_some(lengths)
    };
    let dst_shape = shape(&dims)?;
    let pattern = peel_unpacked_typed_pattern(rhs);
    if matches!(pattern.kind, ExprKind::AssignmentPattern(_)) {
        let element = elab.var_decl_types.get(&name);
        let mut out = Vec::new();
        pattern_leaves(pattern, &dims, &mut prefix.clone(), &mut out,
            Some(&elab.parameters), element, Some(elab))?;
        return Some(out.into_iter().map(|(indices, value, inherited)| {
            let rhs = if inherited { packed_default_value(value, element) } else { value };
            ContinuousAssignment::with_delay(make_multi_index_expr(&name, &indices), rhs, delay)
        }).collect());
    }
    let (src, src_prefix, src_dims) = fixed_slice_layout(elab, rhs)?;
    if dst_shape != shape(&src_dims)? {
        return None;
    }
    fn cells(
        name: &str,
        dims: &[(i64, i64)],
        indices: &mut Vec<i64>,
        out: &mut Vec<Expression>,
    ) {
        let Some((&(l, r), rest)) = dims.split_first() else {
            out.push(make_multi_index_expr(name, indices));
            return;
        };
        let mut visit = |i| {
            indices.push(i);
            cells(name, rest, indices, out);
            indices.pop();
        };
        if l <= r {
            (l..=r).for_each(&mut visit);
        } else {
            (r..=l).rev().for_each(&mut visit);
        }
    }
    let mut targets = Vec::new();
    let mut sources = Vec::new();
    cells(&name, &dims, &mut prefix.clone(), &mut targets);
    cells(&src, &src_dims, &mut src_prefix.clone(), &mut sources);
    Some(targets.into_iter().zip(sources).map(|(lhs, rhs)| {
        ContinuousAssignment::with_delay(lhs, rhs, delay)
    }).collect())
}

/// Pure expansion of a whole-array, slice, or concat unpacked-array continuous
/// assign into element assignments, preserving all driver metadata.
pub(super) fn expanded_array_assign_parts(
    driver: &ContinuousAssignment,
    elab: &ElaboratedModule,
) -> Option<Vec<ContinuousAssignment>> {
    if elab.is_bulk_array_copy_candidate(driver) {
        return None;
    }
    element_array_assign_parts(driver, elab)
}

/// [`expanded_array_assign_parts`] for a copy the bulk path would otherwise
/// take whole: a driver of a resolved nettype array contributes one value per
/// element (§6.6.7, §7.6), whatever its right-hand side.
pub(super) fn element_array_assign_parts(
    driver: &ContinuousAssignment,
    elab: &ElaboratedModule,
) -> Option<Vec<ContinuousAssignment>> {
    let (lhs, rhs, delay) = (driver.lhs_expr(), driver.rhs_expr(), driver.delay());
    let mut parts = fixed_slice_assign_parts(elab, &lhs, &rhs, delay)
        .or_else(|| elab.whole_array_driver_parts(&lhs, &rhs, delay, &elab.unpacked_decl_dims))
        .or_else(|| {
            slice_array_assign_parts(
                &lhs,
                &rhs,
                delay,
                &elab.arrays,
                Some(&elab.descending_arrays),
                Some(&elab.unpacked_decl_dims),
                &elab.parameters,
            )
        })
        .or_else(|| {
            elab.with_unpacked_array_tables(|t| concat_array_assign_parts(&lhs, &rhs, delay, t))
        })?;
    for part in &mut parts {
        part.inherit_driver_metadata(driver);
    }
    Some(parts)
}

/// Push the expansion of a whole-array continuous assign, returning true when
/// it consumed the assignment.
pub(super) fn expand_whole_array_assign(
    driver: &ContinuousAssignment,
    elab: &mut ElaboratedModule,
) -> bool {
    if elab.is_bulk_array_copy_candidate(driver) {
        return false;
    }
    match expanded_array_assign_parts(driver, elab) {
        Some(parts) => {
            elab.continuous_assigns.extend(parts);
            true
        }
        None => false,
    }
}

/// Elaborate one `assign` item (§10.3) against the declarations registered
/// SO FAR. Callers defer continuous assigns until their whole item slice has
/// been walked: a later-declared target or source binds to that declaration
/// (§6.10), so expanding a whole-array assign, classifying a struct member
/// access, and the §10.3.3/§10.3.4 legality checks must all see the
/// declaration, wherever in the slice it sits. Processing in item order
/// silently dropped `assign q = r; logic [7:0] q[$], r[$];` (the queue was
/// not yet an array) and accepted a drive strength on a later-declared
/// variable.
pub(super) fn elaborate_continuous_assign(
    ca: &crate::ast::decl::ContinuousAssign,
    elab: &mut ElaboratedModule,
) -> Result<(), String> {
    let (delay, delay_fall, delay_off, delay_exprs) = cont_assign_delays(
        [
            ca.delay.as_deref(),
            ca.delay_fall.as_deref(),
            ca.delay_off.as_deref(),
        ],
        &elab.parameters,
    );
    for (lhs, rhs) in &ca.assignments {
        // §10.3.3: a user-defined nettype allows at most a single delay
        // value; two or three delays on such a target is illegal. (A
        // variable continuous assignment §10.3.2 takes a single
        // `delay_control`, but the reference simulators accept the extra
        // values and use them, so only the nettype case is rejected.)
        // As written: `#0` comes back from `cont_assign_delays` with a zero
        // fall delay.
        for n in cont_assign_lhs_names(lhs) {
            if (ca.delay_fall.is_some() || ca.delay_off.is_some())
                && is_net_name(elab, &n)
                && let Some(t) = elab.signals.get(&n).and_then(|s| s.type_name.as_deref())
                && elab.nettype_resolvers.contains_key(t)
            {
                return Err(format!(
                    "a continuous assignment to a user-defined nettype '{}' permits at most one delay value (IEEE 1800-2023 §10.3.3)",
                    t
                ));
            }
            // §10.3.4/Syntax 10-1: a drive strength is a net property; a
            // continuous assignment to a variable cannot carry one (the
            // reference simulators reject it).
            if ca.strength.is_some()
                && elab.signals.contains_key(&n)
                && !is_net_name(elab, &n)
            {
                return Err(format!(
                    "drive strength is not allowed on a continuous assignment to the variable '{}' (IEEE 1800-2023 §10.3.4)",
                    n
                ));
            }
        }
        // §10.3.1 / §21.2.1.5: record the drive strength pair on the target
        // net so `%v` can report it (e.g. "Pu0").
        if let Some(s) = &ca.strength
            && let ExprKind::Ident(h) = &lhs.kind
            && h.path.len() == 1
        {
            let mut s1 = String::new();
            let mut s0 = String::new();
            for tok in s.split(',') {
                if tok.ends_with('1') {
                    s1 = tok.to_string();
                } else if tok.ends_with('0') {
                    s0 = tok.to_string();
                }
            }
            if !s1.is_empty() || !s0.is_empty() {
                elab.net_strengths
                    .insert(h.path[0].name.name.clone(), (s1, s0));
            }
        }
        let mut rhs_final = match ca.strength.as_deref().and_then(strength_marker) {
            Some((marker, code)) => make_syscall(
                marker,
                vec![rhs.clone(), strength_code_literal(code, rhs.span)],
                rhs.span,
            ),
            None => rhs.clone(),
        };
        root_mark_hier_ca_rhs(
            lhs,
            &mut rhs_final,
            &|n| elab.struct_members.contains_key(n),
            &|n| elab.packages.contains(n),
        );
        let driver = ContinuousAssignment::with_extras(
            lhs.clone(),
            rhs_final,
            delay,
            false,
            delay_fall,
            delay_off,
            None,
            delay_exprs.clone(),
            None,
            Some((ca.span, top_origin_scope())),
        );
        if !expand_whole_array_assign(&driver, elab) {
            elab.continuous_assigns.push(driver);
        }
    }
    Ok(())
}
