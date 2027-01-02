use super::*;

/// The items of a module body with its generate constructs expanded. A loop
/// that does not end is an error (§27.4).
pub(super) fn collect_effective_items(
    items: &[ModuleItem],
    params: &HashMap<String, Value>,
) -> Result<Vec<ModuleItem>, String> {
    expand_generates(items, params, true)
}

/// `collect_effective_items`; unless `strict`, a loop that does not end is
/// left out, for callers whose `params` may not hold its bound yet.
pub(super) fn expand_generates(
    items: &[ModuleItem],
    params: &HashMap<String, Value>,
    strict: bool,
) -> Result<Vec<ModuleItem>, String> {
    let mut result = Vec::new();
    for item in items {
        match item {
            ModuleItem::GenerateRegion(gr) => {
                // A generate region is NOT a scope (§27.3).
                result.extend(expand_generates(&gr.items, params, strict)?);
            }
            ModuleItem::GenerateIf(gi) => {
                let mut matched = false;
                for (bi, (cond, branch_items)) in gi.branches.iter().enumerate() {
                    let take = match cond {
                        Some(cond_expr) => eval_generate_const(cond_expr, params) != 0,
                        None => true, // unconditional else branch
                    };
                    if take {
                        // §27.5: a directly nested branch is not a scope.
                        if gi.branch_direct.get(bi) == Some(&true) {
                            result.extend(expand_generates(branch_items, params, strict)?);
                            break;
                        }
                        // All branches of one if-chain share the construct's
                        // scope name unless the taken branch is labeled.
                        let label = gi.branch_labels.get(bi).and_then(|l| l.as_ref());
                        let scope = gen_scope_name(label, &gi.implicit_name);
                        // The same `g.x` keys as the direct path
                        // (see elaborate_generate_if).
                        let scoped_items = rename_decls_in_iter(branch_items, &scope);
                        let mut inner = expand_generates(&scoped_items, params, strict)?;
                        prefix_gen_scope(&mut inner, &scope, None);
                        result.extend(inner);
                        matched = true;
                        break;
                    }
                }
                let _ = matched;
            }
            ModuleItem::GenerateCase(gc) => {
                let sel = eval_generate_const(&gc.selector, params);
                let mut chosen: Option<&GenerateCaseArm> = None;
                // First pass: try non-default arms.
                for arm in &gc.arms {
                    if arm.values.is_empty() {
                        continue;
                    }
                    if arm
                        .values
                        .iter()
                        .any(|v| eval_generate_const(v, params) == sel)
                    {
                        chosen = Some(arm);
                        break;
                    }
                }
                // Default arm fallback.
                if chosen.is_none() {
                    chosen = gc.arms.iter().find(|arm| arm.values.is_empty());
                }
                // §27.5: a directly nested arm is not a scope.
                if let Some(arm) = chosen.filter(|arm| arm.direct) {
                    result.extend(expand_generates(&arm.items, params, strict)?);
                } else if let Some(arm) = chosen {
                    let scope = gen_scope_name(arm.label.as_ref(), &gc.implicit_name);
                    let arm_items = rename_decls_in_iter(&arm.items, &scope);
                    let mut inner = expand_generates(&arm_items, params, strict)?;
                    prefix_gen_scope(&mut inner, &scope, None);
                    result.extend(inner);
                }
            }
            ModuleItem::GenerateFor(gf) => {
                // Without this expansion, items inside `for genvar` (always
                // blocks, instances, cont assigns) are dropped when the
                // host module is inlined into its parent. ct_fifo's
                // DFIFO_VLD_GEN reset block was being lost this way, leaving
                // fifo_entry_vld stuck at X and the AXI request path
                // permanently stalled — see openc910 hello_world bringup.
                let mut local_params = params.clone();
                let values = match generate_for_values(gf, &mut local_params) {
                    Ok(values) => values,
                    Err(e) if strict => return Err(e),
                    Err(_) => continue,
                };
                for i in values {
                    local_params.insert(gf.var.clone(), genvar_value(i));
                    let subst = substitute_genvar_in_items(&gf.items, &gf.var, i);
                    // Rename signals declared inside the for-body so each
                    // iteration gets its own unique copy. Without this, two
                    // iterations both declare `valid_q` and the elaborator
                    // sees a flat duplicate.
                    let scope = format!(
                        "{}[{}]",
                        gen_scope_name(gf.name.as_ref(), &gf.implicit_name),
                        i
                    );
                    let subst = rename_decls_in_for_iter(&subst, &scope);
                    let mut inner = expand_generates(&subst, &local_params, strict)?;
                    prefix_gen_scope(&mut inner, &scope, Some(i));
                    result.extend(inner);
                }
            }
            other => result.push(other.clone()),
        }
    }
    Ok(result)
}

pub(super) fn is_interface_type(dt: &DataType, definitions: &HashMap<String, Definition>) -> bool {
    // Only an actual interface definition makes a port an interface port. A
    // `TypeReference` whose name resolves to a struct/enum/typedef (also stored
    // in `definitions`) is an ordinary data port — routing it as an interface
    // stranded its connection (e.g. a `sample_t` output never drove its net).
    match dt {
        DataType::TypeReference { name, .. } => {
            matches!(
                definitions.get(&name.name.name),
                Some(Definition::Interface(_))
            )
        }
        DataType::Interface { name, .. } => {
            // §25.3.2 generic interface port — `module m(interface b);`. The
            // parser records the keyword itself as the name because no
            // interface is named at the port; `interface` is reserved, so it
            // cannot collide with a real one. Without this the port was routed
            // as an ordinary data port and its connection went through the
            // value port map: `b.data` became `<conn>.data`, which resolves to
            // nothing once the connection carries a modport suffix
            // (`g.tx.data`), so every write through the port vanished.
            name.name == "interface"
                || matches!(definitions.get(&name.name), Some(Definition::Interface(_)))
        }
        _ => false,
    }
}

/// The parent scope an array of instances' connections are sliced in: the
/// widths of its signals and ports, their packed and unpacked shapes, and
/// its parameters.
#[derive(Clone, Copy)]
pub(super) struct AiCtx<'a> {
    pub(super) widths: &'a HashMap<String, u32>,
    pub(super) packed: &'a HashMap<String, (Vec<(i64, i64)>, u32)>,
    pub(super) unpacked: &'a HashMap<String, Vec<(i64, i64)>>,
    /// The declared types of its structures and unions.
    pub(super) structs: &'a HashMap<String, DataType>,
    pub(super) typedefs: &'a HashMap<String, u32>,
    pub(super) params: &'a HashMap<String, Value>,
    /// The formal being connected is an input: its actual is only read.
    pub(super) input: bool,
}

/// A name an actual selects from: the variable, net or port it starts at,
/// the structure members after it, and how many indexes follow the last.
struct AiName<'a> {
    root: &'a str,
    members: Vec<&'a str>,
    indexes: usize,
}

/// The unpacked and packed dimensions of a declaration, outermost first,
/// and its element's packed width.
type AiShape = (Vec<(i64, i64)>, Vec<(i64, i64)>, u32);

impl AiCtx<'_> {
    /// The name `e` is an element, member or part of. `None` when `e` is
    /// anything else, or selects a range on the way.
    fn name_of(e: &Expression) -> Option<AiName<'_>> {
        let is_range = |index: &Expression| matches!(index.kind, ExprKind::Range(..));
        let mut members = Vec::new();
        let mut indexes = 0usize;
        let mut at = e;
        let path = loop {
            match &at.kind {
                ExprKind::Paren(inner) if indexes == 0 && members.is_empty() => at = inner,
                ExprKind::Index { expr, index } if !is_range(index) => {
                    indexes += usize::from(members.is_empty());
                    at = expr;
                }
                ExprKind::MemberAccess(access) => {
                    members.push(access.member.name.as_str());
                    at = &access.expr;
                }
                ExprKind::Ident(h) if h.root.is_none() => break &h.path,
                _ => return None,
            }
        };
        let (root, rest) = path.split_first()?;
        for segment in rest.iter().rev().chain([root]) {
            if segment.selects.iter().any(is_range) {
                return None;
            }
            if members.is_empty() {
                indexes += segment.selects.len();
            }
            members.push(segment.name.name.as_str());
        }
        let root = members.pop()?;
        members.reverse();
        Some(AiName {
            root,
            members,
            indexes,
        })
    }

    /// §7.2: the declared shape of a member of a structure or union that this
    /// scope declares. `None` for a name of another scope.
    fn member_shape(&self, name: &AiName<'_>) -> Option<AiShape> {
        let declared = self.structs.get(name.root)?;
        TYPEDEF_SHAPES_TLS.with(|shapes| {
            let shapes = shapes.borrow();
            let types = &shapes.0;
            let mut dt = declared;
            let mut dimensions: &[UnpackedDimension] = &[];
            for member in &name.members {
                let DataType::Struct(body) = resolve_typedef_chain(dt, types) else {
                    return None;
                };
                (dt, dimensions) = body.members.iter().find_map(|m| {
                    let d = m.declarators.iter().find(|d| d.name.name == *member)?;
                    Some((&m.data_type, d.dimensions.as_slice()))
                })?;
            }
            if matches!(resolve_typedef_chain(dt, types), DataType::Struct(body) if !body.packed) {
                return None;
            }
            let unpacked = ai_decl_unpacked_dims(dimensions, Some(dt), self.params);
            if unpacked.is_none() && !dimensions.is_empty() {
                return None;
            }
            let packed = ai_packed_full_dims(dt, self.params, types).unwrap_or_default();
            let width = resolve_type_width(dt, Some(self.params), Some(self.typedefs)).max(1);
            Some((unpacked.unwrap_or_default(), packed, width))
        })
    }

    /// §7.4: the packed shape of `e` when it names a declared packed vector,
    /// a member of a declared structure, or an element of one: its remaining
    /// packed dimensions, outermost first, and its width. `None` for anything
    /// else.
    fn packed_view(&self, e: &Expression) -> Option<(Vec<(i64, i64)>, u32)> {
        let name = Self::name_of(e)?;
        let (unpacked, dims, mut width) = if name.members.is_empty() {
            let (dims, width) = self.packed.get(name.root)?;
            let unpacked = self.unpacked.get(name.root).cloned();
            (unpacked.unwrap_or_default(), dims.clone(), *width)
        } else {
            self.member_shape(&name)?
        };
        let packed_indexes = name.indexes.checked_sub(unpacked.len())?;
        if packed_indexes > dims.len() {
            return None;
        }
        for &(l, r) in &dims[..packed_indexes] {
            width /= (l.abs_diff(r) + 1) as u32;
        }
        Some((dims[packed_indexes..].to_vec(), width))
    }

    /// §7.4.2: the unpacked dimensions that `e`, a declared unpacked array
    /// or an indexed part of one, still has. `None` when it has none.
    fn unpacked_view(&self, e: &Expression) -> Option<Vec<(i64, i64)>> {
        let name = Self::name_of(e)?;
        let dims = if name.members.is_empty() {
            self.unpacked.get(name.root)?.clone()
        } else {
            self.member_shape(&name)?.0
        };
        dims.get(name.indexes..)
            .filter(|rest| !rest.is_empty())
            .map(<[_]>::to_vec)
    }

    /// §7.4: whether the outermost dimension of `e` counts down. `None` when
    /// `e` is declared in another scope.
    fn descends(&self, e: &Expression) -> Option<bool> {
        let (dims, _) = self.packed_view(e)?;
        Some(dims.first().is_none_or(|(l, r)| l >= r))
    }
}

/// §11.5.1, §11.6.1: the value of a constant select bound, which is
/// evaluated at its own width: `3'd7 + 3'd1` is 0.
fn ai_const_index(e: &Expression, params: &HashMap<String, Value>) -> Option<i64> {
    const_eval_i64_with_params(e, Some(params))?;
    let value = eval_const_expr_val(e, params);
    (!value.is_real && !value.has_xz())
        .then(|| value.to_i64())
        .flatten()
}

/// §11.5.1: how many bits, or elements of a packed array, `rs` selects. The
/// base of an indexed part-select (`[b +: w]`) need not be constant.
fn ai_part_count(
    rs: &crate::ast::expr::RangeSelectData,
    params: &HashMap<String, Value>,
) -> Option<u32> {
    let right = ai_const_index(&rs.right, params)?;
    match rs.kind {
        crate::ast::expr::RangeKind::Constant => {
            let left = ai_const_index(&rs.left, params)?;
            u32::try_from(left.abs_diff(right)).ok()?.checked_add(1)
        }
        _ => u32::try_from(right).ok().filter(|&w| w > 0),
    }
}

/// §11.5.1: the range `[left:right]` that `rs` names when its bounds are
/// constant. An indexed part-select covers `b..=b+w-1` or `b-w+1..=b` in the
/// direction of the dimension it selects from (`descends`); it has no such
/// range when that is not known and matters.
fn ai_part_bounds(
    rs: &crate::ast::expr::RangeSelectData,
    params: &HashMap<String, Value>,
    descends: Option<bool>,
) -> Option<(i64, i64)> {
    use crate::ast::expr::RangeKind;
    let left = ai_const_index(&rs.left, params)?;
    let right = ai_const_index(&rs.right, params)?;
    let (low, high) = match rs.kind {
        RangeKind::Constant => return Some((left, right)),
        _ if right <= 0 => return None,
        RangeKind::IndexedUp => (left, left.checked_add(right - 1)?),
        RangeKind::IndexedDown => (left.checked_sub(right - 1)?, left),
    };
    match descends {
        None if low != high => None,
        Some(false) => Some((low, high)),
        _ => Some((high, low)),
    }
}

/// §23.3.2 arrayed-instance connection width in the parent scope.
fn ai_conn_expr_width(e: &Expression, cx: AiCtx<'_>) -> Option<u32> {
    let (widths, params) = (cx.widths, cx.params);
    use crate::ast::expr::ExprKind as EK;
    if let Some((_, width)) = cx.packed_view(e) {
        return Some(width);
    }
    match &e.kind {
        EK::Ident(bx_ident) => { let h = &**bx_ident;
            if h.path.iter().any(|s| !s.selects.is_empty()) {
                return None;
            }
            let name = h
                .path
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join(".");
            widths
                .get(&name)
                .copied()
                .or_else(|| params.get(&name).map(|v| v.width))
        }
        EK::RangeSelect(rs) => {
            // §7.4.6: a slice of an unpacked array is no vector.
            if cx.unpacked_view(&rs.expr).is_some() {
                return None;
            }
            let count = ai_part_count(rs, params)?;
            // §7.4.3: a part-select of a packed array selects ELEMENTS of
            // its outermost dimension.
            let elem = match cx.packed_view(&rs.expr) {
                Some((dims, width)) if !dims.is_empty() => {
                    width / (dims[0].0.abs_diff(dims[0].1) + 1) as u32
                }
                _ => 1,
            };
            count.checked_mul(elem)
        }
        EK::Index { .. } => {
            // §27.6: `g[1]` names an indexed SCOPE, `g[1].w` a net inside
            // it. The scope's own declarations are flattened into the same
            // name space, so a scope-indexed net resolves against the
            // scope's declared widths — which is what lets an instance array
            // distribute such an actual (§23.3.3.5).
            if let Some(flat) = scope_indexed_flat_name_params(&e, params) {
                if let Some(w) = widths.get(&flat) {
                    return Some(*w);
                }
            }
            Some(1)
        }
        EK::MemberAccess(_bx_member_access) => {
            if let Some(flat) = scope_indexed_flat_name_params(&e, params) {
                if let Some(w) = widths.get(&flat) {
                    return Some(*w);
                }
            }
            None
        }
        EK::Number(bx_number)
            if matches!(&**bx_number, crate::ast::expr::NumberLiteral::Integer { size: Some(_), .. })  => { let crate::ast::expr::NumberLiteral::Integer {  size: Some(s), ..  } = &**bx_number else { unreachable!() }; Some(*s) },
        EK::Concatenation(parts) => {
            let mut sum = 0u32;
            for p in parts {
                sum += ai_conn_expr_width(p, cx)?;
            }
            Some(sum)
        }
        EK::Number(bx_number1) if matches!(&**bx_number1, crate::ast::expr::NumberLiteral::Integer { size: None, .. })  => { let n = &**bx_number1; let crate::ast::expr::NumberLiteral::Integer { size: None, .. } = &**bx_number1 else { unreachable!() };
            Some(number_literal_width(n))
        }
        EK::Unary { op, operand } => {
            use crate::ast::expr::UnaryOp as U;
            match op {
                U::LogNot
                | U::BitAnd
                | U::BitNand
                | U::BitOr
                | U::BitNor
                | U::BitXor
                | U::BitXnor => Some(1),
                _ => ai_conn_expr_width(operand, cx),
            }
        }
        EK::Binary { op, left, right } => {
            use crate::ast::expr::BinaryOp as B;
            match op {
                B::Eq
                | B::Neq
                | B::CaseEq
                | B::CaseNeq
                | B::WildcardEq
                | B::WildcardNeq
                | B::LogAnd
                | B::LogOr
                | B::LogImplies
                | B::LogEquiv
                | B::Lt
                | B::Leq
                | B::Gt
                | B::Geq => Some(1),
                B::ShiftLeft
                | B::ShiftRight
                | B::ArithShiftLeft
                | B::ArithShiftRight
                | B::Power => ai_conn_expr_width(left, cx),
                B::Add
                | B::Sub
                | B::Mul
                | B::Div
                | B::Mod
                | B::BitAnd
                | B::BitOr
                | B::BitXor
                | B::BitXnor => Some(
                    ai_conn_expr_width(left, cx)?
                        .max(ai_conn_expr_width(right, cx)?),
                ),
                _ => None,
            }
        }
        EK::Conditional {
            then_expr,
            else_expr,
            ..
        } => Some(
            ai_conn_expr_width(then_expr, cx)?
                .max(ai_conn_expr_width(else_expr, cx)?),
        ),
        EK::Replication(bx_replication) => {let (count, exprs) = (&bx_replication.count, &bx_replication.exprs);
            let count = u32::try_from(const_eval_i64_with_params(count, Some(params))?).ok()?;
            let width = exprs.iter().try_fold(0u32, |sum, e| {
                sum.checked_add(ai_conn_expr_width(e, cx)?)
            })?;
            width.checked_mul(count)
        }
        EK::Paren(inner) => ai_conn_expr_width(inner, cx),
        _ => None,
    }
}

pub(super) fn fixed_unpacked_shape(
    dims: &[UnpackedDimension],
    params: &HashMap<String, Value>,
) -> Option<Vec<(i64, i64)>> {
    if dims.is_empty() {
        return Some(Vec::new());
    }
    dims.iter()
        .map(|d| match d {
            UnpackedDimension::Range { .. } | UnpackedDimension::Expression { .. } => {
                extract_array_range(std::slice::from_ref(d), params)
            }
            // A parameter-named dimension reaches here as Associative; only a
            // dimension that resolves to a real size is accepted, so a genuine
            // associative array still yields None and stays dynamic.
            UnpackedDimension::Associative { .. } => {
                extract_array_range(std::slice::from_ref(d), params)
            }
            _ => None,
        })
        .collect()
}

pub(super) fn register_fixed_unpacked_array(
    elab: &mut ElaboratedModule,
    name: &str,
    shape: &[(i64, i64)],
    elem_width: u32,
    two_state: bool,
) {
    elab.unpacked_decl_dims
        .entry(name.to_string())
        .or_insert_with(|| shape.to_vec());
    match shape {
        [d0] => {
            elab.arrays
                .insert(name.to_string(), (d0.0, d0.1, elem_width));
        }
        [d0, d1] => {
            elab.arrays_2d
                .insert(name.to_string(), (*d0, *d1, elem_width));
        }
        dims if dims.len() >= 3 => {
            elab.arrays_nd
                .insert(name.to_string(), (dims.to_vec(), elem_width));
        }
        _ => return,
    }
    if two_state {
        elab.two_state_signals.insert(name.to_string());
    }
}

pub(super) fn mark_array_z_init_if_4state(
    elab: &mut ElaboratedModule,
    name: &str,
    data_type: &DataType,
) {
    if !is_type_two_state(data_type) && !is_type_real_resolved(data_type, &elab.typedef_types) {
        elab.z_init_signals.insert(name.to_string());
    }
}

pub(super) fn shape_index_tuples(shape: &[(i64, i64)]) -> Vec<Vec<i64>> {
    let mut out = vec![Vec::new()];
    for &(lo, hi) in shape {
        let mut next = Vec::new();
        for prefix in &out {
            for idx in lo..=hi {
                let mut tuple = prefix.clone();
                tuple.push(idx);
                next.push(tuple);
            }
        }
        out = next;
    }
    out
}

/// §10.9.1, §23.3.3: the elements of an assignment-pattern port actual that
/// `unpacked_connection_elements` cannot list on its own, left to right over
/// the formal's `count` leaves: a replication (`'{3{8'd12}}`), and index keys
/// with a `default:` (`'{0: a, default: b}`) over a one-dimensional formal
/// declared `dims`. A sole `default:` fills every leaf of a deeper formal.
/// `None` for anything else (typed or member keys, a count that does not
/// match), which keeps the element-wise fallback.
pub(super) fn pattern_actual_elements(
    expr: &Expression,
    dims: &[(i64, i64)],
    count: usize,
    params: &HashMap<String, Value>,
) -> Option<Vec<Expression>> {
    let ExprKind::AssignmentPattern(items) = &peel_unpacked_typed_pattern(expr).kind else {
        return None;
    };
    if let [AssignmentPatternItem::Ordered(e)] = items.as_slice() {
        let ExprKind::Replication(bx_replication1) = &e.kind else {
            return None;
        };
        let (n, exprs) = (&bx_replication1.count, &bx_replication1.exprs);
        let n = usize::try_from(const_eval_i64_with_params(n, Some(params))?).ok()?;
        return (n.checked_mul(exprs.len()) == Some(count))
            .then(|| (0..n).flat_map(|_| exprs.iter().cloned()).collect());
    }
    let mut default = None;
    let mut keyed: Vec<(i64, &Expression)> = Vec::new();
    for it in items {
        match it {
            AssignmentPatternItem::Default(e) => default = Some(e),
            AssignmentPatternItem::Keyed(k, e) => {
                keyed.push((const_eval_i64_with_params(k, Some(params))?, e));
            }
            _ => return None,
        }
    }
    match dims {
        [(l, r)] => {
            if l.abs_diff(*r).checked_add(1)? != count as u64 {
                return None;
            }
            (0..count as i64)
                .map(|k| {
                    let i = if l <= r { l + k } else { l - k };
                    keyed
                        .iter()
                        .find(|(ki, _)| *ki == i)
                        .map(|(_, e)| *e)
                        .or(default)
                        .cloned()
                })
                .collect()
        }
        _ => match default {
            Some(d)
                if keyed.is_empty()
                    && !matches!(
                        peel_unpacked_typed_pattern(d).kind,
                        ExprKind::AssignmentPattern(_) | ExprKind::Concatenation(_)
                    ) =>
            {
                Some(vec![d.clone(); count])
            }
            _ => None,
        },
    }
}

/// §7.6 / §23.3.3: enumerate an unpacked actual left to right, stripping
/// a slice into its element expressions before binding formal positions.
/// An indexed slice (`pw[10 +: 6]`, `pw[k -: 6]`, §7.4.6) is read in the
/// dimension's direction like a constant range; a variable base gives the
/// element indices `base + c`, so the connection follows the base
/// (aionhw/xezim#867).
pub(super) fn unpacked_connection_elements(
    expr: &Expression,
    elab: &ElaboratedModule,
    params: &HashMap<String, Value>,
) -> Option<Vec<Expression>> {
    enum Sel {
        One(Expression),
        Range(crate::ast::expr::RangeKind, Expression, Expression),
    }
    fn split(e: &Expression) -> Option<(String, Vec<Sel>)> {
        match &e.kind {
            ExprKind::Paren(inner) => split(inner),
            ExprKind::Ident(bx_ident1) if (&**bx_ident1).path.len() == 1 => { let h = &**bx_ident1; Some((
                h.path[0].name.name.clone(),
                h.path[0].selects.iter().cloned().map(Sel::One).collect(),
            )) },
            ExprKind::Index { expr, index } => {
                let (name, mut sels) = split(expr)?;
                sels.push(Sel::One((**index).clone()));
                Some((name, sels))
            }
            ExprKind::RangeSelect(bx_range_select) => {let (expr, kind, left, right) = (&bx_range_select.expr, &bx_range_select.kind, &bx_range_select.left, &bx_range_select.right);
                let (name, mut sels) = split(expr)?;
                sels.push(Sel::Range(*kind, (**left).clone(), (**right).clone()));
                Some((name, sels))
            }
            _ => None,
        }
    }
    // §10.9.1 / §10.10: an assignment pattern or an unpacked-array
    // concatenation written as the actual (`.h({pkg::t'{...}})`,
    // `.h('{a, b})`) supplies its elements directly, left to right. Only a
    // positional pattern: a keyed or `default:` pattern needs the formal's
    // shape to place its items and keeps the element-wise fallback.
    match &peel_unpacked_typed_pattern(expr).kind {
        ExprKind::Concatenation(items) if !items.is_empty() => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                let is_nested_concat_or_untyped_pat = matches!(
                    item.kind,
                    ExprKind::Concatenation(_) | ExprKind::AssignmentPattern(_)
                );
                if !is_nested_concat_or_untyped_pat
                    && let Some(sub) = unpacked_connection_elements(item, elab, params)
                {
                    out.extend(sub);
                } else {
                    out.push(item.clone());
                }
            }
            return Some(out);
        }
        ExprKind::AssignmentPattern(items)
            if !items.is_empty()
                && items
                    .iter()
                    .all(|it| matches!(it, AssignmentPatternItem::Ordered(_))) =>
        {
            return Some(items.iter().map(|it| it.expr().clone()).collect());
        }
        _ => {}
    }
    let (name, sels) = split(expr)?;
    let dims = elab
        .unpacked_decl_dims
        .get(&name)
        .map(|d| d.to_vec())
        .or_else(|| {
            if let Some(&(lo, hi, _)) = elab.arrays.get(&name) {
                Some(vec![if elab.descending_arrays.contains(&name) {
                    (hi, lo)
                } else {
                    (lo, hi)
                }])
            } else if let Some(&(d0, d1, _)) = elab.arrays_2d.get(&name) {
                Some(vec![d0, d1])
            } else {
                elab.arrays_nd.get(&name).map(|(d, _)| d.clone())
            }
        })?;
    if sels.len() > dims.len() {
        return None;
    }
    // Inside an inlined instance the actual's names, its bounds' parameters
    // included, carry the instance prefix (`w.N`), which the scope's own
    // parameter map does not key; the design-wide table does.
    let konst = |e: &Expression| {
        const_eval_i64_with_params(e, Some(params))
            .or_else(|| const_eval_i64_with_params(e, Some(&elab.parameters)))
    };
    // `l` to `r`, one literal index each.
    let range = |l: i64, r: i64| -> Option<Vec<Expression>> {
        let count = l.abs_diff(r).checked_add(1)?;
        (0..count)
            .map(|k| {
                let i = if l <= r {
                    l.checked_add(k as i64)?
                } else {
                    l.checked_sub(k as i64)?
                };
                Some(ai_num_expr(i, expr.span))
            })
            .collect()
    };
    // The indices each dimension contributes, left to right.
    let mut per_dim: Vec<Vec<Expression>> = Vec::with_capacity(dims.len());
    for (d, &(dl, dr)) in dims.iter().enumerate() {
        let idx = match sels.get(d) {
            None => range(dl, dr)?,
            Some(Sel::One(e)) => vec![ai_num_expr(konst(e)?, expr.span)],
            Some(Sel::Range(crate::ast::expr::RangeKind::Constant, l, r)) => {
                range(konst(l)?, konst(r)?)?
            }
            Some(Sel::Range(kind, b, w)) => {
                let w = konst(w)?;
                if w <= 0 || w > 4096 {
                    return None;
                }
                let up = matches!(kind, crate::ast::expr::RangeKind::IndexedUp);
                // `[b +: w]` covers b .. b+w-1 and `[b -: w]` covers
                // b-w+1 .. b, read in the dimension's direction.
                let off = |k: i64| -> i64 {
                    match (up, dl > dr) {
                        (true, true) => w - 1 - k,
                        (true, false) => k,
                        (false, true) => -k,
                        (false, false) => k - (w - 1),
                    }
                };
                match konst(b) {
                    Some(b) => (0..w).map(|k| ai_num_expr(b + off(k), expr.span)).collect(),
                    None => (0..w)
                        .map(|k| match off(k) {
                            0 => b.clone(),
                            o => Expression::new(
                                ExprKind::Binary {
                                    op: if o > 0 { BinaryOp::Add } else { BinaryOp::Sub },
                                    left: Box::new(b.clone()),
                                    right: Box::new(ai_num_expr(o.abs(), b.span)),
                                },
                                b.span,
                            ),
                        })
                        .collect(),
                }
            }
        };
        per_dim.push(idx);
    }
    let mut elements = vec![make_ident_expr(&name)];
    for idx in per_dim {
        let mut next = Vec::with_capacity(elements.len() * idx.len());
        for base in elements {
            for i in &idx {
                let span = base.span;
                next.push(Expression::new(
                    ExprKind::Index {
                        expr: Box::new(base.clone()),
                        index: Box::new(i.clone()),
                    },
                    span,
                ));
            }
        }
        elements = next;
    }
    Some(elements)
}

pub(super) fn ai_append_indices(mut expr: Expression, indices: &[i64]) -> Expression {
    for &idx in indices {
        let span = expr.span;
        expr = Expression::new(
            ExprKind::Index {
                expr: Box::new(expr),
                index: Box::new(ai_num_expr(idx, span)),
            },
            span,
        );
    }
    expr
}

fn ai_num_expr(n: i64, span: crate::ast::Span) -> Expression {
    if n < 0 {
        // §5.7.1: a minus sign is not part of an unsigned decimal token.
        // Encode the signed value explicitly, including i64::MIN.
        return Expression::new(
            ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::Integer {
                size: Some(64),
                signed: true,
                base: crate::ast::expr::NumberBase::Hex,
                value: format!("{:x}", n as u64),
                cached_val: crate::ast::cache::LiteralCache::new(None),
            })),
            span,
        );
    }
    Expression::new(
        ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::Integer {
            size: None,
            signed: false,
            base: crate::ast::expr::NumberBase::Decimal,
            value: n.to_string(),
            cached_val: crate::ast::cache::LiteralCache::new(None),
        })),
        span,
    )
}

/// §23.3.3.5 / §11.5.1: preserve writable leaves when splitting a
/// concatenation. Selecting the concatenation itself is not an lvalue.
fn ai_slice_expr(expr: &Expression, offset: u32, width: u32, cx: AiCtx<'_>) -> Expression {
    if let ExprKind::Paren(inner) = &expr.kind {
        return ai_slice_expr(inner, offset, width, cx);
    }
    if let ExprKind::Concatenation(parts) = &expr.kind {
        let mut cursor = 0u32;
        let mut selected = Vec::new();
        for part in parts.iter().rev() {
            let part_width = ai_conn_expr_width(part, cx).unwrap_or(0);
            let start = offset.max(cursor);
            let end = (offset + width).min(cursor + part_width);
            if start < end {
                // §23.3.3.5: an element that takes a whole part connects to
                // that part. `a[0]` on a scalar net `a` names no whole net, so
                // the port would not be merged with `a` (§23.3.3.7).
                selected.push(if end - start == part_width {
                    part.clone()
                } else {
                    ai_slice_expr(part, start - cursor, end - start, cx)
                });
            }
            cursor += part_width;
        }
        selected.reverse();
        return if selected.len() == 1 {
            selected.remove(0)
        } else {
            Expression::new(ExprKind::Concatenation(selected), expr.span)
        };
    }
    // §7.4, §23.3.3.5: the actual is distributed BIT by bit, but a select
    // of a packed array names elements of its outermost dimension, and a
    // range need not end at bit 0. Address the bits through the declared
    // dimensions.
    if let Some((dims, total)) = cx.packed_view(expr) {
        if !dims.is_empty() {
            return ai_packed_bits(expr, &dims, total, offset, width);
        }
    }
    let bounds = match &expr.kind {
        ExprKind::RangeSelect(rs) => ai_part_bounds(rs, cx.params, cx.descends(&rs.expr)),
        _ => None,
    };
    if let ExprKind::RangeSelect(rs) = &expr.kind
        && let Some((dims, total)) = cx.packed_view(&rs.expr).filter(|(d, _)| !d.is_empty())
        && let Some((left, right)) = bounds
    {
        let (l, r) = dims[0];
        let elem = total / (l.abs_diff(r) + 1) as u32;
        let pos = |i: i64| if l >= r { i - r } else { r - i };
        let low = pos(left).min(pos(right));
        if low >= 0 {
            return ai_packed_bits(&rs.expr, &dims, total, low as u32 * elem + offset, width);
        }
    }
    let mut base = expr;
    let mut low = offset as i64;
    let mut high = low + width as i64 - 1;
    if let ExprKind::RangeSelect(rs) = &expr.kind
        && let Some((left, right)) = bounds
    {
        base = &rs.expr;
        let direction = if left >= right { 1 } else { -1 };
        low = right + direction * offset as i64;
        high = low + direction * (width as i64 - 1);
    }
    // §11.5.1: with no such range (the base of `d[s +: 8]` is a run-time
    // value, or the direction of `d` is not known here), select from the
    // value the part-select gives, as `{d[s +: 8]}[k]`. The actual of a port
    // that is no input must stay an lvalue.
    let whole;
    if let ExprKind::RangeSelect(rs) = &expr.kind
        && bounds.is_none()
    {
        if let Some(count) = ai_part_count(rs, cx.params).filter(|_| !cx.input) {
            return ai_indexed_bits(rs, count, offset, width, cx);
        }
        whole = Expression::new(ExprKind::Concatenation(vec![expr.clone()]), expr.span);
        base = &whole;
    }
    let kind = if width == 1 {
        ExprKind::Index {
            expr: Box::new(base.clone()),
            index: Box::new(ai_num_expr(low, expr.span)),
        }
    } else {
        ExprKind::RangeSelect(Box::new(RangeSelectData {
            expr: Box::new(base.clone()),
            kind: crate::ast::expr::RangeKind::Constant,
            left: Box::new(ai_num_expr(high, expr.span)),
            right: Box::new(ai_num_expr(low, expr.span)),
        }))
    };
    Expression::new(kind, expr.span)
}

/// §11.5.1: the index of the element of `rs`, an indexed part-select of
/// `count` elements, that is the lowest index of its elements `first..=last`,
/// counted from the rightmost. `descends` is the direction of the dimension
/// it selects from.
fn ai_element_index(
    rs: &RangeSelectData,
    count: u32,
    (first, last): (u32, u32),
    descends: Option<bool>,
    params: &HashMap<String, Value>,
) -> Expression {
    use crate::ast::expr::{BinaryOp, RangeKind, SystemCallData};
    let span = rs.left.span;
    let node = |kind| Expression::new(kind, span);
    let lowest = match rs.kind {
        RangeKind::IndexedDown => 1 - i64::from(count),
        _ => 0,
    };
    let down = lowest + i64::from(first);
    let up = lowest + i64::from(count - 1 - last);
    let constant = ai_const_index(&rs.left, params);
    let at = |offset: i64| match constant {
        Some(base) => ai_num_expr(base.saturating_add(offset), span),
        // §11.8.1: signed, so that the sum has the base's signedness, and
        // wide enough for it not to wrap.
        None => node(ExprKind::Number(Box::new(
            crate::ast::expr::NumberLiteral::Integer {
                size: Some(64),
                signed: true,
                base: crate::ast::expr::NumberBase::Hex,
                value: format!("{offset:x}"),
                cached_val: crate::ast::cache::LiteralCache::new(None),
            },
        ))),
    };
    let call = |name: &str, args| {
        node(ExprKind::SystemCall(Box::new(SystemCallData {
            name: name.to_string(),
            args,
        })))
    };
    let offset = match descends {
        Some(false) => at(up),
        None if down != up => node(ExprKind::Conditional {
            // §20.7: 1 when the dimension counts down.
            condition: Box::new(node(ExprKind::Binary {
                op: BinaryOp::Eq,
                left: Box::new(call("$increment", vec![(*rs.expr).clone()])),
                right: Box::new(ai_num_expr(1, span)),
            })),
            then_expr: Box::new(at(down)),
            else_expr: Box::new(at(up)),
        }),
        _ => at(down),
    };
    if constant.is_some() {
        return offset;
    }
    // §11.6.1, §6.24.1: an operator would take the width of the sum. The
    // base keeps its own.
    let base = if const_values::is_context_operator(&rs.left) {
        let bits = call("$bits", vec![(*rs.left).clone()]);
        call("$__xz_size_cast", vec![bits, (*rs.left).clone()])
    } else {
        (*rs.left).clone()
    };
    node(ExprKind::Binary {
        op: BinaryOp::Add,
        left: Box::new(base),
        right: Box::new(offset),
    })
}

/// Bits `[offset +: width]` of `rs`, an indexed part-select of `count`
/// elements that names no constant range, as selects of the vector itself.
fn ai_indexed_bits(
    rs: &RangeSelectData,
    count: u32,
    offset: u32,
    width: u32,
    cx: AiCtx<'_>,
) -> Expression {
    let span = rs.expr.span;
    let (inner, elem) = match cx.packed_view(&rs.expr) {
        Some((dims, total)) if !dims.is_empty() => {
            let (l, r) = dims[0];
            (dims[1..].to_vec(), total / (l.abs_diff(r) + 1) as u32)
        }
        _ => (Vec::new(), 1),
    };
    let descends = cx.descends(&rs.expr);
    let select = |first: u32, last: u32| {
        let index = Box::new(ai_element_index(
            rs,
            count,
            (first, last),
            descends,
            cx.params,
        ));
        let kind = if first == last {
            ExprKind::Index {
                expr: rs.expr.clone(),
                index,
            }
        } else {
            ExprKind::RangeSelect(Box::new(RangeSelectData {
                expr: rs.expr.clone(),
                kind: crate::ast::expr::RangeKind::IndexedUp,
                left: index,
                right: Box::new(ai_num_expr(i64::from(last - first + 1), span)),
            }))
        };
        Expression::new(kind, span)
    };
    let end = offset + width;
    if offset % elem == 0 && width % elem == 0 {
        return select(offset / elem, end / elem - 1);
    }
    let mut pieces = Vec::new();
    let mut cursor = offset;
    while cursor < end {
        let e = cursor / elem;
        let stop = end.min((e + 1) * elem);
        pieces.push(ai_packed_bits(
            &select(e, e),
            &inner,
            elem,
            cursor - e * elem,
            stop - cursor,
        ));
        cursor = stop;
    }
    pieces.reverse();
    if pieces.len() == 1 {
        return pieces.remove(0);
    }
    Expression::new(ExprKind::Concatenation(pieces), span)
}

/// Bits `[offset +: width]` (counted from the least significant bit) of
/// `base`, a packed vector of `total` bits whose dimensions, outermost
/// first, are `dims`; an empty `dims` is a vector numbered `[total-1:0]`.
/// Each piece is an element or part-select of `base`, so an output actual
/// stays an lvalue.
fn ai_packed_bits(
    base: &Expression,
    dims: &[(i64, i64)],
    total: u32,
    offset: u32,
    width: u32,
) -> Expression {
    let span = base.span;
    if offset == 0 && width == total {
        return base.clone();
    }
    let select = |hi: i64, lo: i64| {
        let kind = if hi == lo {
            ExprKind::Index {
                expr: Box::new(base.clone()),
                index: Box::new(ai_num_expr(lo, span)),
            }
        } else {
            ExprKind::RangeSelect(Box::new(RangeSelectData {
                expr: Box::new(base.clone()),
                kind: crate::ast::expr::RangeKind::Constant,
                left: Box::new(ai_num_expr(hi, span)),
                right: Box::new(ai_num_expr(lo, span)),
            }))
        };
        Expression::new(kind, span)
    };
    let Some((&(l, r), inner)) = dims.split_first() else {
        return select(i64::from(offset + width - 1), i64::from(offset));
    };
    let count = (l.abs_diff(r) + 1) as u32;
    let elem = (total / count).max(1);
    let index = |pos: u32| {
        if l >= r {
            r + i64::from(pos)
        } else {
            r - i64::from(pos)
        }
    };
    let (first, last) = (offset / elem, (offset + width - 1) / elem);
    if first == last {
        let element = Expression::new(
            ExprKind::Index {
                expr: Box::new(base.clone()),
                index: Box::new(ai_num_expr(index(first), span)),
            },
            span,
        );
        return ai_packed_bits(&element, inner, elem, offset - first * elem, width);
    }
    if offset % elem == 0 && width % elem == 0 {
        return select(index(last), index(first));
    }
    let mut pieces = Vec::new();
    let mut cursor = offset;
    while cursor < offset + width {
        let e = cursor / elem;
        let end = (offset + width).min((e + 1) * elem);
        let element = Expression::new(
            ExprKind::Index {
                expr: Box::new(base.clone()),
                index: Box::new(ai_num_expr(index(e), span)),
            },
            span,
        );
        pieces.push(ai_packed_bits(&element, inner, elem, cursor - e * elem, end - cursor));
        cursor = end;
    }
    pieces.reverse();
    Expression::new(ExprKind::Concatenation(pieces), span)
}

/// `conn` with `actual` as the expression it connects.
fn ai_with_actual(
    conn: &crate::ast::decl::PortConnection,
    actual: Expression,
) -> crate::ast::decl::PortConnection {
    use crate::ast::decl::PortConnection as PC;
    match conn {
        PC::Ordered(_) => PC::Ordered(Some(Box::new(actual))),
        PC::Named { name, implicit, .. } => PC::Named {
            name: name.clone(),
            expr: Some(Box::new(actual)),
            implicit: *implicit,
        },
        PC::NamedIdent { name, .. } => PC::Named {
            name: name.clone(),
            expr: Some(Box::new(actual)),
            implicit: false,
        },
        _ => conn.clone(),
    }
}

fn ai_slice_conn(
    conn: &crate::ast::decl::PortConnection,
    p: u32,
    k: u32,
    n: u32,
    port_shape: Option<&[(i64, i64)]>,
    instance_dims: &[(i64, i64)],
    cx: AiCtx<'_>,
) -> crate::ast::decl::PortConnection {
    use crate::ast::decl::PortConnection as PC;
    // §7.6, §23.3.3.5. Pair unpacked dimensions by position and size.
    let same_shape = |a: &[(i64, i64)], b: &[(i64, i64)]| {
        a.len() == b.len() && a.iter().zip(b).all(|(&(l, r), &(x, y))| l.abs_diff(r) == x.abs_diff(y))
    };
    let unpacked_shapes = cx.unpacked;
    let expr: std::borrow::Cow<'_, Expression> = match conn {
        PC::Ordered(Some(e)) => std::borrow::Cow::Borrowed(e),
        PC::Named { expr: Some(e), .. } => std::borrow::Cow::Borrowed(e),
        PC::NamedIdent { actual, bound, .. } => {
            std::borrow::Cow::Owned(PC::ident_expr(actual, *bound))
        }
        _ => return conn.clone(),
    };
    let expr = expr.as_ref();
    // §23.3.3.5: when an instance array's actual has one more unpacked
    // dimension than the formal, consume that leading dimension across the
    // instances. Example: a formal `A[0:2]`, actual `bus[0:3][0:2]`, and four
    // instances bind instance k to `bus[k]`.
    if let (Some(formal), ExprKind::Ident(bx_ident2)) = (port_shape, &expr.kind) { let h = &**bx_ident2;
        if h.path.len() == 1 && h.path[0].selects.is_empty() {
            let actual_name = &h.path[0].name.name;
            if let Some(actual) = unpacked_shapes.get(actual_name) {
                let rank = instance_dims.len();
                if actual.len() == formal.len() + rank
                    && same_shape(&actual[rank..], formal)
                    && actual[..rank]
                        .iter()
                        .zip(instance_dims)
                        .all(|(&(al, ar), &(il, ir))| al.abs_diff(ar) == il.abs_diff(ir))
                {
                    // Unpacked actuals match left-to-left in every instance
                    // dimension, while k counts packed slots from the right.
                    let mut remainder = k;
                    let mut indices = Vec::with_capacity(rank);
                    for &(left, right) in actual[..rank].iter().rev() {
                        let count = (left.abs_diff(right) + 1) as u32;
                        let slot = remainder % count;
                        remainder /= count;
                        let direction = if left <= right { 1 } else { -1 };
                        indices.push(left + direction * (count - 1 - slot) as i64);
                    }
                    indices.reverse();
                    let sliced = ai_append_indices(expr.clone(), &indices);
                    return ai_with_actual(conn, sliced);
                }
            }
        }
    }
    // §7.4.6: so does a slice of an unpacked array with one element per
    // instance, `bus[2 +: 4]`.
    if let ExprKind::RangeSelect(rs) = &expr.kind
        && let Some(dims) = cx.unpacked_view(&rs.expr)
        && same_shape(&dims[1..], port_shape.unwrap_or_default())
        && ai_part_count(rs, cx.params) == Some(n)
    {
        let descends = Some(dims[0].0 > dims[0].1);
        let element = match ai_part_bounds(rs, cx.params, descends) {
            Some((left, right)) => {
                let direction = if left <= right { 1 } else { -1 };
                let index = left + direction * i64::from(n - 1 - k);
                ai_append_indices((*rs.expr).clone(), &[index])
            }
            // §11.5.1: the base is a run-time value.
            None => Expression::new(
                ExprKind::Index {
                    expr: rs.expr.clone(),
                    index: Box::new(ai_element_index(rs, n, (k, k), descends, cx.params)),
                },
                expr.span,
            ),
        };
        return ai_with_actual(conn, element);
    }
    // Any other actual of an unpacked formal goes to every instance whole.
    if port_shape.is_some_and(|shape| !shape.is_empty()) {
        return conn.clone();
    }
    let distribute = matches!(ai_conn_expr_width(expr, cx), Some(w) if w == p * n && w != p);
    if !distribute {
        return conn.clone();
    }
    let sliced = ai_slice_expr(expr, p * k, p, cx);
    ai_with_actual(conn, sliced)
}

pub(super) fn ai_expand_instances(
    instances: &[crate::ast::decl::HierarchicalInstance],
    port_widths: &[u32],
    port_shapes: &[Vec<(i64, i64)>],
    port_names: &[String],
    input_ports: &[bool],
    cx: AiCtx<'_>,
) -> Vec<crate::ast::decl::HierarchicalInstance> {
    let params = cx.params;
    use crate::ast::decl::HierarchicalInstance as HInst;
    let mut out = Vec::with_capacity(instances.len());
    for hi in instances {
        if hi.dimensions.is_empty() {
            out.push(hi.clone());
            continue;
        }
        let Some(dims) = declared_unpacked_dims(&hi.dimensions, params) else {
            out.push(hi.clone());
            continue;
        };
        let Some(n) = dims
            .iter()
            .try_fold(1u32, |count, (left, right)| {
                count.checked_mul(u32::try_from(left.abs_diff(*right) + 1).ok()?)
            })
            .filter(|n| *n <= 1 << 20)
        else {
            out.push(hi.clone());
            continue;
        };
        // §23.3.3.5: expand every dimension; the rightmost dimension
        // varies first and all right-hand indices take the least-significant slice.
        let normalized: Vec<_> = dims.iter().map(|&(l, r)| (l.min(r), l.max(r))).collect();
        for indices in shape_index_tuples(&normalized) {
            let mut k = 0u32;
            for (&index, &(left, right)) in indices.iter().zip(&dims) {
                let count = (left.abs_diff(right) + 1) as u32;
                let slot = if left >= right {
                    index - right
                } else {
                    right - index
                };
                k = k * count + slot as u32;
            }
            let new_conns = hi
                .connections
                .iter()
                .enumerate()
                .map(|(pi, conn)| {
                    // §23.3.2: bit-distribution needs the FORMAL port's width,
                    // keyed by port index. A positional connection's port index
                    // is its list position; a by-name connection binds by NAME,
                    // so it may be reordered or sparse — look its index up in
                    // the declared port list (falling back to list position for
                    // NonAnsi / unknown ports).
                    let port_idx = match conn.named_port() {
                        Some(name) => port_names
                            .iter()
                            .position(|pn| pn == &name.name)
                            .unwrap_or(pi),
                        None => pi,
                    };
                    let p = port_widths.get(port_idx).copied().unwrap_or(1).max(1);
                    ai_slice_conn(
                        conn,
                        p,
                        k,
                        n,
                        port_shapes.get(port_idx).map(Vec::as_slice),
                        &dims,
                        AiCtx {
                            input: input_ports.get(port_idx).copied().unwrap_or(false),
                            ..cx
                        },
                    )
                })
                .collect();
            let mut ident = hi.name.clone();
            ident.name = hi.name.name.clone();
            for index in &indices {
                use std::fmt::Write as _;
                let _ = write!(ident.name, "[{index}]");
            }
            out.push(HInst {
                decl: hi.decl,
                name: ident,
                dimensions: vec![],
                connections: new_conns,
                gen_indices: hi.gen_indices.clone(),
                span: hi.span,
            });
        }
    }
    out
}

/// §28.3.5, §28.8: the switch pass joins whole nets and drops bit
/// selects, so an array of `tran` switches between vectors stays one switch.
pub(super) fn ai_expand_gate_array(
    gi: &GateInstantiation,
    cx: AiCtx<'_>,
) -> Vec<crate::ast::decl::GateInstance> {
    if !is_tran_switch(&gi.gate_type) {
        return ai_expand_gate_instances(&gi.instances, cx);
    }
    gi.instances
        .iter()
        .flat_map(|inst| {
            let switches = ai_expand_gate_instances(std::slice::from_ref(inst), cx);
            let nets = |g: &crate::ast::decl::GateInstance| {
                g.terminals.iter().take(2).all(|t| ident_flat_name(t).is_some())
            };
            if switches.iter().all(nets) { switches } else { vec![inst.clone()] }
        })
        .collect()
}

/// §28.3.5/§28.3.6: expand an array of gate instances (`nand g[3:0] (o, i, j);`)
/// into one instance per element. A primitive terminal is one bit, so a
/// terminal expression whose bit length equals the single-instance terminal
/// (one bit) is connected to every instance — a scalar input is broadcast,
/// not zero-extended — while an expression with one bit per instance gives
/// each instance its part-select, the least significant bit going to the
/// instance at the right-hand index of the range. That is exactly the
/// `p = 1` case of the §23.3.3.5 slicing above, so reuse it.
fn ai_expand_gate_instances(
    instances: &[crate::ast::decl::GateInstance],
    cx: AiCtx<'_>,
) -> Vec<crate::ast::decl::GateInstance> {
    use crate::ast::decl::{GateInstance, PortConnection as PC};
    let mut out = Vec::with_capacity(instances.len());
    for inst in instances {
        if inst.dimensions.is_empty() {
            out.push(inst.clone());
            continue;
        }
        let Some(dims) = declared_unpacked_dims(&inst.dimensions, cx.params) else {
            out.push(inst.clone());
            continue;
        };
        let Some(n) = dims
            .iter()
            .try_fold(1u32, |count, (left, right)| {
                count.checked_mul(u32::try_from(left.abs_diff(*right) + 1).ok()?)
            })
            .filter(|n| *n <= 1 << 20)
        else {
            out.push(inst.clone());
            continue;
        };
        let normalized: Vec<_> = dims.iter().map(|&(l, r)| (l.min(r), l.max(r))).collect();
        for indices in shape_index_tuples(&normalized) {
            let mut k = 0u32;
            for (&index, &(left, right)) in indices.iter().zip(&dims) {
                let count = (left.abs_diff(right) + 1) as u32;
                let slot = if left >= right {
                    index - right
                } else {
                    right - index
                };
                k = k * count + slot as u32;
            }
            let terminals = inst
                .terminals
                .iter()
                .map(|t| {
                    match ai_slice_conn(
                        &PC::Ordered(Some(Box::new(t.clone()))),
                        1,
                        k,
                        n,
                        Some(&[]),
                        &dims,
                        cx,
                    ) {
                        PC::Ordered(Some(e)) => *e,
                        _ => t.clone(),
                    }
                })
                .collect();
            let name = inst.name.clone().map(|mut ident| {
                for index in &indices {
                    use std::fmt::Write as _;
                    let _ = write!(ident.name, "[{index}]");
                }
                ident
            });
            out.push(GateInstance {
                name,
                dimensions: vec![],
                terminals,
                span: inst.span,
            });
        }
    }
    out
}

/// §6.18: `TYPEDEF_SHAPES_TLS`'s type table as an owned snapshot, taken once
/// per shape scan. `$unit` and package typedefs are registered before any
/// module is elaborated, so a declaration whose shape is spelled through
/// one (`slab_t s;`, `goop_t [0:3][0:3] a;`) resolves here.
pub(super) fn ai_tls_typedef_types() -> HashMap<String, DataType> {
    TYPEDEF_SHAPES_TLS.with(|c| c.borrow().0.clone())
}

/// §7.4: the full packed dimensions (outermost first, the element's own bit
/// range innermost) of `dt`, resolving a typedef chain through `types`.
/// `packed_full_dims_of` sees the declaration alone and has no
/// `DataType::TypeReference` arm, so without the chain walk the slicer
/// degrades a multi-dimensional packed actual to a flat bit-range select
/// where §23.3.3.2 wants the element select. A chain bottoming out in a
/// packed STRUCT is left to `packed_struct_array_info`, exactly as
/// `packed_member_meta` orders its fallbacks.
pub(super) fn ai_packed_full_dims(
    dt: &DataType,
    params: &HashMap<String, Value>,
    types: &HashMap<String, DataType>,
) -> Option<Vec<(i64, i64)>> {
    packed_full_dims_of(dt, params)
        // Unlike `packed_full_dims_chained`, with a lone dimension that is not
        // `[N:0]`: `typedef logic [0:3] row_t;` counts its bits from the left.
        .or_else(|| {
            decl_shapes::packed_vector_dims_chained(dt, params, types)
                .filter(|dims| !port_elision::normalized_packed_shape(Some(dims)).is_empty())
        })
        .or_else(|| packed_struct_array_info(dt, params, types).map(|(dims, _)| dims))
}

/// §7.4.2: the unpacked dimensions a bare typedef name carries
/// (`typedef goop_t un_arr_t [0:3][0:3]; un_arr_t a;`), following the chain
/// when the typedef's target is again a bare typedef name so that a
/// `typedef un_row_t un_arr2_t [0:2];` contributes its own dims outermost.
/// None when `dt` spells its dimensions itself or names no typedef.
pub(super) fn ai_typedef_unpacked_dims(
    dt: &DataType,
    params: &HashMap<String, Value>,
) -> Option<Vec<(i64, i64)>> {
    let mut out: Vec<(i64, i64)> = Vec::new();
    let mut cur = dt.clone();
    for _ in 0..32 {
        let DataType::TypeReference {
            name, dimensions, ..
        } = &cur
        else {
            break;
        };
        if !dimensions.is_empty() {
            break;
        }
        let (dims, next) = TYPEDEF_SHAPES_TLS.with(|c| {
            let c = c.borrow();
            (
                lookup_scoped_type(name, &c.1).cloned(),
                lookup_scoped_type(name, &c.0).cloned(),
            )
        });
        if let Some(dims) = dims {
            out.extend(declared_unpacked_dims(&dims, params)?);
        }
        match next {
            Some(n) => cur = n,
            None => break,
        }
    }
    (!out.is_empty()).then_some(out)
}

/// §7.4.2: a declarator's own unpacked dimensions, outermost first, then
/// those of the typedef it is declared with (`row_t bus [0:1]`). None when
/// one of its own dimensions does not resolve.
pub(super) fn ai_decl_unpacked_dims(
    dims: &[UnpackedDimension],
    dt: Option<&DataType>,
    params: &HashMap<String, Value>,
) -> Option<Vec<(i64, i64)>> {
    let typed = dt
        .and_then(|dt| ai_typedef_unpacked_dims(dt, params))
        .unwrap_or_default();
    if dims.is_empty() {
        return (!typed.is_empty()).then_some(typed);
    }
    let mut own = declared_unpacked_dims(dims, params)?;
    own.extend(typed);
    Some(own)
}

/// §23.2: a non-ANSI port list declares its ports' types in the body. The
/// body's port declarations by declarator name: the declared data type and
/// the declarator's own unpacked dimensions.
fn ai_nonansi_port_decls<'a, 'b>(
    def: &'a Definition<'b>,
) -> HashMap<&'a str, (&'a DataType, &'a [UnpackedDimension])> {
    let mut by_name = HashMap::default();
    for item in def.items() {
        if let ModuleItem::PortDeclaration(pd) = item {
            for d in &pd.declarators {
                by_name.insert(
                    d.name.name.as_str(),
                    (&pd.data_type, d.dimensions.as_slice()),
                );
            }
        }
    }
    by_name
}

pub(super) fn ai_module_port_widths(
    def: &Definition,
    params: &HashMap<String, Value>,
    typedefs: &HashMap<String, u32>,
) -> Vec<u32> {
    match def.ports() {
        PortList::Ansi(ps) => ps
            .iter()
            .map(|p| {
                p.data_type
                    .as_ref()
                    .map(|dt| resolve_type_width(dt, Some(params), Some(typedefs)))
                    .unwrap_or(1)
                    .max(1)
            })
            .collect(),
        // §23.2: the widths come from the body's port declarations; a header
        // name with no body declaration is a 1-bit implicit net.
        PortList::NonAnsi(names) => {
            let by_name = ai_nonansi_port_decls(def);
            names
                .iter()
                .map(|n| {
                    by_name
                        .get(n.name.as_str())
                        .map(|(dt, _)| resolve_type_width(dt, Some(params), Some(typedefs)))
                        .unwrap_or(1)
                        .max(1)
                })
                .collect()
        }
        _ => Vec::new(),
    }
}

/// The declared port names of a module, in port-list order (parallel to
/// `ai_module_port_widths`). Used to map by-name instance-array connections
/// to the correct FORMAL port index for bit-distribution (§23.3.2).
pub(super) fn ai_module_port_names(def: &Definition) -> Vec<String> {
    match def.ports() {
        PortList::Ansi(ps) => ps.iter().map(|p| p.name.name.clone()).collect(),
        PortList::NonAnsi(names) => names.iter().map(|n| n.name.clone()).collect(),
        _ => Vec::new(),
    }
}

/// Which ports of a module are inputs, parallel to `ai_module_port_names`.
/// §23.2.2.3: an ANSI port without a direction has that of the one before it,
/// and the first is an inout.
pub(super) fn ai_module_input_ports(def: &Definition) -> Vec<bool> {
    use crate::ast::types::PortDirection::Input;
    match def.ports() {
        PortList::Ansi(ps) => ps
            .iter()
            .scan(false, |input, p| {
                if let Some(direction) = &p.direction {
                    *input = matches!(direction, Input);
                }
                Some(*input)
            })
            .collect(),
        PortList::NonAnsi(names) => {
            let inputs: HashSet<&str> = def
                .items()
                .iter()
                .filter_map(|item| match item {
                    ModuleItem::PortDeclaration(pd) if matches!(pd.direction, Input) => {
                        Some(&pd.declarators)
                    }
                    _ => None,
                })
                .flatten()
                .map(|d| d.name.name.as_str())
                .collect();
            names
                .iter()
                .map(|n| inputs.contains(n.name.as_str()))
                .collect()
        }
        _ => Vec::new(),
    }
}

pub(super) fn ai_module_port_shapes(
    def: &Definition,
    params: &HashMap<String, Value>,
) -> Vec<Vec<(i64, i64)>> {
    match def.ports() {
        PortList::Ansi(ps) => ps
            .iter()
            // §7.4.2: the formal's unpacked dimensions may live in the
            // typedef it is declared with (`input un_row_t p;`).
            .map(|p| {
                ai_decl_unpacked_dims(&p.dimensions, p.data_type.as_ref(), params)
                    .unwrap_or_default()
            })
            .collect(),
        // §23.2: the shapes come from the body's port declarations.
        PortList::NonAnsi(names) => {
            let by_name = ai_nonansi_port_decls(def);
            names
                .iter()
                .map(|n| match by_name.get(n.name.as_str()) {
                    Some((dt, dims)) => {
                        ai_decl_unpacked_dims(dims, Some(dt), params).unwrap_or_default()
                    }
                    None => Vec::new(),
                })
                .collect()
        }
        _ => Vec::new(),
    }
}

pub(super) fn ai_scan_signal_widths(
    items: &[ModuleItem],
    params: &HashMap<String, Value>,
    typedefs: &HashMap<String, u32>,
) -> HashMap<String, u32> {
    let mut m = HashMap::default();
    for item in items {
        match item {
            ModuleItem::PortDeclaration(pd) => {
                let w = resolve_type_width(&pd.data_type, Some(params), Some(typedefs)).max(1);
                for d in &pd.declarators {
                    m.insert(d.name.name.clone(), w);
                }
            }
            ModuleItem::NetDeclaration(nd) => {
                let w = resolve_type_width(&nd.data_type, Some(params), Some(typedefs)).max(1);
                for d in &nd.declarators {
                    if d.dimensions.is_empty() {
                        m.insert(d.name.name.clone(), w);
                    }
                }
            }
            ModuleItem::DataDeclaration(dd) => {
                let w = resolve_type_width(&dd.data_type, Some(params), Some(typedefs)).max(1);
                for d in &dd.declarators {
                    if d.dimensions.is_empty() {
                        m.insert(d.name.name.clone(), w);
                    }
                }
            }
            _ => {}
        }
    }
    m
}

/// §7.4: the packed dimensions (outermost first) and packed width of each
/// signal and port `items` declare; for an unpacked array, those of its
/// element. The dimensions are empty for a plain `[N:0]` vector.
pub(super) fn ai_scan_packed_shapes(
    items: &[ModuleItem],
    params: &HashMap<String, Value>,
    typedefs: &HashMap<String, u32>,
) -> HashMap<String, (Vec<(i64, i64)>, u32)> {
    let mut shapes = HashMap::default();
    let types = ai_tls_typedef_types();
    let mut note = |dt: &DataType, names: &mut dyn Iterator<Item = &Identifier>| {
        // §7.4: a typedef-based packed shape (`slab_t s;`,
        // `goop_t [0:3][0:3] a;`) only resolves through the typedef chain.
        let dims = ai_packed_full_dims(dt, params, &types).unwrap_or_default();
        let width = resolve_type_width(dt, Some(params), Some(typedefs)).max(1);
        for name in names {
            shapes.insert(name.name.clone(), (dims.clone(), width));
        }
    };
    for item in items {
        match item {
            ModuleItem::PortDeclaration(pd) => {
                note(&pd.data_type, &mut pd.declarators.iter().map(|d| &d.name))
            }
            ModuleItem::NetDeclaration(nd) => {
                note(&nd.data_type, &mut nd.declarators.iter().map(|d| &d.name))
            }
            ModuleItem::DataDeclaration(dd) => {
                note(&dd.data_type, &mut dd.declarators.iter().map(|d| &d.name))
            }
            _ => {}
        }
    }
    shapes
}

/// §7.2, §7.3: the declared types of the structures and unions among the
/// signals and ports of `items`, whose members a connection can name.
pub(super) fn ai_scan_struct_types(items: &[ModuleItem]) -> HashMap<String, DataType> {
    let mut structs = HashMap::default();
    let mut note = |dt: &DataType, names: &mut dyn Iterator<Item = &Identifier>| {
        if ai_is_struct(dt) {
            structs.extend(names.map(|name| (name.name.clone(), dt.clone())));
        }
    };
    for item in items {
        match item {
            ModuleItem::PortDeclaration(pd) => {
                note(&pd.data_type, &mut pd.declarators.iter().map(|d| &d.name))
            }
            ModuleItem::NetDeclaration(nd) => {
                note(&nd.data_type, &mut nd.declarators.iter().map(|d| &d.name))
            }
            ModuleItem::DataDeclaration(dd) => {
                note(&dd.data_type, &mut dd.declarators.iter().map(|d| &d.name))
            }
            _ => {}
        }
    }
    structs
}

pub(super) fn ai_is_struct(dt: &DataType) -> bool {
    TYPEDEF_SHAPES_TLS.with(|c| {
        matches!(
            resolve_typedef_chain(dt, &c.borrow().0),
            DataType::Struct(_)
        )
    })
}

pub(super) fn ai_scan_unpacked_shapes(
    items: &[ModuleItem],
    params: &HashMap<String, Value>,
) -> HashMap<String, Vec<(i64, i64)>> {
    let mut shapes = HashMap::default();
    fn note(
        name: &Identifier,
        dims: &[UnpackedDimension],
        dt: &DataType,
        params: &HashMap<String, Value>,
        shapes: &mut HashMap<String, Vec<(i64, i64)>>,
    ) {
        // §7.4.2: the unpacked dimensions may live in the typedef the
        // declaration spells (`un_arr_t a;`) rather than in the declarator.
        let Some(shape) = ai_decl_unpacked_dims(dims, Some(dt), params) else {
            return;
        };
        if !shape.is_empty() {
            shapes.insert(name.name.clone(), shape);
        }
    }
    for item in items {
        match item {
            ModuleItem::PortDeclaration(pd) => {
                for d in &pd.declarators {
                    note(&d.name, &d.dimensions, &pd.data_type, params, &mut shapes);
                }
            }
            ModuleItem::NetDeclaration(nd) => {
                for d in &nd.declarators {
                    note(&d.name, &d.dimensions, &nd.data_type, params, &mut shapes);
                }
            }
            ModuleItem::DataDeclaration(dd) => {
                for d in &dd.declarators {
                    note(&d.name, &d.dimensions, &dd.data_type, params, &mut shapes);
                }
            }
            _ => {}
        }
    }
    shapes
}

/// LRM §25.4: an interface actual may be written `instance.modport`
/// (`m u(bus.mp)`), selecting a modport VIEW of the instance. The modport
/// segment is not part of the instance path — inlined interface tasks are
/// keyed by the instance name (`bus.put`) and members resolve to `bus.<m>`,
/// so a stray `.mp` left in the interface_map strands both (task dispatch
/// falls through, member reads hit a phantom `bus.mp.<m>` signal). If the
/// last path segment names a modport of ANY interface definition, drop it.
/// §25.3.3: the interface INSTANCE that a port connection names, as the flat
/// path under which that instance is registered.
///
/// Four spellings have to land on the same answer: `b`, `b.mp`, `barr[0]` and
/// `barr[0].mp`. The element index arrives in one of TWO shapes — an `Index`
/// node, or folded into a path segment's `selects` (which is what happens when
/// a `.modport` follows it). Matching only a bare `Ident` and joining only the
/// segment NAMES missed both: an indexed connection inserted no mapping at all
/// and left the child's port unbound, while `barr[0].mp` silently collapsed to
/// `barr`, losing which element was meant.
pub(super) fn iface_conn_path(
    e: &Expression,
    params: &HashMap<String, Value>,
    definitions: &HashMap<String, Definition>,
) -> Option<String> {
    fn walk(e: &Expression, params: &HashMap<String, Value>) -> Option<String> {
        match &e.kind {
            ExprKind::Ident(bx_ident3) => { let hier = &**bx_ident3;
                let mut out = String::new();
                for (i, seg) in hier.path.iter().enumerate() {
                    if i > 0 {
                        out.push('.');
                    }
                    out.push_str(&seg.name.name);
                    for sel in &seg.selects {
                        let idx = const_eval_i64_with_params(sel, Some(params))?;
                        out.push_str(&format!("[{}]", idx));
                    }
                }
                Some(out)
            }
            ExprKind::RangeSelect(rs) if matches!(
                &**rs,
                RangeSelectData { kind: RangeKind::Constant, .. }
            ) => {
                let b = walk(&rs.expr, params)?;
                let l = const_eval_i64_with_params(&rs.left, Some(params))?;
                let r = const_eval_i64_with_params(&rs.right, Some(params))?;
                Some(format!("{}[{}:{}]", b, l, r))
            }
            ExprKind::Index { expr: base, index } => {
                let b = walk(base, params)?;
                let idx = const_eval_i64_with_params(index, Some(params))?;
                Some(format!("{}[{}]", b, idx))
            }
            // `r[0].snk` can also arrive as a MemberAccess over the index
            // rather than as one Ident whose segment carries the select.
            ExprKind::MemberAccess(bx_member_access1) => {let (base, member) = (&bx_member_access1.expr, &bx_member_access1.member);
                let b = walk(base, params)?;
                Some(format!("{}.{}", b, member.name))
            }
            ExprKind::Paren(inner) => walk(inner, params),
            _ => None,
        }
    }
    walk(e, params).map(|full| strip_modport_suffix(&full, definitions))
}

/// §25.5.4: the modport an interface connection actual selects
/// (`ua(i.A)`), when it names one. The bound instance path strips it
/// (`iface_conn_path`), but a modport expression member's identity needs
/// it: two modports may reuse one member name for different expressions.
pub(super) fn iface_conn_modport(
    e: &Expression,
    definitions: &HashMap<String, Definition>,
) -> Option<String> {
    let last = match &e.kind {
        ExprKind::Ident(h) if h.path.len() >= 2 => h.path.last()?.name.name.clone(),
        ExprKind::MemberAccess(m) => m.member.name.clone(),
        ExprKind::Paren(inner) => return iface_conn_modport(inner, definitions),
        _ => return None,
    };
    let is_modport = definitions.values().any(|def| {
        matches!(def, Definition::Interface(idef) if idef.items.iter().any(|item| {
            matches!(item, ModuleItem::ModportDeclaration(md)
                if md.items.iter().any(|mp| mp.name.name == last))
        }))
    });
    is_modport.then_some(last)
}

fn strip_modport_suffix(full_path: &str, definitions: &HashMap<String, Definition>) -> String {
    let Some((head, last)) = full_path.rsplit_once('.') else {
        return full_path.to_string();
    };
    let is_modport = definitions.values().any(|def| {
        if let Definition::Interface(idef) = def {
            idef.items.iter().any(|item| {
                if let ModuleItem::ModportDeclaration(md) = item {
                    md.items.iter().any(|mp| mp.name.name == last)
                } else {
                    false
                }
            })
        } else {
            false
        }
    });
    if is_modport {
        head.to_string()
    } else {
        full_path.to_string()
    }
}

#[cfg(test)]
mod generated_instance_tests {
    use super::*;

    /// §27.4: instance expansion retains negative genvars and terminates
    /// descending loops at zero, just like direct generate elaboration.
    #[test]
    fn signed_genvar_instance_expansion() {
        for (loop_header, expected) in [
            (
                "g=-2;g<1;g++",
                vec!["bank[-2].m", "bank[-1].m", "bank[0].m"],
            ),
            (
                "g=1;g>=-1;g--",
                vec!["bank[1].m", "bank[0].m", "bank[-1].m"],
            ),
        ] {
            let result = sv_parser::parse(&format!(
                "module top; for(genvar {loop_header}) begin: bank mem m(); end endmodule"
            ));
            assert!(result.errors.is_empty(), "{:?}", result.errors);
            let mut descs = result.source.descriptions;
            crate::scope_tree::build_design(&mut descs);
            let crate::ast::Description::Module(module) = &descs[0] else {
                panic!("missing top");
            };
            let items = collect_effective_items(&module.items, &HashMap::default()).unwrap();
            let names: Vec<_> = items
                .iter()
                .flat_map(|item| match item {
                    ModuleItem::ModuleInstantiation(mi) => mi
                        .instances
                        .iter()
                        .map(|i| i.name.name.as_str())
                        .collect::<Vec<_>>(),
                    _ => Vec::new(),
                })
                .collect();
            assert_eq!(names, expected);
        }
    }
}
