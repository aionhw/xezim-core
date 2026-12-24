//! §11.4.11: conditionals of whole unpacked arrays in continuous assignments.
//!
//! `assign dst = sel ? a : b;` has no signal to drive: an array's elements are
//! the signals. Each element gets a driver of its own, so a net keeps one
//! driver per element, and each predicate gets a hidden net, so it is
//! evaluated once however many elements read it.

use super::*;

/// A conditional of arrays, its predicates and its sources by index.
enum Choice {
    Source(usize),
    Select(usize, Box<Choice>, Box<Choice>),
}

/// The predicates above a source or a nested conditional, outermost first,
/// each with whether its first operand was taken.
type Path = Vec<(usize, bool)>;

#[derive(Default)]
struct Conditional<'e> {
    predicates: Vec<(&'e Expression, Path)>,
    sources: Vec<(&'e Expression, Path)>,
}

impl<'e> Conditional<'e> {
    fn collect(&mut self, e: &'e Expression, path: &mut Path) -> Choice {
        let e = peel_parens(e);
        let ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } = &e.kind
        else {
            self.sources.push((e, path.clone()));
            return Choice::Source(self.sources.len() - 1);
        };
        let at = self.predicates.len();
        self.predicates.push((condition, path.clone()));
        let mut arm = |e: &'e Expression, taken| {
            path.push((at, taken));
            let choice = self.collect(e, path);
            path.pop();
            Box::new(choice)
        };
        let (first, second) = (arm(then_expr, true), arm(else_expr, false));
        Choice::Select(at, first, second)
    }
}

fn binary(op: BinaryOp, left: Expression, right: Expression) -> Expression {
    let span = left.span;
    Expression::new(
        ExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        span,
    )
}

fn conditional(condition: Expression, first: Expression, second: Expression) -> Expression {
    let span = condition.span;
    Expression::new(
        ExprKind::Conditional {
            condition: Box::new(condition),
            then_expr: Box::new(first),
            else_expr: Box::new(second),
        },
        span,
    )
}

fn all(tests: impl IntoIterator<Item = Expression>) -> Option<Expression> {
    tests.into_iter().reduce(|a, b| binary(BinaryOp::LogAnd, a, b))
}

fn any(tests: impl IntoIterator<Item = Expression>) -> Option<Expression> {
    tests.into_iter().reduce(|a, b| binary(BinaryOp::LogOr, a, b))
}

/// The hidden nets that hold the predicates of one conditional.
struct Selectors {
    names: Vec<String>,
    span: Span,
}

impl Selectors {
    fn read(&self, i: usize) -> Expression {
        let mut e = make_ident_expr(&self.names[i]);
        e.span = self.span;
        e
    }

    fn is(&self, i: usize, op: BinaryOp, bit: &str) -> Expression {
        binary(op, self.read(i), bit_lit(bit, self.span))
    }

    /// Predicate `i` does not rule the operand out: it selects it, or is
    /// unknown and selects both (§11.4.11).
    fn allows(&self, &(i, taken): &(usize, bool)) -> Expression {
        self.is(i, BinaryOp::CaseNeq, if taken { "0" } else { "1" })
    }

    /// The sources at the end of `path` are among those selected.
    fn reached(&self, path: &Path) -> Option<Expression> {
        all(path.iter().map(|step| self.allows(step)))
    }

    /// The selected one of the sources' values. When unknown predicates select
    /// several, this is their merge if `merge`, and the first one otherwise.
    fn selected(
        &self,
        choice: &Choice,
        merge: bool,
        value: &dyn Fn(usize) -> Expression,
    ) -> Expression {
        match choice {
            Choice::Source(i) => value(*i),
            Choice::Select(i, first, second) => conditional(
                if merge { self.read(*i) } else { self.is(*i, BinaryOp::CaseNeq, "0") },
                self.selected(first, merge, value),
                self.selected(second, merge, value),
            ),
        }
    }
}

/// The unpacked array `lhs` names all or part of, when its size is fixed, and
/// how many of its dimensions `lhs` indexes.
fn array_target(elab: &ElaboratedModule, lhs: &Expression) -> Option<(String, usize)> {
    let mut base = match &lhs.kind {
        ExprKind::RangeSelect(sel) => &sel.expr,
        _ => lhs,
    };
    let mut indexed = 0;
    while let ExprKind::Index { expr, .. } = &base.kind {
        base = expr;
        indexed += 1;
    }
    let name = whole_net_ident_name(base)?;
    let (dims, _) = fixed_array_shape(elab, &name)?;
    (indexed < dims.len()).then_some((name, indexed))
}

/// The type of a scalar element of array `name`: a vector of its elaborated
/// width when integral, since the declared one may name a parameter of its
/// instance.
fn scalar_type(elab: &ElaboratedModule, name: &str) -> Option<DataType> {
    let (_, width) = fixed_array_shape(elab, name)?;
    let Some(ty) = elab.var_decl_types.get(name) else {
        return Some(vector_type(width, false, false));
    };
    let ty = resolve_typedef_chain(ty, &elab.typedef_types);
    Some(if !merges(elab, ty) {
        ty.clone()
    } else {
        let signed = is_type_signed_resolved(ty, &elab.typedef_types);
        vector_type(width, signed, is_type_two_state_resolved(ty, &elab.typedef_types))
    })
}

/// `ty` is a class, chandle, event or interface handle.
fn is_handle(elab: &ElaboratedModule, ty: &DataType) -> bool {
    matches!(
        resolve_typedef_chain(ty, &elab.typedef_types),
        DataType::Simple {
            kind: SimpleType::Chandle | SimpleType::Event,
            ..
        } | DataType::Interface { .. }
            | DataType::TypeReference { .. }
            | DataType::Void(_)
    )
}

/// An unknown predicate merges values of `ty` bit by bit (Table 11-20): the
/// result is fully known only if they are equal.
fn merges(elab: &ElaboratedModule, ty: &DataType) -> bool {
    let ty = resolve_typedef_chain(ty, &elab.typedef_types);
    !is_handle(elab, ty)
        && !matches!(ty, DataType::Real { .. } | DataType::Simple { .. })
        && !matches!(ty, DataType::Struct(su) if !su.packed)
}

/// `value`, an item of an assignment pattern or a concatenation, converted to
/// the element type as an assignment to the element would (§10.9.1).
fn element_value(
    elab: &ElaboratedModule,
    value: Expression,
    declared: Option<&DataType>,
    ty: &DataType,
) -> Expression {
    let span = value.span;
    match (&value.kind, declared) {
        (ExprKind::TypedPattern { .. }, _) => value,
        (ExprKind::AssignmentPattern(_), Some(declared)) => Expression::new(
            ExprKind::TypedPattern {
                ty: Box::new(declared.clone()),
                pattern: Box::new(value),
            },
            span,
        ),
        _ if is_handle(elab, ty) => value,
        _ => {
            let target = Expression::new(ExprKind::TypeLiteral(Box::new(ty.clone())), span);
            make_syscall("$__xz_type_cast", vec![target, value], span)
        }
    }
}

/// A target of one driver, and its scalar values by source.
struct Cell {
    target: Expression,
    /// Its index in the outermost dimension assigned.
    element: i64,
    /// The pattern of an unpacked structure its values belong in.
    shape: Expression,
    values: Vec<Vec<Expression>>,
}

/// The drivers `ca` stands for when it assigns a conditional of arrays: the
/// predicates' first, then the elements'. Hidden nets are numbered from
/// `serial`.
///
/// When unknown predicates select several sources, an element keeps a value
/// they all share and takes its type's default otherwise (Table 7-1), never a
/// merge of their bits. An element is all that is below the outermost
/// dimension: a row or a structure matches as a whole.
fn conditional_drivers(
    elab: &ElaboratedModule,
    ca: &ContinuousAssignment,
    serial: usize,
) -> Option<(Vec<String>, Vec<ContinuousAssignment>)> {
    let (lhs, rhs) = (ca.lhs_expr(), ca.rhs_expr());
    let span = rhs.span;
    let (name, indexed) = array_target(elab, &lhs)?;
    let mut parts = Conditional::default();
    let choice = parts.collect(super::nettypes::unmarked_driver(&rhs)?, &mut Path::new());

    let declared = elab.var_decl_types.get(&name);
    let members = declared.and_then(|ty| match resolve_typedef_chain(ty, &elab.typedef_types) {
        DataType::Struct(su) if !su.packed && su.kind == StructUnionKind::Struct => {
            Some(struct_flat_members(su, &elab.typedef_unpacked_dims))
        }
        _ => None,
    });
    let mut leaf_types = Vec::new();
    if let Some(members) = &members {
        collect_flat_leaf_types(
            members,
            &elab.typedef_types,
            &elab.typedef_unpacked_dims,
            &elab.parameters,
            &mut leaf_types,
            0,
        );
    } else {
        leaf_types.push(scalar_type(elab, &name)?);
    }
    let default = |ty: &DataType| {
        if is_handle(elab, ty) {
            return Expression::new(ExprKind::Null, span);
        }
        let (types, params) = (&elab.typedef_types, &elab.parameters);
        unpacked_struct_leaf_default(ty, types, params, Some(elab), span)
    };

    let mut cells: Vec<Cell> = Vec::new();
    let mut order: HashMap<Vec<i64>, usize> = HashMap::default();
    for (n, (source, _)) in parts.sources.iter().enumerate() {
        let items = !matches!(
            source.kind,
            ExprKind::Ident(_) | ExprKind::Index { .. } | ExprKind::RangeSelect(_)
        );
        let drivers = fixed_array_assign_parts(elab, &lhs, source, 0).or_else(|| {
            let driver = ContinuousAssignment::plain((*lhs).clone(), (*source).clone());
            element_array_assign_parts(&driver, elab)
        })?;
        for part in drivers {
            let target = part.lhs_expr().into_owned();
            let (_, indices) = fixed_array_indices(elab, &target)?;
            let mut value = part.rhs_expr().into_owned();
            if let Some(members) = &members {
                value = struct_expr_to_pattern(&value, members, "", elab, 0);
            } else if items {
                value = element_value(elab, value, declared, &leaf_types[0]);
            }
            let mut leaves = Vec::new();
            collect_pattern_leaves(&value, &mut leaves);
            if leaves.len() != leaf_types.len() {
                return None;
            }
            if n == 0 {
                let element = *indices.get(indexed)?;
                order.insert(indices, cells.len());
                cells.push(Cell {
                    target,
                    element,
                    shape: value,
                    values: vec![leaves],
                });
            } else {
                cells[*order.get(&indices)?].values.push(leaves);
            }
        }
        if cells.iter().any(|cell| cell.values.len() != n + 1) {
            return None;
        }
    }

    let mut selectors = Selectors {
        names: Vec::new(),
        span,
    };
    let mut out: Vec<ContinuousAssignment> = Vec::new();
    // §5.6. Generated signals must never replace a user identifier.
    let mut next = serial;
    let mut hide = |selectors: &mut Selectors, value: Expression, out: &mut Vec<_>| {
        let i = selectors.names.len();
        loop {
            let candidate = format!("{name}$arraysel{next}");
            next += 1;
            if !elab.signals.contains_key(&candidate) && !elab.arrays.contains_key(&candidate) {
                selectors.names.push(candidate);
                break;
            }
        }
        let mut target = selectors.read(i);
        target.span = lhs.span;
        out.push(ContinuousAssignment::plain_scoped(target, value, ca.rhs_parent_scoped()));
        i
    };
    let bit = |b| bit_lit(b, span);
    for (predicate, path) in &parts.predicates {
        let mut value = conditional((*predicate).clone(), bit("1"), bit("0"));
        // A nested predicate is not evaluated when its operand is not.
        if let Some(reached) = selectors.reached(path) {
            value = conditional(reached, value, bit("0"));
        }
        hide(&mut selectors, value, &mut out);
    }
    let unknown = |i| selectors.is(i, BinaryOp::CaseEq, "x");
    let ambiguous = any((0..parts.predicates.len()).map(unknown))?;
    for element in cells.chunk_by(|a, b| a.element == b.element) {
        let mut leaves = Vec::new();
        for cell in element {
            for (leaf, ty) in leaf_types.iter().enumerate() {
                let merge = merges(elab, ty);
                let value = move |i: usize| cell.values[i][leaf].clone();
                leaves.push((merge, value, selectors.selected(&choice, merge, &value)));
            }
        }
        let differs = any(leaves.iter().flat_map(|(merge, value, selected)| {
            if *merge {
                let known = Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::BitXor,
                        operand: Box::new(selected.clone()),
                    },
                    span,
                );
                return vec![binary(BinaryOp::CaseEq, known, bit("x"))];
            }
            let differs = |(i, (_, path)): (usize, &(&Expression, Path))| {
                let equal = binary(BinaryOp::Eq, value(i), selected.clone());
                all(selectors.reached(path).into_iter().chain([binary(
                    BinaryOp::CaseNeq,
                    equal,
                    bit("1"),
                )]))
            };
            // The first source is the selected one whenever it is reached.
            parts.sources.iter().enumerate().skip(1).filter_map(differs).collect()
        }))?;
        let mut mixed = binary(BinaryOp::LogAnd, ambiguous.clone(), differs);
        if leaves.len() > 1 {
            let i = hide(&mut selectors, mixed, &mut out);
            mixed = selectors.read(i);
        }
        let mut values = leaves
            .into_iter()
            .zip(leaf_types.iter().cycle())
            .map(|((_, _, selected), ty)| conditional(mixed.clone(), default(ty), selected))
            .collect::<Vec<_>>()
            .into_iter();
        for cell in element {
            let value = rebuild_pattern_tree(&cell.shape, &mut values);
            // §10.3.4. Only the element drivers inherit the strength.
            let value = match &rhs.kind {
                ExprKind::SystemCall(call) if super::nettypes::is_strength_marker(&call.name) => {
                    let mut marker = call.clone();
                    marker.args[0] = value;
                    Expression::new(ExprKind::SystemCall(marker), span)
                }
                _ => value,
            };
            out.push(ContinuousAssignment::with_same_metadata(cell.target.clone(), value, ca));
        }
    }
    Some((selectors.names, out))
}

/// §11.4.11, §7.6, §10.3: give every element of `assign dst = sel ? a : b;`
/// over unpacked arrays its own driver. Runs once the design is inlined, and
/// before the passes that count and resolve an element's drivers.
pub fn lower_array_conditionals(elab: &mut ElaboratedModule) {
    if elab.arrays.is_empty() && elab.unpacked_decl_dims.is_empty() {
        return;
    }
    let selects = |e: &Expression| super::nettypes::unmarked_driver(e)
        .is_some_and(|v| matches!(peel_parens(v).kind, ExprKind::Conditional { .. }));
    if elab.pending_cont_assign.iter().any(|p| selects(&p.rhs_source)) {
        for p in std::mem::take(&mut elab.pending_cont_assign) {
            if selects(&p.rhs_source) && array_target(elab, &p.materialize_lhs()).is_some() {
                let ca = p.materialize(&elab.parameters);
                elab.continuous_assigns.push(ca);
            } else {
                elab.pending_cont_assign.push(p);
            }
        }
    }
    let selects = |ca: &ContinuousAssignment| ca.as_full().is_some_and(|f| selects(&f.rhs));
    if !elab.continuous_assigns.iter().any(selects) {
        return;
    }
    let mut serial = 0;
    for ca in std::mem::take(&mut elab.continuous_assigns) {
        let lowered = selects(&ca).then(|| conditional_drivers(elab, &ca, serial)).flatten();
        let Some((names, drivers)) = lowered else {
            elab.continuous_assigns.push(ca);
            continue;
        };
        serial += names.len();
        for name in names {
            let signal = Signal {
                name: name.clone().into(),
                width: 1,
                is_signed: false,
                is_real: false,
                is_const: false,
                direction: None,
                value: Value::all_z(1).into(),
                type_name: None,
            };
            elab.nets.insert(name.clone());
            elab.signals.insert(name, signal);
        }
        elab.continuous_assigns.extend(drivers);
    }
}
