use super::*;

/// IEEE 1800-2017 §28.8. A bidirectional switch is not a one-directional
/// assign: both terminals settle to the resolution of BOTH sides' drivers when
/// the switch conducts, and keep their own driver when it does not.
///
/// Rewrite each terminal's own continuous drivers into a single bridged assign:
///
/// ```text
/// assign a = $__tranif(own_a, own_b, ctl, active);
/// assign b = $__tranif(own_b, own_a, ctl, active);
/// ```
///
/// `$__tranif` resolves the two sides when the switch conducts (`z` yields to a
/// driven value; conflicting values give `x`), passes the terminal's own value
/// through when it does not, and gives `x` per differing bit when the control
/// is unknown. An unconditional `tran` always conducts.
///
/// Only terminals that are plain (possibly dotted) names are handled; a switch
/// whose terminal is an expression is left unconnected, as before.
/// IEEE 1800-2017 §6.6.1: a NET with more than one continuous driver takes the
/// wired-net resolution of all of them, not whichever assign happened to run
/// last. Fold the drivers of each such net into a single `$__wres` chain.
///
/// Only whole-net drivers (`assign w = ...`) participate; a driver of a slice
/// (`assign w[3:0] = ...`) is left alone, and variables are untouched — they
/// legitimately have one driver.
/// Elaboration-time evaluation of a call to a SIMPLE user function over
/// constant arguments (IEEE 1800-2017 §13.4.3 constant functions): the usual
/// `LOG2`/ceil-log style helpers that size ports and parameters. Interprets
/// blocking assigns, if/else, for/while (bounded), and return over a locals
/// map; anything else (waits, tasks, hierarchical refs) bails to None. A
/// parameter initializer that calls one of these used to be DEFERRED with
/// value 0 — every dependent parameter and port width then wrapped
/// (`LOG_X - 6` → 4294967290) and whole buses collapsed to 1 bit.
/// §10.9.1, §13.5: a pattern actual of an unpacked-array formal, packed as
/// `eval_const_user_function` reads it (`array_params::packed` order).
fn const_fn_array_pattern_actual<P: ParamLookup>(
    port: &crate::ast::decl::FunctionPort,
    expr: &Expression,
    params: Option<&P>,
    elab: &ElaboratedModule,
) -> Option<Value> {
    fn leaves<P: ParamLookup>(
        e: &Expression,
        dims: &[Vec<i64>],
        elem: &Value,
        env: &P,
        out: &mut Vec<Value>,
    ) -> Option<()> {
        let mut types = const_context::Types::default();
        let Some((dim, rest)) = dims.split_first() else {
            let v = eval_const_expr_val_inner(e, env, &mut types);
            let mut v = if v.is_real {
                real_to_integral(v.to_f64(), elem.width)
            } else {
                v.resize_for_assign(elem.width)
            };
            v.is_signed = elem.is_signed;
            out.push(v);
            return Some(());
        };
        let ExprKind::AssignmentPattern(items) = &e.kind else {
            return None;
        };
        let mut ordered = items.iter().filter_map(|it| match it {
            AssignmentPatternItem::Ordered(v) => Some(v),
            _ => None,
        });
        let default = items.iter().find_map(|it| match it {
            AssignmentPatternItem::Default(v) => Some(v),
            _ => None,
        });
        if items.len() > dim.len() + usize::from(default.is_some()) {
            return None;
        }
        // §10.9.1: a key names the declared index, not the storage offset.
        let mut keyed = HashMap::default();
        for item in items {
            if let AssignmentPatternItem::Keyed(key, value) = item {
                let index = eval_const_expr_val_inner(key, env, &mut types).to_i64()?;
                if !dim.contains(&index) || keyed.insert(index, value).is_some() {
                    return None;
                }
            }
        }
        for index in dim {
            match keyed.get(index).copied().or_else(|| ordered.next()) {
                Some(item) => leaves(item, rest, elem, env, out)?,
                None => {
                    let item = default?;
                    if matches!(item.kind, ExprKind::AssignmentPattern(_)) {
                        leaves(item, rest, elem, env, out)?;
                    } else {
                        for _ in 0..rest.iter().map(Vec::len).product::<usize>() {
                            leaves(item, &[], elem, env, out)?;
                        }
                    }
                }
            }
        }
        Some(())
    }
    let empty = HashMap::default();
    let snapshot = params.map(ParamLookup::to_hashmap);
    let geom = ParamEnv::Overlay {
        base: &elab.parameters,
        top: snapshot.as_deref().unwrap_or(&empty),
    };
    let (dims, width, signed) =
        const_fn_array_shape(&port.data_type, &port.dimensions, &geom, elab)?;
    let mut elem = Value::zero(width);
    elem.is_signed = signed;
    let mut out = Vec::new();
    leaves(expr, &dims, &elem, &geom, &mut out)?;
    Some(Value::concat_refs(out.iter()))
}

/// §13.3 / §10.7: an integral formal provides the assignment context for
/// its actual expression, before the function body sees its converted value.
/// A pattern actual (`pick('{b: 7, a: 5})`) of a packed-struct formal,
/// packed by the formal's type (the instance's own types first). `None` for
/// any other actual or formal. `owner` is the package of `fd`, and `foreign`
/// tells that `fd` is a `$unit` function.
pub(super) fn const_fn_struct_pattern_actual<P: ParamLookup>(
    fd: &FunctionDeclaration,
    index: usize,
    expr: &Expression,
    params: Option<&P>,
    elab: &ElaboratedModule,
    owner: &Option<String>,
    foreign: bool,
) -> Option<Value> {
    if !matches!(expr.kind, ExprKind::AssignmentPattern(_)) {
        return None;
    }
    let port = fd.ports.get(index)?;
    let inlined = inline_instance_typedefs(&port.data_type);
    let empty = HashMap::default();
    let snapshot = params.map(ParamLookup::to_hashmap);
    let base = snapshot.as_deref().unwrap_or(&empty);
    let (typedefs, types) = (&elab.typedefs, &elab.typedef_types);
    let geom = ParamEnv::Overlay {
        base: &elab.parameters,
        top: base,
    };
    // §10.9.1: every element of an array of structures, for a function that
    // is evaluated with such arrays. That and the bounds are read in the
    // function's scope (§26.3), as its call is, and the pattern in this one.
    let prev_owner = CONST_FN_PACKAGE.replace(owner.clone());
    let prev_in_unit = CONST_FN_IN_UNIT.replace(foreign);
    let arrays = struct_arrays_apply(fd, geom, elab);
    let whole = (arrays && is_struct_array_type(&port.data_type, elab)).then(|| {
        let mut whole = whole_type(&port.data_type, elab);
        literal_bounds(&mut whole, geom);
        whole
    });
    CONST_FN_IN_UNIT.set(prev_in_unit);
    CONST_FN_PACKAGE.set(prev_owner);
    let prev = CONST_FN_PATTERN_ACTUAL.replace(arrays);
    let value = const_fn_array_pattern_actual(port, expr, params, elab).or_else(|| match &whole {
        _ if !port.dimensions.is_empty() => None,
        Some(whole) => pack_packed_array_const_value(whole, expr, base, typedefs, types),
        None => {
            let dt = inlined.as_ref().unwrap_or(&port.data_type);
            pack_struct_const_value(dt, expr, base, typedefs, types)
        }
    });
    CONST_FN_PATTERN_ACTUAL.set(prev);
    value
}

pub(super) fn const_function_actual<P: ParamLookup>(
    port: Option<&crate::ast::decl::FunctionPort>,
    expr: &Expression,
    params: Option<&P>,
    elab: &ElaboratedModule,
) -> Value {
    let value = match params {
        Some(p) => eval_const_expr_val_inner(expr, p, &mut const_context::Types::default()),
        None => {
            let empty = HashMap::default();
            eval_const_expr_val(expr, &empty)
        }
    };
    // §7.4.2: an unpacked-array formal carries the PACKED whole of its
    // actual (`array_params::packed` order); no integral conversion applies.
    if port.is_some_and(|p| {
        !p.dimensions.is_empty() || typedef_array_dims(&p.data_type, elab).is_some()
    }) {
        // An array local of a function being evaluated has only elements.
        if let ExprKind::Ident(h) = &expr.kind
            && let [name] = h.path.as_slice()
            && name.selects.is_empty()
            && let Some(p) = params
            && let Some((nd, _, _)) =
                CONST_FN_ARRAY_LOCALS.with(|c| c.borrow().get(&name.name.name).cloned())
        {
            let elements: Option<Vec<&Value>> = const_fn_array_tuples(&nd)
                .iter()
                .map(|t| p.get(&const_fn_array_key(&name.name.name, t)))
                .collect();
            if let Some(elements) = elements {
                return Value::concat_refs(elements.into_iter());
            }
        }
        return value;
    }
    if let Some(port) = port.filter(|p| p.dimensions.is_empty()) {
        let converted = match params {
            Some(p) => value_as_type(&port.data_type, &value, expr, p, elab),
            None => value_as_type(&port.data_type, &value, expr, &HashMap::default(), elab),
        };
        return converted.unwrap_or(value);
    }
    value
}

/// `value`, which `expr` has in `scope`, converted to the type `dt` (§10.7).
/// None when that is no integral type (`param_integral_target`). The scope is
/// read where it is: this runs for each actual of a call, and the scope can
/// hold every parameter of a design.
fn value_as_type<P: ParamLookup>(
    dt: &DataType,
    value: &Value,
    expr: &Expression,
    scope: &P,
    elab: &ElaboratedModule,
) -> Option<Value> {
    let (typedefs, types) = (&elab.typedefs, &elab.typedef_types);
    let target = param_integral_target(dt, &HashMap::default(), scope, typedefs, types)?;
    Some(convert_param_value(value, Some(expr), scope, target))
}

/// §6.18, §7.2.1: `dt` with each unqualified reference to a type the
/// instance declares in its body (`local`) replaced by that type's
/// declaration, through typedefs of typedefs and struct members. Those
/// types reach the design-wide `typedef_types` only once the instance's
/// constants are settled, and that table keeps the last same-named
/// declaration of any module, so a layout built from it while the first
/// instance folds its constants found no struct (#680). A reference with
/// packed dimensions is inlined for a struct (the dimensions go to it) and a
/// packed vector (outer dimensions first). `None` when nothing is replaced.
pub(super) fn inline_body_typedefs(
    dt: &DataType,
    local: &HashMap<String, DataType>,
) -> Option<DataType> {
    fn go(dt: &DataType, local: &HashMap<String, DataType>, depth: u32) -> Option<DataType> {
        if depth > 16 {
            return None;
        }
        match dt {
            DataType::TypeReference {
                name,
                dimensions,
                type_args,
                ..
            } if name.scopes.is_empty() && type_args.is_empty() => {
                let decl = local.get(&name.name.name)?;
                let decl = go(decl, local, depth + 1).unwrap_or_else(|| decl.clone());
                if dimensions.is_empty() {
                    return Some(decl);
                }
                match decl {
                    DataType::Struct(mut su) if su.packed => {
                        let mut dims = dimensions.clone();
                        dims.extend(su.dimensions);
                        su.dimensions = dims;
                        Some(DataType::Struct(su))
                    }
                    DataType::IntegerVector {
                        kind,
                        signing,
                        dimensions: inner,
                        span,
                    } => {
                        let mut dims = dimensions.clone();
                        dims.extend(inner);
                        Some(DataType::IntegerVector {
                            kind,
                            signing,
                            dimensions: dims,
                            span,
                        })
                    }
                    _ => None,
                }
            }
            DataType::Struct(su) => {
                let mut changed = false;
                let members = su
                    .members
                    .iter()
                    .map(|m| match go(&m.data_type, local, depth + 1) {
                        Some(t) => {
                            changed = true;
                            crate::ast::types::StructMember {
                                data_type: t,
                                ..m.clone()
                            }
                        }
                        None => m.clone(),
                    })
                    .collect();
                changed.then(|| {
                    DataType::Struct(crate::ast::types::StructUnionType {
                        members,
                        ..su.clone()
                    })
                })
            }
            _ => None,
        }
    }
    if local.is_empty() {
        return None;
    }
    go(dt, local, 0)
}

/// `inline_body_typedefs` against the running instance's own types
/// (`CONST_FN_LOCAL_TYPES`), installed while its constants are folded.
pub(super) fn inline_instance_typedefs(dt: &DataType) -> Option<DataType> {
    CONST_FN_LOCAL_TYPES.with(|c| inline_body_typedefs(dt, c.borrow().as_ref()?))
}

/// Bare packed-struct names visible while folding one package or constant
/// function call. Restore their previous layouts on leaving that scope.
#[derive(Default)]
pub(super) struct ScopedStructLayouts {
    saved: Vec<(String, Option<Vec<(String, u32, u32)>>)>,
}

impl ScopedStructLayouts {
    pub(super) fn bind(
        &mut self,
        name: &str,
        dt: &DataType,
        params: &dyn ParamLookup,
        elab: &ElaboratedModule,
    ) {
        let inlined = inline_instance_typedefs(dt);
        let dt = inlined.as_ref().unwrap_or(dt);
        let qualified = qualify_const_fn_typedef(dt, elab);
        let dt = qualified.as_ref().unwrap_or(dt);
        let array = packed_struct_array_info_env(dt, params, &elab.typedef_types);
        let dt = array.as_ref().map_or(dt, |(_, elem)| elem);
        let Some(fields) = flatten_struct_fields(dt, params, &elab.typedefs, &elab.typedef_types)
        else {
            return;
        };
        self.bind_fields(name, fields);
    }

    pub(super) fn bind_fields(&mut self, name: &str, fields: Vec<(String, u32, u32)>) {
        let prev = STRUCT_FIELDS_TLS.with(|c| c.borrow_mut().insert(name.to_string(), fields));
        self.saved.push((name.to_string(), prev));
    }
}

impl Drop for ScopedStructLayouts {
    fn drop(&mut self) {
        STRUCT_FIELDS_TLS.with(|c| {
            let mut c = c.borrow_mut();
            for (name, prev) in self.saved.drain(..).rev() {
                match prev {
                    Some(fields) => c.insert(name, fields),
                    None => c.remove(&name),
                };
            }
        });
    }
}

/// Packed-array element geometry bound for one constant-function call.
/// `fmt_unit_types_t` is `unit_type_t [0:4]` (2-bit elements, index 0 at the
/// top) and `fmt_logic_t` is `logic [0:4]`. Without this, elaboration indexes
/// the formal as a bit vector from the LSB: `types[i] == MERGED` never hits,
/// and `cfg[0]` of a mask `5'b10000` reads 0. The merged opgroup is then not
/// generated and its ready stays undriven.
#[derive(Default)]
struct ConstFnPackedElems {
    saved_w: Vec<(String, Option<u32>)>,
    saved_msb: Vec<(String, bool)>,
    saved_low: Vec<(String, Option<i64>)>,
}

impl ConstFnPackedElems {
    pub(super) fn bind(
        &mut self,
        name: &str,
        dt: &DataType,
        params: &dyn ParamLookup,
        elab: &ElaboratedModule,
    ) {
        let inlined = inline_instance_typedefs(dt);
        let dt = inlined.as_ref().unwrap_or(dt);
        let qualified = qualify_const_fn_typedef(dt, elab);
        let dt = qualified.as_ref().unwrap_or(dt);
        // A variable without elements hides one of the caller of that name.
        let element = packed_outer_elem(dt, params, &elab.typedef_types);
        let (msb0, low) = element.map_or((false, 0), |(_, msb0, low)| (msb0, low));
        self.saved_low
            .push((name.to_string(), tls_register_elem_low(name, low)));
        let prev_w = PACKED_ELEM_W_TLS.with(|c| {
            let mut map = c.borrow_mut();
            match element {
                Some((ew, _, _)) => map.insert(name.to_string(), ew),
                None => map.remove(name),
            }
        });
        self.saved_w.push((name.to_string(), prev_w));
        let had_msb = PACKED_ELEM_MSB0_TLS.with(|c| c.borrow().contains(name));
        PACKED_ELEM_MSB0_TLS.with(|c| {
            if msb0 {
                c.borrow_mut().insert(name.to_string());
            } else {
                c.borrow_mut().remove(name);
            }
        });
        self.saved_msb.push((name.to_string(), had_msb));
    }
}

impl Drop for ConstFnPackedElems {
    fn drop(&mut self) {
        PACKED_ELEM_W_TLS.with(|c| {
            let mut map = c.borrow_mut();
            for (name, prev) in self.saved_w.drain(..).rev() {
                match prev {
                    Some(w) => {
                        map.insert(name, w);
                    }
                    None => {
                        map.remove(&name);
                    }
                }
            }
        });
        PACKED_ELEM_MSB0_TLS.with(|c| {
            let mut map = c.borrow_mut();
            for (name, had) in self.saved_msb.drain(..).rev() {
                if had {
                    map.insert(name);
                } else {
                    map.remove(&name);
                }
            }
        });
        for (name, prev) in self.saved_low.drain(..).rev() {
            tls_register_elem_low(&name, prev.unwrap_or(0));
        }
    }
}

/// A function formal's typedef, as declared in the package that owns the
/// function. The generate-if evaluator's shell does not import the name, so
/// `fmt_unit_types_t` is only present as `fpnew_pkg::fmt_unit_types_t`.
fn qualify_const_fn_typedef(dt: &DataType, elab: &ElaboratedModule) -> Option<DataType> {
    let pkg = CONST_FN_PACKAGE.with(|c| c.borrow().clone())?;
    let mut cur = dt.clone();
    for _ in 0..16 {
        let DataType::TypeReference { name, dimensions, .. } = &cur else {
            return Some(cur);
        };
        let base = if name.scopes.is_empty() {
            const_fn_package_typedef(&pkg, &name.name.name, elab)?
        } else {
            lookup_scoped_type(name, &elab.typedef_types)?
        };
        cur = type_param_subst::with_outer_packed_dims(base, dimensions)?;
    }
    None
}

/// `(low_bit, element_width)` of `name[idx]` when the name was bound as a
/// packed array. `None` keeps the plain bit-select.
fn const_fn_packed_slot(name: &str, width: u32, idx: u64) -> Option<(u32, u32)> {
    let (ew, msb0) = PACKED_ELEM_W_TLS.with(|widths| {
        let widths = widths.borrow();
        let ew = *widths.get(name)?;
        let msb0 = PACKED_ELEM_MSB0_TLS.with(|msb| msb.borrow().contains(name));
        Some((ew, msb0))
    })?;
    let low = PACKED_ELEM_LOW_TLS.with(|c| c.borrow().get(name).copied().unwrap_or(0));
    let lo = packed_elem_slot_lo(width, ew, msb0, low, idx as i64)?;
    Some((lo, ew))
}

thread_local! {
    /// Whether the constant function being evaluated reads and writes packed
    /// arrays of structures (`uses_struct_arrays`). None outside a function.
    static CONST_FN_STRUCT_ARRAYS: std::cell::Cell<Option<bool>> =
        const { std::cell::Cell::new(None) };
    /// The two-state variables of that function, when it does, and the
    /// two-state members (`k.b`) of its structures.
    static CONST_FN_TWO_STATE: std::cell::RefCell<HashSet<String>> =
        std::cell::RefCell::new(HashSet::default());
    /// Whether the outermost call has reached a function with such arrays.
    static CONST_FN_WITH_ARRAYS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Whether it has to be evaluated without them, as it was
    /// (`call_or_as_before`).
    static CONST_FN_AS_BEFORE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Whether a pattern outside of a function is read for a formal of one
    /// that is evaluated with such arrays (`two_state_item`).
    static CONST_FN_PATTERN_ACTUAL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `CONST_FN_STRUCT_ARRAYS` and `CONST_FN_TWO_STATE` for one call, and the
/// caller's values after it.
struct StructArraysCall {
    prev: Option<bool>,
    prev_two_state: HashSet<String>,
}

impl StructArraysCall {
    /// Called by a function without such arrays, a function with them gives
    /// what it gave before: mostly None, so that the constant is 0. With a
    /// value, the caller would be evaluated further, up to what this evaluator
    /// reads wrongly (`uses_struct_arrays`).
    fn enter(fd: &FunctionDeclaration, geom: ParamEnv, elab: &ElaboratedModule) -> Self {
        let arrays = struct_arrays_apply(fd, geom, elab);
        let mut two_state = HashSet::default();
        if arrays {
            CONST_FN_WITH_ARRAYS.set(true);
            for (name, dt) in declared_types(fd) {
                add_two_state(name, &dt, elab, &mut two_state);
            }
        }
        Self {
            prev: CONST_FN_STRUCT_ARRAYS.replace(Some(arrays)),
            prev_two_state: CONST_FN_TWO_STATE.replace(two_state),
        }
    }
}

impl Drop for StructArraysCall {
    fn drop(&mut self) {
        CONST_FN_STRUCT_ARRAYS.set(self.prev);
        CONST_FN_TWO_STATE.set(std::mem::take(&mut self.prev_two_state));
    }
}

/// §7.4.1, §13.4.3: whether `fd` has a packed array of structures that a
/// typedef names (`r_t [2:0]`, or a typedef of it) and only plain variables
/// (`plain_type`), of one type for each name (`one_type_per_name`).
/// `resolve_typedef_chain` ends at the structure, so such an array had the
/// storage of one element. A function with any other variable keeps that
/// storage and the value it gave: with the whole array it would be evaluated
/// further, up to what this evaluator reads wrongly.
fn uses_struct_arrays(fd: &FunctionDeclaration, geom: ParamEnv, elab: &ElaboratedModule) -> bool {
    let declared = declared_types(fd);
    let array = |dt: &DataType| {
        matches!(dt, DataType::TypeReference { .. }) && is_struct_array_type(dt, elab)
    };
    declared.iter().any(|(_, dt)| array(dt))
        && fd.ports.iter().all(|port| port.dimensions.is_empty())
        && declared
            .iter()
            .all(|(_, dt)| plain_type(dt, false, geom, elab))
        && one_type_per_name(&declared, geom, elab)
}

/// The name and the type of each declaration of `fd`: the formals, the
/// variables of every block and loop, and the result.
fn declared_types(fd: &FunctionDeclaration) -> Vec<(String, DataType)> {
    let formals = fd.ports.iter();
    let mut declared: Vec<_> = formals
        .map(|port| (port.name.name.clone(), port.data_type.clone()))
        .collect();
    for item in &fd.items {
        for_each_declaration(item, &mut |name, dt| {
            let index = DataType::IntegerAtom {
                kind: crate::ast::types::IntegerAtomType::Int,
                signing: None,
                span: crate::ast::Span::dummy(),
            };
            declared.push((name.to_string(), dt.unwrap_or(index)));
        });
    }
    declared.push((fd.name.name.name.clone(), fd.return_type.clone()));
    declared
}

/// Whether every declaration of a name has the same type (`type_shape`), as
/// `int i` of several loops has. This evaluator keeps one value, one layout
/// and one state for a name, so it cannot tell two such variables apart.
fn one_type_per_name(
    declared: &[(String, DataType)],
    geom: ParamEnv,
    elab: &ElaboratedModule,
) -> bool {
    let mut types: HashMap<&str, &DataType> = HashMap::default();
    declared
        .iter()
        .all(|(name, dt)| match types.insert(name, dt) {
            Some(other) => {
                let shape = type_shape(dt, geom, elab);
                shape.is_some() && shape == type_shape(other, geom, elab)
            }
            None => true,
        })
}

/// The kind, bounds, sign and state of a type of `plain_type`, with those of
/// its members, to compare it with another. `None` for any other type and
/// when a bound has no value here.
fn type_shape(dt: &DataType, geom: ParamEnv, elab: &ElaboratedModule) -> Option<String> {
    let whole = whole_type(dt, elab);
    let value = |e: &Expression| const_eval_i64_with_params_env(e, Some(&geom));
    let (kind, dimensions) = match &whole {
        DataType::IntegerVector { dimensions, .. } => ("vector".to_string(), &dimensions[..]),
        DataType::IntegerAtom { kind, .. } => (format!("{kind:?}"), &[][..]),
        DataType::Enum(e) => {
            let mut kind = "enum".to_string();
            if let Some(base) = &e.base_type {
                kind += &type_shape(base, geom, elab)?;
            }
            for m in &e.members {
                kind += &format!(" {} {:?}", m.name.name, m.init.as_ref().map(value));
            }
            (kind, &e.dimensions[..])
        }
        DataType::Struct(su) => {
            let mut kind = "struct".to_string();
            for m in &su.members {
                let names = m.declarators.iter().map(|d| d.name.name.as_str());
                let names = names.collect::<Vec<_>>();
                kind += &format!(" {names:?} {}", type_shape(&m.data_type, geom, elab)?);
            }
            (kind, &su.dimensions[..])
        }
        _ => return None,
    };
    let bounds = dimensions.iter().map(|dimension| match dimension {
        PackedDimension::Range { left, right, .. } => Some((value(left)?, value(right)?)),
        _ => None,
    });
    let bounds = bounds.collect::<Option<Vec<_>>>()?;
    let signed = is_type_signed_resolved(&whole, &elab.typedef_types);
    let two_state = is_type_two_state_resolved(&whole, &elab.typedef_types);
    Some(format!("({kind} {bounds:?} {signed} {two_state})"))
}

/// Add the variable `name` of type `dt` to `names` when it is two-state, and
/// the members of a structure that are (`CONST_FN_TWO_STATE`).
fn add_two_state(
    name: String,
    dt: &DataType,
    elab: &ElaboratedModule,
    names: &mut HashSet<String>,
) {
    let whole = whole_type(dt, elab);
    if let DataType::Struct(su) = &whole {
        for member in &su.members {
            for d in &member.declarators {
                let path = format!("{name}.{}", d.name.name);
                add_two_state(path, &member.data_type, elab, names);
            }
        }
    }
    if is_type_two_state_resolved(&whole, &elab.typedef_types) {
        names.insert(name);
    }
}

/// `value`, stored in the variable `name` or an element of it, or written to
/// or read from its member `path`. An x or z becomes 0 when that is two-state
/// (§6.11.2). A structure that also has four-state members is four-state as a
/// whole and converts only when a two-state member is written or read (§7.2.1).
pub(super) fn two_state_value(name: &str, path: &str, value: Value) -> Value {
    let two_state = |names: &HashSet<String>| match path {
        "" => names.contains(name),
        _ => names.contains(&format!("{name}.{path}")),
    };
    if value.has_xz() && CONST_FN_TWO_STATE.with_borrow(two_state) {
        value.to_two_state()
    } else {
        value
    }
}

/// `two_state_value` for an item of a pattern, for a member of type `dt`: in
/// a function with arrays of structures, or in an actual of a call of one.
pub(super) fn two_state_item(
    dt: &DataType,
    value: Value,
    types: &HashMap<String, DataType>,
) -> Value {
    let applies = || {
        let arrays = CONST_FN_STRUCT_ARRAYS.get();
        arrays.unwrap_or_else(|| CONST_FN_PATTERN_ACTUAL.get())
    };
    if value.has_xz() && applies() && is_type_two_state_resolved(dt, types) {
        value.to_two_state()
    } else {
        value
    }
}

/// Whether `value`, of type `dt`, has an x or z in a two-state member, or is
/// two-state itself. Only a function with arrays of structures converts such a
/// member when it is read (`two_state_value`), so one that returns the value or
/// passes it to a function without them is evaluated as it was
/// (`CONST_FN_AS_BEFORE`).
fn holds_two_state_x(
    dt: &DataType,
    value: &Value,
    geom: &dyn ParamLookup,
    elab: &ElaboratedModule,
) -> bool {
    if !value.has_xz() {
        return false;
    }
    let whole = whole_type(dt, elab);
    let mut held = is_type_two_state_resolved(&whole, &elab.typedef_types);
    if let DataType::Struct(su) = &whole {
        // From the least significant bit: the last member of the last element
        // (§7.2.1, §7.4.1).
        let members = su.members.iter().rev().flat_map(|m| {
            let width = resolve_type_width_env(&m.data_type, Some(&geom), Some(&elab.typedefs));
            m.declarators.iter().map(move |_| (&m.data_type, width))
        });
        let mut low = 0;
        for (dt, width) in members.cycle() {
            if held || width == 0 || low + width > value.width {
                break;
            }
            let bits = value.range_select((low + width - 1) as usize, low as usize);
            held = holds_two_state_x(dt, &bits, geom, elab);
            low += width;
        }
    }
    if held {
        CONST_FN_AS_BEFORE.set(true);
    }
    held
}

/// The value of a call, or of a member of one, that cannot be evaluated: 0. A
/// function with arrays of structures would give a wrong result with it and is
/// evaluated as it was (`CONST_FN_AS_BEFORE`).
pub(super) fn unread_value() -> Value {
    if in_struct_arrays_call() {
        CONST_FN_AS_BEFORE.set(true);
    }
    Value::zero(32)
}

/// The number of an index of a write or of an unpacked array. One with an x or
/// z selects nothing (§11.5.1), but its unknown bits are taken as 0, so that a
/// function with arrays of structures is evaluated as it was
/// (`CONST_FN_AS_BEFORE`).
fn index_value(index: Value) -> Option<i64> {
    if index.has_xz() && in_struct_arrays_call() {
        CONST_FN_AS_BEFORE.set(true);
    }
    index.to_i64()
}

/// The value of a call that `eval` evaluates with its actuals. When a function
/// with arrays of structures gives none, or cannot be sure of it
/// (`CONST_FN_AS_BEFORE`), the call is evaluated as it was, without them.
pub(super) fn call_or_as_before<T>(eval: impl Fn() -> Option<T>) -> Option<T> {
    if CONST_FN_STRUCT_ARRAYS.get().is_some() {
        return eval();
    }
    CONST_FN_WITH_ARRAYS.set(false);
    CONST_FN_AS_BEFORE.set(false);
    let value = eval();
    let with_arrays = CONST_FN_WITH_ARRAYS.replace(false);
    if !CONST_FN_AS_BEFORE.replace(false) && !(with_arrays && value.is_none()) {
        return value;
    }
    CONST_FN_STRUCT_ARRAYS.set(Some(false));
    let value = eval();
    CONST_FN_STRUCT_ARRAYS.set(None);
    value
}

/// Whether a call of `fd` from here is evaluated with arrays of structures
/// (`StructArraysCall::enter`).
fn struct_arrays_apply(fd: &FunctionDeclaration, geom: ParamEnv, elab: &ElaboratedModule) -> bool {
    CONST_FN_STRUCT_ARRAYS.get() != Some(false) && uses_struct_arrays(fd, geom, elab)
}

/// Whether the function being evaluated is one of `uses_struct_arrays`.
fn in_struct_arrays_call() -> bool {
    CONST_FN_STRUCT_ARRAYS.get() == Some(true)
}

fn is_struct_array_type(dt: &DataType, elab: &ElaboratedModule) -> bool {
    matches!(whole_type(dt, elab), DataType::Struct(su) if !su.dimensions.is_empty())
}

/// The declaration that a type's name stands for, with the packed dimensions
/// that the names on the way add.
fn whole_type(dt: &DataType, elab: &ElaboratedModule) -> DataType {
    let inlined = inline_instance_typedefs(dt);
    resolve_typedef_chain_packed(inlined.as_ref().unwrap_or(dt), &elab.typedef_types)
}

/// Make each bound of `dt`, and of the members of a structure, the number that
/// it has in the scope being evaluated. One without a value there stays.
fn literal_bounds(dt: &mut DataType, geom: ParamEnv) {
    let dimensions = match dt {
        DataType::Struct(su) => {
            for member in su.members.iter_mut() {
                literal_bounds(&mut member.data_type, geom);
            }
            &mut su.dimensions
        }
        DataType::Enum(e) => {
            if let Some(base) = e.base_type.as_mut() {
                literal_bounds(base, geom);
            }
            &mut e.dimensions
        }
        DataType::IntegerVector { dimensions, .. } | DataType::TypeReference { dimensions, .. } => {
            dimensions
        }
        _ => return,
    };
    for dimension in dimensions.iter_mut() {
        if let PackedDimension::Range { left, right, .. } = dimension {
            for end in [left, right] {
                if let Some(value) = const_eval_i64_with_params_env(end, Some(&geom)) {
                    end.kind = lsdd_literal(value);
                }
            }
        }
    }
}

/// Whether this evaluator reads a variable of type `dt`, or such a `member`
/// of a structure, as its declaration says. It does not when a member is
/// signed or an array, when a vector has more than one dimension or does not
/// end at 0, when a bound of an array has no value here (`$clog2(p::N)` in a
/// generate condition of an instance that does not name `p::N`), and when the
/// table of widths has another one than the declaration (a class's parameter
/// sizes the type).
fn plain_type(dt: &DataType, member: bool, geom: ParamEnv, elab: &ElaboratedModule) -> bool {
    use crate::ast::types::{Signing, StructUnionKind};
    let inlined = inline_instance_typedefs(dt);
    let dt = inlined.as_ref().unwrap_or(dt);
    let whole = resolve_typedef_chain_packed(dt, &elab.typedef_types);
    let value = |bound: &Expression| const_eval_i64_with_params_env(bound, Some(&geom));
    let ends_at_0 = |dimensions: &[PackedDimension]| match dimensions {
        [] => true,
        [PackedDimension::Range { right, .. }] => value(right) == Some(0),
        _ => false,
    };
    let has_bounds = |dimension: &PackedDimension| match dimension {
        PackedDimension::Range { left, right, .. } => {
            value(left).is_some() && value(right).is_some()
        }
        _ => false,
    };
    let plain = match &whole {
        DataType::IntegerAtom { signing, .. } => !member || *signing == Some(Signing::Unsigned),
        DataType::IntegerVector {
            signing,
            dimensions,
            ..
        } => !(member && *signing == Some(Signing::Signed)) && ends_at_0(dimensions),
        DataType::Enum(e) => {
            let base = e.base_type.as_deref();
            e.dimensions.is_empty()
                && base.map_or(!member, |base| plain_type(base, member, geom, elab))
        }
        DataType::Struct(su) => {
            matches!(su.kind, StructUnionKind::Struct)
                && su.packed
                && su.signing != Some(Signing::Signed)
                && su.dimensions.len() <= usize::from(!member)
                && su.dimensions.iter().all(has_bounds)
                && su.members.iter().all(|m| {
                    m.declarators.iter().all(|d| d.dimensions.is_empty())
                        && plain_type(&m.data_type, true, geom, elab)
                })
        }
        _ => false,
    };
    let width = |dt: &DataType| resolve_type_width_env(dt, Some(&geom), Some(&elab.typedefs));
    plain && width(dt) == width(&whole)
}

/// Whether the variable `name` is a packed array of structures with storage
/// for all its elements.
fn is_struct_array(name: &str, locals: &HashMap<String, Value>) -> bool {
    in_struct_arrays_call()
        && STRUCT_FIELDS_TLS.with(|c| c.borrow().contains_key(name))
        && PACKED_ELEM_W_TLS.with(|c| {
            let element = c.borrow().get(name).copied();
            element.is_some_and(|w| locals.get(name).is_some_and(|v| v.width >= w))
        })
}

/// The array and the index of a target `m[i]` with `m` a packed array of
/// structures (`is_struct_array`).
fn struct_element_target<'a>(
    target: &'a Expression,
    locals: &HashMap<String, Value>,
) -> Option<(&'a str, &'a Expression)> {
    let (array, index) = match &target.kind {
        ExprKind::Index { expr, index } => match &expr.kind {
            ExprKind::Ident(h) if h.path.len() == 1 && h.path[0].selects.is_empty() => {
                (h, &**index)
            }
            _ => return None,
        },
        ExprKind::Ident(h) if h.path.len() == 1 && h.path[0].selects.len() == 1 => {
            (h, &h.path[0].selects[0])
        }
        _ => return None,
    };
    let name = array.path[0].name.name.as_str();
    is_struct_array(name, locals).then_some((name, index))
}

/// `s.a.b` as an assignment target — `MemberAccess` chains, or the dotted
/// `Ident` path the parser also produces — split into the root variable and
/// the dotted field path the struct layout table keys on. `None` for anything
/// with a select along the way.
fn const_fn_member_target(target: &Expression) -> Option<(String, String)> {
    match &target.kind {
        ExprKind::Ident(bx_ident)
            if (&**bx_ident).path.len() >= 2 && (&**bx_ident).path.iter().all(|s| s.selects.is_empty()) =>
        { let h = &**bx_ident;
            let field = h.path[1..]
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join(".");
            Some((h.path[0].name.name.clone(), field))
        }
        ExprKind::MemberAccess(bx_member_access) => { let (expr, member) = (&bx_member_access.expr, &bx_member_access.member); match &expr.kind {
            ExprKind::Ident(bx_ident1) if (&**bx_ident1).path.len() == 1 && (&**bx_ident1).path[0].selects.is_empty() => { let h = &**bx_ident1;
                Some((h.path[0].name.name.clone(), member.name.clone()))
            }
            _ => {
                let (root, field) = const_fn_member_target(expr)?;
                Some((root, format!("{}.{}", field, member.name)))
            }
        } },
        _ => None,
    }
}

/// §6.16, §6.18: is `dt` `string` or a typedef of it?
fn is_string_type(dt: &DataType, elab: &ElaboratedModule) -> bool {
    let inlined = inline_instance_typedefs(dt);
    let dt = inlined.as_ref().unwrap_or_else(|| resolve_typedef_chain(dt, &elab.typedef_types));
    is_string_data_type(dt)
}

/// §7.4.2: per-dimension index lists (left bound first, outermost first),
/// element width and signedness of a fixed unpacked array: the dimensions
/// `declared` of the declaration, then those of a typedef'd array type. None
/// for scalars and non-fixed shapes.
fn const_fn_array_shape(
    dt: &DataType,
    declared: &[UnpackedDimension],
    geom: &ParamEnv,
    elab: &ElaboratedModule,
) -> Option<(Vec<Vec<i64>>, u32, bool)> {
    let mut dims = normalize_unpacked_dims_env(declared, geom, &elab.typedef_types);
    dims.extend(
        typedef_array_dims(dt, elab)
            .or_else(|| {
                let DataType::TypeReference { name, .. } = dt else {
                    return None;
                };
                let d = CONST_FN_LOCAL_DIMS
                    .with(|c| c.borrow().as_ref()?.get(&name.name.name).cloned())?;
                Some(normalize_unpacked_dims_env(&d, geom, &elab.typedef_types))
            })
            .unwrap_or_default(),
    );
    if dims.is_empty() {
        return None;
    }
    let mut nd: Vec<Vec<i64>> = Vec::with_capacity(dims.len());
    let mut total: usize = 1;
    for d in &dims {
        // §7.4.2: `[N]` is shorthand for `[0:N-1]`. Without this arm a
        // size-form dimension returned None here, the function fell back to
        // the scalar return path, and every element of the folded array was
        // truncated to one bit (`typedef logic [31:0] t [N]`).
        let (l, r) = match d {
            crate::ast::types::UnpackedDimension::Range { left, right, .. } => (
                const_eval_i64_with_params_env(left, Some(geom))?,
                const_eval_i64_with_params_env(right, Some(geom))?,
            ),
            crate::ast::types::UnpackedDimension::Expression { expr, .. } => {
                let n = const_eval_i64_with_params_env(expr, Some(geom))?;
                if n <= 0 {
                    return None;
                }
                (0, n - 1)
            }
            _ => return None,
        };
        let count = (l - r).abs() + 1;
        total = total.checked_mul(count as usize)?;
        if total > 65536 {
            return None;
        }
        let step = if l <= r { 1 } else { -1 };
        nd.push((0..count).map(|i| l + step * i).collect());
    }
    let inlined = inline_instance_typedefs(dt);
    let elem = inlined
        .as_ref()
        .unwrap_or_else(|| resolve_typedef_chain(dt, &elab.typedef_types));
    // The elements are kept as integral values.
    if is_type_real(elem) || is_string_data_type(elem) {
        return None;
    }
    let elem_w = resolve_type_width_env(elem, Some(geom), Some(&elab.typedefs));
    if elem_w == 0 {
        return None;
    }
    Some((nd, elem_w, is_type_signed(elem)))
}

/// §7.4.2: every index tuple of `nd`, the OUTERMOST dimension varying
/// slowest — the order an assignment pattern and `array_params::packed`
/// place the elements in.
fn const_fn_array_tuples(nd: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let mut out: Vec<Vec<i64>> = vec![Vec::new()];
    for dim in nd {
        let mut next = Vec::with_capacity(out.len() * dim.len());
        for base in &out {
            for &i in dim {
                let mut t = base.clone();
                t.push(i);
                next.push(t);
            }
        }
        out = next;
    }
    out
}

/// §7.4.2: the element local's key for index tuple `t` of `name`.
fn const_fn_array_key(name: &str, t: &[i64]) -> String {
    let mut k = String::with_capacity(name.len() + 8 * t.len());
    k.push_str(name);
    for &i in t {
        k.push('[');
        k.push_str(&i.to_string());
        k.push(']');
    }
    k
}

/// §13.4.1: a const function's result — a scalar Value, or the elements of a
/// typedef'd unpacked-array return in assignment-pattern order (left bound
/// first), folded to literal expressions: one item per index of the
/// outermost dimension, each a row pattern when there are more dimensions.
pub(super) enum ConstFnResult {
    Scalar(Value),
    /// The value of a `string` function (§6.16).
    Text(Value),
    Array(Vec<Expression>),
}

pub(super) fn eval_const_user_function<P: ParamLookup>(
    fd: &FunctionDeclaration,
    arg_vals: &[Value],
    caller_params: Option<&P>,
    elab: &ElaboratedModule,
    depth: u32,
) -> Option<ConstFnResult> {
    if depth > 64 {
        return None;
    }
    let fname = fd.name.name.name.clone();
    let mut locals = const_function_scope::initial_locals(fd, caller_params, elab);
    // Geometry helpers (struct layouts, packed-element widths, declared
    // storage, return width) resolve type dimensions against module params
    // AND the caller/instance params — the first instance's constants resolve
    // `[W-1:0]` with `W` present only in `caller_params`, and `elab.parameters`
    // is empty during that propagation (#680). The fused scope is the call's
    // starting locals laid over the module table, read in place: copying the
    // table for each call cost calls x parameters of the whole design (#721).
    let geom_locals = locals.clone();
    let geom = ParamEnv::Overlay {
        base: &elab.parameters,
        top: &geom_locals,
    };
    let struct_arrays = StructArraysCall::enter(fd, geom, elab);
    // Whether this call takes values from a function with arrays of structures
    // to one without, and whether its result leaves such functions.
    let enters_other = struct_arrays.prev == Some(true) && !in_struct_arrays_call();
    let leaves = struct_arrays.prev.is_none() && in_struct_arrays_call();
    let mut strings: HashSet<String> = HashSet::default();
    if is_string_type(&fd.return_type, elab) {
        strings.insert(fname.clone());
    }
    for (i, port) in fd.ports.iter().enumerate() {
        let mut v = match arg_vals.get(i) {
            Some(v) => v.clone(),
            // §13.5.3: "arguments with defaults can be omitted from the
            // call, and the compiler shall insert their corresponding
            // values" — in a constant call (§13.4.3) too. An omitted
            // trailing actual bound 0, so `localparam int L = cf();` for
            // `cf(input int n = 4)` elaborated as 0. The default reads
            // the declaration scope (the module parameter table under
            // the locals bound so far, so it may name a parameter or an
            // earlier formal) and may itself call a constant function.
            None => match &port.default {
                Some(default) => {
                    let scope = ParamEnv::Overlay {
                        base: &elab.parameters,
                        top: &locals,
                    };
                    let folded = substitute_const_fn_calls(default, Some(&scope), elab, depth + 1)?;
                    const_function_actual(Some(port), &folded, Some(&scope), elab)
                }
                None => Value::zero(32),
            },
        };
        // §13.3: the actual CONVERTS to the formal's declared type — a REAL
        // formal bound to the integer literal `5` otherwise did integer
        // arithmetic throughout (`x /= 2` gave 2, not 2.5).
        if port.dimensions.is_empty() {
            let storage = declared_storage(&port.data_type, geom, elab)?;
            v = two_state_value(&port.name.name, "", store_value(v, &storage));
            if enters_other && holds_two_state_x(&port.data_type, &v, &geom, elab) {
                return None;
            }
            if is_string_type(&port.data_type, elab) {
                strings.insert(port.name.name.clone());
            }
        }
        locals.insert(port.name.name.clone(), v);
    }
    // §7.2 / §13.4.3: a packed-struct formal, local or return variable is read
    // and written BY MEMBER inside the function (`cfg.XLEN = u.XLEN`). Member
    // selects resolve through the bare-name layout table, so bind each one's
    // layout for the call's duration; the guard restores the caller's on every
    // exit. Without this the whole call bailed and a struct localparam built
    // by a configuration function (CVA6's `build_config`) elaborated as 0.
    let mut layouts = ScopedStructLayouts::default();
    let mut packed_elems = ConstFnPackedElems::default();
    for port in &fd.ports {
        layouts.bind(&port.name.name, &port.data_type, &geom, elab);
        packed_elems.bind(&port.name.name, &port.data_type, &geom, elab);
    }
    layouts.bind(&fname, &fd.return_type, &geom, elab);
    packed_elems.bind(&fname, &fd.return_type, &geom, elab);
    fn bind_decls(
        stmts: &[Statement],
        layouts: &mut ScopedStructLayouts,
        packed_elems: &mut ConstFnPackedElems,
        geom: ParamEnv,
        elab: &ElaboratedModule,
    ) {
        use crate::ast::stmt::StatementKind as SK;
        for st in stmts {
            match &st.kind {
                SK::VarDecl {
                    data_type,
                    declarators,
                    ..
                }
                | SK::ParamDecl {
                    data_type,
                    declarators,
                    ..
                } => {
                    for d in declarators {
                        layouts.bind(&d.name.name, data_type, &geom, elab);
                        packed_elems.bind(&d.name.name, data_type, &geom, elab);
                    }
                }
                _ => {}
            }
        }
    }
    bind_decls(&fd.items, &mut layouts, &mut packed_elems, geom, elab);
    // The implicit return variable (typed per the declared return type).
    let return_inlined = declared_whole(&fd.return_type, elab);
    let return_type = return_inlined
        .as_ref()
        .unwrap_or_else(|| resolve_typedef_chain(&fd.return_type, &elab.typedef_types));
    let return_width = resolve_type_width_env(return_type, Some(&geom), Some(&elab.typedefs));
    // §13.4.1 / §7.4.2: a typedef'd UNPACKED-ARRAY return models the return
    // variable as per-element locals (`f[i]`) — the key shape
    // register_array_param uses — so body writes, element reads and the
    // folded pattern result share one storage.
    let ret_array = const_fn_array_shape(&fd.return_type, &[], &geom, elab);
    if let Some((nd, elem_w, signed)) = &ret_array {
        for t in const_fn_array_tuples(nd) {
            let mut v = Value::zero(*elem_w);
            v.is_signed = *signed;
            locals.insert(const_fn_array_key(&fname, &t), v);
        }
    } else {
        let ret_init = if is_type_real(return_type) {
            Value::from_f64(0.0)
        } else if is_string_data_type(return_type) {
            Value::zero(0)
        } else {
            if return_width == 0 {
                return None;
            }
            // §13.4.1: assignments and compound operators inside the function
            // already operate on the declared return variable, not an unsigned int.
            let mut value = Value::zero(return_width);
            value.is_signed = is_type_signed(return_type);
            value
        };
        locals.insert(fname.clone(), ret_init);
    }

    enum Flow {
        Normal,
        /// §12.8: `break` and `continue`, up to the enclosing loop.
        Break,
        Continue,
        Returned,
    }

    /// The type that sizes a variable, when it is not the one that
    /// `resolve_typedef_chain` finds.
    fn declared_whole(dt: &DataType, elab: &ElaboratedModule) -> Option<DataType> {
        if in_struct_arrays_call() {
            return Some(whole_type(dt, elab));
        }
        // Struct arrays require the declaration checks in uses_struct_arrays.
        inline_instance_typedefs(dt).or_else(|| {
            qualify_const_fn_typedef(dt, elab)
                .filter(|ty| !matches!(ty, DataType::Struct(s) if !s.dimensions.is_empty()))
        })
    }

    // §6.12.2 / §13.4.1: locals, formals and the return variable keep
    // their declared representation across every assignment. A real target
    // converts the completed RHS; it does not turn integer division real.
    fn declared_storage(dt: &DataType, geom: ParamEnv, elab: &ElaboratedModule) -> Option<Value> {
        let inlined = declared_whole(dt, elab);
        let dt = inlined
            .as_ref()
            .unwrap_or_else(|| resolve_typedef_chain(dt, &elab.typedef_types));
        if is_type_real(dt) {
            return Some(Value::from_f64(0.0));
        }
        // §6.16: a string takes the length of what is assigned to it.
        if is_string_data_type(dt) {
            return Some(Value::zero(0));
        }
        let width = resolve_type_width_env(dt, Some(&geom), Some(&elab.typedefs));
        if width == 0 {
            return None;
        }
        let mut value = Value::zero(width);
        value.is_signed = is_type_signed(dt);
        Some(value)
    }

    /// The storage of the local `name`, whose value is `old`: a string's
    /// value has its own length (`declared_storage`).
    fn local_storage(name: &str, old: &Value) -> Value {
        if CONST_FN_STRING_LOCALS.with(|c| c.borrow().contains(name)) {
            Value::zero(0)
        } else {
            old.clone()
        }
    }

    fn store_value(rhs: Value, storage: &Value) -> Value {
        if storage.is_real {
            return Value::from_f64(rhs.to_f64());
        }
        if storage.width == 0 {
            return rhs.sv_string_strip_nul();
        }
        let mut value = if rhs.is_real {
            real_to_integral(rhs.to_f64(), storage.width)
        } else if rhs.width == storage.width && storage.width != 0 && !rhs.is_fill {
            rhs
        } else {
            rhs.resize_for_assign(storage.width)
        };
        value.is_signed = storage.is_signed;
        value
    }

    fn eval_for_storage(
        rhs: &Expression,
        storage: &Value,
        locals: &HashMap<String, Value>,
        elab: &ElaboratedModule,
        depth: u32,
    ) -> Option<Value> {
        let value = eval_fn_expr_ctx(
            rhs,
            locals,
            elab,
            depth,
            (!storage.is_real && storage.width != 0).then_some((storage.width, None)),
        )?;
        Some(store_value(value, storage))
    }

    fn eval_for_declared_storage(
        rhs: &Expression,
        storage: &Value,
        dt: &DataType,
        locals: &HashMap<String, Value>,
        elab: &ElaboratedModule,
        depth: u32,
    ) -> Option<Value> {
        if matches!(rhs.kind, ExprKind::AssignmentPattern(_)) {
            // §10.9.2, §13.4.1: an untyped pattern takes its member types
            // from the return variable or declaration on the left.
            let inlined = inline_instance_typedefs(dt);
            let env = ParamEnv::Overlay {
                base: &elab.parameters,
                top: locals,
            };
            // For a call in an item, which reads the published ones.
            let _typedefs = in_struct_arrays_call().then(|| publish_typedefs(elab));
            let packed = pack_typed_pattern(
                inlined.as_ref().unwrap_or(dt),
                rhs,
                &env,
                &elab.typedefs,
                &elab.typedef_types,
            )?;
            return Some(store_value(packed, storage));
        }
        eval_for_storage(rhs, storage, locals, elab, depth)
    }

    fn eval_assignment(
        rhs: &Expression,
        target: &Expression,
        locals: &HashMap<String, Value>,
        fd: &FunctionDeclaration,
        elab: &ElaboratedModule,
        depth: u32,
    ) -> Option<Value> {
        if let ExprKind::Ident(bx_ident2) = &target.kind
            && (&**bx_ident2).root.is_none()
            && (&**bx_ident2).path.len() == 1
            && (&**bx_ident2).path[0].selects.is_empty()
            && let Some(storage) = locals.get(&(&**bx_ident2).path[0].name.name)
        { let h = &**bx_ident2;
            let storage = &local_storage(&h.path[0].name.name, storage);
            if h.path[0].name.name == fd.name.name.name {
                return eval_for_declared_storage(rhs, storage, &fd.return_type, locals, elab, depth);
            }
            return eval_for_storage(rhs, storage, locals, elab, depth);
        }
        if let ExprKind::AssignmentPattern(items) = &rhs.kind
            && let Some((name, _)) = struct_element_target(target, locals)
        {
            return eval_struct_pattern(items, name, locals, elab, depth);
        }
        let storage = eval_fn_expr(target, locals, elab, depth)?;
        eval_for_storage(rhs, &storage, locals, elab, depth)
    }

    /// §10.9.2: the bits that a pattern gives an element of the array of
    /// structures `name`, each item evaluated as an assignment to its member.
    /// None for a `default:`, a type key and a pattern for a member, and when
    /// the items are not one for each member.
    fn eval_struct_pattern(
        items: &[AssignmentPatternItem],
        name: &str,
        locals: &HashMap<String, Value>,
        elab: &ElaboratedModule,
        depth: u32,
    ) -> Option<Value> {
        let mut members = STRUCT_FIELDS_TLS.with(|c| c.borrow().get(name).cloned())?;
        members.retain(|(path, _, _)| !path.contains('.'));
        // §7.2.1: the first member is the most significant.
        members.sort_by_key(|(_, offset, _)| std::cmp::Reverse(*offset));
        if members.len() != items.len() {
            return None;
        }
        let mut values = Vec::with_capacity(members.len());
        for ((member, _, width), item) in members.iter().zip(items) {
            let value = match item {
                AssignmentPatternItem::Ordered(value) => value,
                _ => items.iter().find_map(|item| match item {
                    AssignmentPatternItem::Named(key, value) if key.name == *member => Some(value),
                    _ => None,
                })?,
            };
            if matches!(value.kind, ExprKind::AssignmentPattern(_)) {
                return None;
            }
            let storage = Value::zero(*width);
            let value = eval_for_storage(value, &storage, locals, elab, depth)?;
            values.push(two_state_value(name, member, value));
        }
        Some(Value::concat_refs(values.iter()))
    }

    /// Fill unpacked-array element slots from an assignment pattern (ordered
    /// items map left-bound first, `default` covers the rest) or by copying
    /// another array local's slots (§10.9.1, §7.4.2).
    fn array_fill_slots(
        e: &Expression,
        slots: &mut [Value],
        tuples: &[Vec<i64>],
        locals: &HashMap<String, Value>,
        elab: &ElaboratedModule,
        depth: u32,
    ) -> Option<()> {
        match &e.kind {
            // §10.9.1: a pattern for more dimensions has a pattern, a scalar
            // for all elements or another array's row for each row.
            ExprKind::AssignmentPattern(items) if tuples.first().is_some_and(|t| t.len() > 1) => {
                let row = tuples.iter().take_while(|t| t[0] == tuples[0][0]).count();
                let mut ordered = items.iter().filter_map(|it| match it {
                    AssignmentPatternItem::Ordered(v) => Some(v),
                    _ => None,
                });
                let default = items.iter().find_map(|it| match it {
                    AssignmentPatternItem::Default(v) => Some(v),
                    _ => None,
                });
                if items.len() > slots.len() / row + usize::from(default.is_some()) {
                    return None;
                }
                for (slots, tuples) in slots.chunks_mut(row).zip(tuples.chunks(row)) {
                    let item = ordered.next().or(default)?;
                    if matches!(item.kind, ExprKind::AssignmentPattern(_)) {
                        let inner: Vec<Vec<i64>> = tuples.iter().map(|t| t[1..].to_vec()).collect();
                        array_fill_slots(item, slots, &inner, locals, elab, depth)?;
                    } else if default.is_some_and(|d| std::ptr::eq(d, item)) {
                        let val = eval_fn_expr(item, locals, elab, depth)?;
                        for slot in slots {
                            *slot = store_value(val.clone(), slot);
                        }
                    } else {
                        return None;
                    }
                }
                Some(())
            }
            ExprKind::AssignmentPattern(items) => {
                let mut covered = vec![false; slots.len()];
                for it in items {
                    match it {
                        AssignmentPatternItem::Ordered(v) => {
                            let pos = covered.iter().position(|c| !*c)?;
                            let val = eval_fn_expr(v, locals, elab, depth)?;
                            slots[pos] = store_value(val, &slots[pos]);
                            covered[pos] = true;
                        }
                        AssignmentPatternItem::Default(v) => {
                            let val = eval_fn_expr(v, locals, elab, depth)?;
                            for (pos, c) in covered.iter_mut().enumerate() {
                                if !*c {
                                    slots[pos] = store_value(val.clone(), &slots[pos]);
                                    *c = true;
                                }
                            }
                        }
                        _ => return None,
                    }
                }
                Some(())
            }
            ExprKind::Ident(bx_ident3) if (&**bx_ident3).path.len() == 1 && (&**bx_ident3).path[0].selects.is_empty() => { let h = &**bx_ident3;
                let name = &h.path[0].name.name;
                for (t, s) in tuples.iter().zip(slots.iter_mut()) {
                    *s = locals.get(&const_fn_array_key(name, t))?.clone();
                }
                Some(())
            }
            _ => None,
        }
    }

    /// The variable that an assignment to `target` writes, or an element or
    /// bits of it, and the path of the member, if it writes one.
    fn written_object(target: &Expression) -> Option<(String, String)> {
        match &target.kind {
            ExprKind::Paren(expr) | ExprKind::Index { expr, .. } => written_object(expr),
            ExprKind::RangeSelect(select) => written_object(&select.expr),
            ExprKind::Ident(h) if h.path.len() == 1 => {
                Some((h.path[0].name.name.clone(), String::new()))
            }
            _ => const_fn_member_target(target),
        }
    }

    fn assign_local(
        target: &Expression,
        mut rhs: Value,
        locals: &mut HashMap<String, Value>,
        elab: &ElaboratedModule,
        depth: u32,
    ) -> Option<()> {
        if rhs.has_xz()
            && let Some((name, path)) = written_object(target)
        {
            rhs = two_state_value(&name, &path, rhs);
        }
        // §7.2.1, §7.4.1: the field offset is relative to the selected element.
        if let ExprKind::MemberAccess(m) = &target.kind
            && let Some((name, indices)) = const_fn_index_chain(&m.expr)
            && let [index] = indices.as_slice()
            && let Some(value) = locals.get(&name)
            && let Some(idx) = index_value(eval_fn_expr(index, locals, elab, depth)?)
            && let Some((lo, ew)) = const_fn_packed_slot(&name, value.width, idx as u64)
        {
            let (off, w) = STRUCT_FIELDS_TLS.with(|c| {
                let fields = c.borrow();
                fields.get(&name)?.iter().find(|(f, _, _)| f == &m.member.name)
                    .map(|&(_, o, w)| (o, w))
            })?;
            if off.checked_add(w)? > ew {
                return None;
            }
            let rhs = rhs.resize_for_assign(w);
            let value = locals.get_mut(&name)?;
            for bit in 0..w {
                value.set_bit((lo + off + bit) as usize, rhs.get_bit(bit as usize));
            }
            return Some(());
        }
        // §7.4.2 / §11.5.1: `a[i0]…[in]` over an unpacked-array local, the
        // return variable or an array formal — the element local for the
        // first `dims` indices, bit selects of that element for any further
        // ones (`f[snk][src] = …`). Checked before the shape match below
        // because such a target parses as EITHER an `Index` chain or an
        // `Ident` carrying segment selects.
        if let Some((key, bits)) = array_element_ref(target, locals, elab, depth) {
            let mut v = locals.get(&key)?.clone();
            if bits.is_empty() {
                v = store_value(rhs, &v);
            } else {
                for (pos, &b) in bits.iter().enumerate() {
                    if b < 0 || b as u32 >= v.width {
                        return None;
                    }
                    v.set_bit(b as usize, rhs.get_bit(pos));
                }
            }
            locals.insert(key, v);
            return Some(());
        }
        if let Some((name, index)) = struct_element_target(target, locals) {
            let index = eval_fn_expr(index, locals, elab, depth)?;
            let value = locals.get_mut(name)?;
            let slot = index
                .to_index()
                .and_then(|i| const_fn_packed_slot(name, value.width, i as u64));
            // §11.5.1: a write where the index is x or out of range has no
            // effect.
            if let Some((low, width)) = slot {
                let rhs = rhs.resize(width);
                for bit in 0..width {
                    value.set_bit((low + bit) as usize, rhs.get_bit(bit as usize));
                }
            }
            return Some(());
        }
        match &target.kind {
            ExprKind::Ident(bx_ident4) if (&**bx_ident4).path.len() == 1 && (&**bx_ident4).path[0].selects.is_empty() => { let h = &**bx_ident4;
                let name = h.path[0].name.name.clone();
                if let Some(old) = locals.get(&name) {
                    let value = store_value(rhs, &local_storage(&name, old));
                    locals.insert(name, value);
                } else {
                    locals.insert(name, rhs);
                }
                Some(())
            }
            // §7.2.1: a whole-member write `s.f = v` / `s.a.b = v` lands on the
            // member's bit range of the packed struct local.
            // §7.4.2: an unpacked-array element write `a[i] = v` spelled as
            // an identifier with one index select lands on the element local.
            ExprKind::Ident(bx_ident5) if (&**bx_ident5).path.len() == 1 && (&**bx_ident5).path[0].selects.len() == 1 => { let h = &**bx_ident5;
                let name = h.path[0].name.name.clone();
                let idx = index_value(eval_fn_expr(&h.path[0].selects[0], locals, elab, depth)?)?;
                let key = format!("{name}[{idx}]");
                if let Some(old) = locals.get(&key) {
                    let value = store_value(rhs, old);
                    locals.insert(key, value);
                    return Some(());
                }
                if idx < 0 {
                    return None;
                }
                let width = locals.get(&name)?.width;
                if let Some((lo, ew)) = const_fn_packed_slot(&name, width, idx as u64) {
                    let rhs = rhs.resize(ew);
                    let value = locals.get_mut(&name)?;
                    for bit in 0..ew {
                        value.set_bit((lo + bit) as usize, rhs.get_bit(bit as usize));
                    }
                    return Some(());
                }
                let value = locals.get_mut(&name)?;
                if idx as u32 >= value.width {
                    return None;
                }
                value.set_bit(idx as usize, rhs.get_bit(0));
                Some(())
            }
            ExprKind::MemberAccess(_bx_member_access1) => {
                let (name, field) = const_fn_member_target(target)?;
                let (off, w) = STRUCT_FIELDS_TLS.with(|c| {
                    c.borrow().get(&name).and_then(|layout| {
                        layout
                            .iter()
                            .find(|(f, _, _)| *f == field)
                            .map(|&(_, o, w)| (o, w))
                    })
                })?;
                let value = locals.get_mut(&name)?;
                if w == 0 || off + w > value.width {
                    return None;
                }
                let rhs = rhs.resize(w);
                for bit in 0..w {
                    value.set_bit((off + bit) as usize, rhs.get_bit(bit as usize));
                }
                Some(())
             },
            ExprKind::Ident(_) => {
                let (name, field) = const_fn_member_target(target)?;
                let (off, w) = STRUCT_FIELDS_TLS.with(|c| {
                    c.borrow().get(&name).and_then(|layout| {
                        layout
                            .iter()
                            .find(|(f, _, _)| *f == field)
                            .map(|&(_, o, w)| (o, w))
                    })
                })?;
                let value = locals.get_mut(&name)?;
                if w == 0 || off + w > value.width {
                    return None;
                }
                let rhs = rhs.resize(w);
                for bit in 0..w {
                    value.set_bit((off + bit) as usize, rhs.get_bit(bit as usize));
                }
                Some(())
             }
            ExprKind::Index { expr, index } => {
                let name = match &expr.kind {
                    ExprKind::Ident(bx_ident6) if (&**bx_ident6).path.len() == 1 && (&**bx_ident6).path[0].selects.is_empty() => { let h = &**bx_ident6;
                        h.path[0].name.name.clone()
                    }
                    _ => return None,
                };
                let idx = index_value(eval_fn_expr(index, locals, elab, depth)?)?;
                // §7.4.2: unpacked-array element local / return variable.
                let key = format!("{name}[{idx}]");
                if let Some(old) = locals.get(&key) {
                    let value = store_value(rhs, old);
                    locals.insert(key, value);
                    return Some(());
                }
                if idx < 0 {
                    return None;
                }
                let width = locals.get(&name)?.width;
                if let Some((lo, ew)) = const_fn_packed_slot(&name, width, idx as u64) {
                    let rhs = rhs.resize(ew);
                    let value = locals.get_mut(&name)?;
                    for bit in 0..ew {
                        value.set_bit((lo + bit) as usize, rhs.get_bit(bit as usize));
                    }
                    return Some(());
                }
                let value = locals.get_mut(&name)?;
                if idx as u32 >= value.width {
                    return None;
                }
                value.set_bit(idx as usize, rhs.get_bit(0));
                Some(())
            }
            ExprKind::RangeSelect(bx_range_select) => {let (expr, left, right, kind) = (&bx_range_select.expr, &bx_range_select.left, &bx_range_select.right, &bx_range_select.kind);
                let name = match &expr.kind {
                    ExprKind::Ident(bx_ident7) if (&**bx_ident7).path.len() == 1 && (&**bx_ident7).path[0].selects.is_empty() => { let h = &**bx_ident7;
                        h.path[0].name.name.clone()
                    }
                    _ => return None,
                };
                // §7.4.5: a slice of a packed array is of elements, not bits.
                if is_struct_array(&name, locals) {
                    return None;
                }
                let left = index_value(eval_fn_expr(left, locals, elab, depth)?)?;
                let right = index_value(eval_fn_expr(right, locals, elab, depth)?)?;
                let (hi, lo) = match kind {
                    crate::ast::expr::RangeKind::Constant => (left.max(right), left.min(right)),
                    crate::ast::expr::RangeKind::IndexedUp => (left + right - 1, left),
                    crate::ast::expr::RangeKind::IndexedDown => (left, left - right + 1),
                };
                let value = locals.get_mut(&name)?;
                if lo < 0 || hi < lo || hi as u32 >= value.width {
                    return None;
                }
                for bit in lo..=hi {
                    value.set_bit(bit as usize, rhs.get_bit((bit - lo) as usize));
                }
                Some(())
            }
            _ => None,
        }
    }

    fn exec_stmt(
        stmt: &Statement,
        locals: &mut HashMap<String, Value>,
        fd: &FunctionDeclaration,
        geom: ParamEnv,
        elab: &ElaboratedModule,
        depth: u32,
        fuel: &mut u32,
    ) -> Option<Flow> {
        if *fuel == 0 {
            return None;
        }
        *fuel -= 1;
        let fname = fd.name.name.name.as_str();
        use crate::ast::stmt::StatementKind as SK;
        match &stmt.kind {
            SK::Null => Some(Flow::Normal),
            SK::SeqBlock { stmts, .. } => {
                let execute = |locals: &mut HashMap<String, Value>, fuel: &mut u32| {
                    for st in stmts {
                        match exec_stmt(st, locals, fd, geom, elab, depth, fuel)? {
                            Flow::Normal => {}
                            other => return Some(other),
                        }
                    }
                    Some(Flow::Normal)
                };
                // §9.3.4: hide declarations shadowed by this block while
                // keeping assignments to the enclosing scope.
                let names: HashSet<&str> = stmts
                    .iter()
                    .flat_map(|st| match &st.kind {
                        SK::VarDecl { declarators, .. } | SK::ParamDecl { declarators, .. } => {
                            declarators.as_slice()
                        }
                        _ => &[],
                    })
                    .map(|d| d.name.name.as_str())
                    .collect();
                if names.is_empty() {
                    return execute(locals, fuel);
                }
                let is_local = |key: &str| names.contains(key.split('[').next().unwrap_or(key));
                let saved: Vec<_> = locals.extract_if(|key, _| is_local(key)).collect();
                let saved_shapes: Vec<_> = CONST_FN_ARRAY_LOCALS.with(|shapes| {
                    shapes
                        .borrow_mut()
                        .extract_if(|name, _| names.contains(name.as_str()))
                        .collect()
                });
                let mut layouts = ScopedStructLayouts::default();
                let mut packed_elems = ConstFnPackedElems::default();
                bind_decls(stmts, &mut layouts, &mut packed_elems, geom, elab);
                let outcome = execute(locals, fuel);
                locals.retain(|key, _| !is_local(key));
                locals.extend(saved);
                CONST_FN_ARRAY_LOCALS.with(|shapes| {
                    let mut shapes = shapes.borrow_mut();
                    shapes.retain(|name, _| !names.contains(name.as_str()));
                    shapes.extend(saved_shapes);
                });
                outcome
            }
            SK::VarDecl {
                data_type,
                declarators,
                ..
            } => {
                // §7.4.2: a typedef'd unpacked-array local keeps per-element
                // slots, the same storage as the array return variable.
                for d in declarators {
                    if let Some((nd, elem_w, signed)) =
                        const_fn_array_shape(data_type, &d.dimensions, &geom, elab)
                    {
                        let tuples = const_fn_array_tuples(&nd);
                        let mut slots: Vec<Value> = tuples
                            .iter()
                            .map(|_| {
                                let mut v = Value::zero(elem_w);
                                v.is_signed = signed;
                                v
                            })
                            .collect();
                        if let Some(e) = &d.init {
                            array_fill_slots(e, &mut slots, &tuples, locals, elab, depth)?;
                        }
                        for (t, v) in tuples.iter().zip(slots) {
                            let v = two_state_value(&d.name.name, "", v);
                            locals.insert(const_fn_array_key(&d.name.name, t), v);
                        }
                        CONST_FN_ARRAY_LOCALS.with(|c| {
                            c.borrow_mut()
                                .insert(d.name.name.clone(), (nd, elem_w, signed));
                        });
                        continue;
                    }
                    if !d.dimensions.is_empty() {
                        return None;
                    }
                    let storage = declared_storage(data_type, geom, elab)?;
                    if is_string_type(data_type, elab) {
                        CONST_FN_STRING_LOCALS.with(|c| {
                            c.borrow_mut().insert(d.name.name.clone());
                        });
                    }
                    let v = match &d.init {
                        Some(e) => eval_for_declared_storage(e, &storage, data_type, locals, elab, depth)?,
                        None => storage.clone(),
                    };
                    let v = two_state_value(&d.name.name, "", v);
                    locals.insert(d.name.name.clone(), v);
                }
                Some(Flow::Normal)
            }
            SK::ParamDecl {
                data_type,
                declarators,
                ..
            } => {
                // §6.20.2: an UNTYPED block-scope `localparam`/`parameter`
                // takes the type and self-determined width of each
                // declarator's initializer (so `A = 1.5, B = 2` keeps A real
                // and B 32-bit int, and `Q = 4'd0 - 4'd1` stays 4-bit 15).
                if let crate::ast::types::DataType::Implicit {
                    signing,
                    dimensions,
                    ..
                } = data_type
                    && dimensions.is_empty()
                {
                    for d in declarators {
                        let mut v = match &d.init {
                            Some(e) => eval_fn_expr(e, locals, elab, depth)?,
                            None => Value::zero(32),
                        };
                        if !v.is_real {
                            match signing {
                                Some(crate::ast::types::Signing::Signed) => v.is_signed = true,
                                Some(crate::ast::types::Signing::Unsigned) => v.is_signed = false,
                                None => {}
                            }
                        }
                        locals.insert(d.name.name.clone(), v);
                    }
                } else {
                    let storage = declared_storage(data_type, geom, elab)?;
                    // §6.12, §6.20.2: a `shortreal` constant holds the
                    // binary32 rounding of its value.
                    let real = real_kind_resolved(data_type, &elab.typedef_types);
                    for d in declarators {
                        let mut v = match &d.init {
                            Some(e) => eval_for_declared_storage(e, &storage, data_type, locals, elab, depth)?,
                            None => storage.clone(),
                        };
                        if let Some(kind) = real {
                            v = conform_to_real_kind(&v, kind);
                        }
                        let v = two_state_value(&d.name.name, "", v);
                        locals.insert(d.name.name.clone(), v);
                    }
                }
                Some(Flow::Normal)
            }
            SK::BlockingAssign { lvalue, rvalue } => {
                let arr_target: Option<(String, Option<(i64, i64)>)> = match &lvalue.kind {
                    ExprKind::Ident(bx_ident8) if (&**bx_ident8).path.len() == 1 && (&**bx_ident8).path[0].selects.is_empty() => { let h = &**bx_ident8;
                        let name = &h.path[0].name.name;
                        CONST_FN_ARRAY_LOCALS
                            .with(|c| c.borrow().contains_key(name))
                            .then(|| (name.clone(), None))
                    }
                    ExprKind::Ident(bx_ident9) if (&**bx_ident9).path.len() == 1 && (&**bx_ident9).path[0].selects.len() == 1 => { let h = &**bx_ident9;
                        let name = &h.path[0].name.name;
                        if let ExprKind::Range(left, right) = &h.path[0].selects[0].kind
                            && CONST_FN_ARRAY_LOCALS.with(|c| c.borrow().contains_key(name))
                        {
                            let l = eval_fn_expr(left, locals, elab, depth)?.to_i64()?;
                            let r = eval_fn_expr(right, locals, elab, depth)?.to_i64()?;
                            Some((name.clone(), Some((l, r))))
                        } else {
                            None
                        }
                    }
                    ExprKind::RangeSelect(rs) if matches!(
                        &**rs,
                        crate::ast::expr::RangeSelectData { kind: crate::ast::expr::RangeKind::Constant, .. }
                    ) => match &rs.expr.kind {
                        ExprKind::Ident(bx_ident10)
                            if (&**bx_ident10).path.len() == 1
                                && (&**bx_ident10).path[0].selects.is_empty()
                                && CONST_FN_ARRAY_LOCALS
                                    .with(|c| c.borrow().contains_key(&(&**bx_ident10).path[0].name.name)) =>
                        { let h = &**bx_ident10;
                            let l = eval_fn_expr(&rs.left, locals, elab, depth)?.to_i64()?;
                            let r = eval_fn_expr(&rs.right, locals, elab, depth)?.to_i64()?;
                            Some((h.path[0].name.name.clone(), Some((l, r))))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                if let Some((arr_name, slice_bounds)) = arr_target {
                    let (nd, elem_w, signed) =
                        CONST_FN_ARRAY_LOCALS.with(|c| c.borrow().get(&arr_name).cloned())?;
                    let all = const_fn_array_tuples(&nd);
                    let tuples: Vec<Vec<i64>> = match slice_bounds {
                        Some((l, r)) => {
                            let lo = l.min(r);
                            let hi = l.max(r);
                            all.into_iter()
                                .filter(|t| t[0] >= lo && t[0] <= hi)
                                .collect()
                        }
                        None => all,
                    };
                    let mut slots: Vec<Value> = tuples
                        .iter()
                        .map(|t| {
                            locals
                                .get(&const_fn_array_key(&arr_name, t))
                                .cloned()
                                .unwrap_or_else(|| {
                                    let mut v = Value::zero(elem_w);
                                    v.is_signed = signed;
                                    v
                                })
                        })
                        .collect();
                    array_fill_slots(rvalue, &mut slots, &tuples, locals, elab, depth)?;
                    for (t, v) in tuples.iter().zip(slots) {
                        let v = two_state_value(&arr_name, "", v);
                        locals.insert(const_fn_array_key(&arr_name, t), v);
                    }
                    return Some(Flow::Normal);
                }
                let v = eval_assignment(rvalue, lvalue, locals, fd, elab, depth)?;
                assign_local(lvalue, v, locals, elab, depth)?;
                Some(Flow::Normal)
            }
            SK::If {
                condition,
                then_stmt,
                else_stmt,
                ..
            } => {
                let c = eval_fn_expr(condition, locals, elab, depth)?;
                if c.is_true() {
                    exec_stmt(then_stmt, locals, fd, geom, elab, depth, fuel)
                } else if let Some(e) = else_stmt {
                    exec_stmt(e, locals, fd, geom, elab, depth, fuel)
                } else {
                    Some(Flow::Normal)
                }
            }
            SK::For {
                init,
                condition,
                step,
                body,
            } => {
                for fi in init {
                    match fi {
                        crate::ast::stmt::ForInit::VarDecl {
                            data_type,
                            name,
                            init: e,
                        } => {
                            let storage = declared_storage(data_type, geom, elab)?;
                            let v = eval_for_declared_storage(e, &storage, data_type, locals, elab, depth)?;
                            let v = two_state_value(&name.name, "", v);
                            locals.insert(name.name.clone(), v);
                        }
                        crate::ast::stmt::ForInit::Assign { lvalue, rvalue } => {
                            let v = eval_assignment(rvalue, lvalue, locals, fd, elab, depth)?;
                            assign_local(lvalue, v, locals, elab, depth)?;
                        }
                    }
                }
                loop {
                    if let Some(c) = condition {
                        if !eval_fn_expr(c, locals, elab, depth)?.is_true() {
                            break;
                        }
                    } else {
                        return None; // unbounded
                    }
                    match exec_stmt(body, locals, fd, geom, elab, depth, fuel)? {
                        Flow::Returned => return Some(Flow::Returned),
                        Flow::Break => break,
                        Flow::Normal | Flow::Continue => {}
                    }
                    // step entries are EXPRESSIONS: `i++`, `i = i + 1`.
                    for st in step {
                        step_expr(st, locals, fd, elab, depth)?;
                    }
                    if *fuel == 0 {
                        return None;
                    }
                }
                Some(Flow::Normal)
            }
            // §12.7.3: `foreach` over the unpacked dimensions of an array.
            SK::Foreach { array, vars, body } => {
                let mut array = array;
                while let ExprKind::Paren(inner) = &array.kind {
                    array = inner;
                }
                let (name, idxs) = const_fn_index_chain(array)?;
                let shape = CONST_FN_ARRAY_LOCALS
                    .with(|c| c.borrow().get(&name).map(|(nd, _, _)| nd.clone()));
                let nd = match shape {
                    Some(nd) => nd,
                    None if vars.len() == 1 && idxs.is_empty() => {
                        let env = ParamEnv::Overlay { base: &elab.parameters, top: &*locals };
                        vec![array_param_indices(array, &env)?]
                    }
                    None => return None,
                };
                if !idxs.is_empty() || vars.len() > nd.len() {
                    return None;
                }
                let names: Vec<String> =
                    vars.iter().flatten().map(|v| v.name.clone()).collect();
                let saved: Vec<Option<Value>> =
                    names.iter().map(|n| locals.remove(n)).collect();
                let nd: Vec<Vec<i64>> = vars
                    .iter()
                    .zip(&nd)
                    // An omitted variable is not iterated over.
                    .map(|(v, dim)| if v.is_some() { dim.clone() } else { dim[..1].to_vec() })
                    .collect();
                let mut flow = Flow::Normal;
                for tuple in const_fn_array_tuples(&nd) {
                    for (var, i) in vars.iter().zip(&tuple) {
                        if let Some(var) = var {
                            let mut v = Value::from_u64(*i as u64, 32);
                            v.is_signed = true;
                            locals.insert(var.name.clone(), v);
                        }
                    }
                    match exec_stmt(body, locals, fd, geom, elab, depth, fuel)? {
                        Flow::Returned => {
                            flow = Flow::Returned;
                            break;
                        }
                        Flow::Break => break,
                        Flow::Normal | Flow::Continue => {}
                    }
                }
                for (name, value) in names.into_iter().zip(saved) {
                    match value {
                        Some(v) => locals.insert(name, v),
                        None => locals.remove(&name),
                    };
                }
                Some(flow)
            }
            SK::Repeat { count, body } => {
                let n = eval_fn_expr(count, locals, elab, depth)?.to_i64().unwrap_or(0);
                for _ in 0..n {
                    match exec_stmt(body, locals, fd, geom, elab, depth, fuel)? {
                        Flow::Returned => return Some(Flow::Returned),
                        Flow::Break => break,
                        Flow::Normal | Flow::Continue => {}
                    }
                }
                Some(Flow::Normal)
            }
            SK::DoWhile { body, condition } => {
                loop {
                    match exec_stmt(body, locals, fd, geom, elab, depth, fuel)? {
                        Flow::Returned => return Some(Flow::Returned),
                        Flow::Break => break,
                        Flow::Normal | Flow::Continue => {}
                    }
                    if !eval_fn_expr(condition, locals, elab, depth)?.is_true() {
                        break;
                    }
                    if *fuel == 0 {
                        return None;
                    }
                }
                Some(Flow::Normal)
            }
            SK::Break => Some(Flow::Break),
            SK::Continue => Some(Flow::Continue),
            SK::While { condition, body } => {
                loop {
                    if !eval_fn_expr(condition, locals, elab, depth)?.is_true() {
                        break;
                    }
                    match exec_stmt(body, locals, fd, geom, elab, depth, fuel)? {
                        Flow::Returned => return Some(Flow::Returned),
                        Flow::Break => break,
                        Flow::Normal | Flow::Continue => {}
                    }
                    if *fuel == 0 {
                        return None;
                    }
                }
                Some(Flow::Normal)
            }
            SK::Case {
                expr, items, kind, ..
            } => {
                use crate::ast::stmt::CaseKind;
                if items.iter().any(|item| item.pattern.is_some()) {
                    return None; // pattern-matching case: bail
                }
                // §12.5: the case expression and every case item expression
                // are evaluated at the width of the widest of them, signed
                // only when all are signed, and compared with `===`.
                let mut types = const_context::Types::default();
                let mut common = const_context::infer(expr, &ParamEnv::Overlay { base: &elab.parameters, top: &*locals }, &mut types);
                let mut has_ranges = false;
                for pat in items.iter().flat_map(|item| &item.patterns) {
                    if *kind == CaseKind::CaseInside && matches!(pat.kind, ExprKind::Range(..)) {
                        has_ranges = true;
                        continue;
                    }
                    let ty = const_context::infer(pat, &ParamEnv::Overlay { base: &elab.parameters, top: &*locals }, &mut types);
                    common.width = common.width.max(ty.width);
                    common.signed &= ty.signed;
                    common.integral &= ty.integral;
                }
                let context = common
                    .integral
                    .then_some((common.width, Some(common.signed)));
                let fit = |v: Value| {
                    if !common.integral || v.width == common.width {
                        v
                    } else {
                        v.resize_for_assign(common.width)
                    }
                };
                let sel = if has_ranges {
                    fn unparenthesized(mut expr: &Expression) -> &ExprKind {
                        while let ExprKind::Paren(inner) = &expr.kind {
                            expr = inner;
                        }
                        &expr.kind
                    }
                    // Like the runtime matcher, only size operation selectors
                    // and selectors compared with an unbased unsized item.
                    let sized = matches!(
                        unparenthesized(expr),
                        ExprKind::Binary { .. }
                            | ExprKind::Unary { .. }
                            | ExprKind::Conditional { .. }
                    ) || items.iter().flat_map(|item| &item.patterns).any(|pat| {
                        matches!(
                            unparenthesized(pat),
                            ExprKind::Number(__nb)
                                if matches!(&**__nb, NumberLiteral::UnbasedUnsized(_))
                        )
                    });
                    let context = (sized && common.integral).then_some((common.width, None));
                    eval_fn_expr_ctx(expr, locals, elab, depth, context)?
                } else {
                    fit(eval_fn_expr_ctx(expr, locals, elab, depth, context)?)
                };
                if sel.is_real && *kind != CaseKind::CaseInside {
                    return None;
                }
                let mut chosen: Option<&Statement> = None;
                for item in items {
                    if item.is_default {
                        continue;
                    }
                    let mut hit = false;
                    for pat in &item.patterns {
                        let hit_now = if let ExprKind::Range(lo, hi) = &pat.kind
                            && has_ranges
                        {
                            // §11.4.13, §12.5.4: compare both inclusive bounds.
                            let lo_ok = matches!(lo.kind, ExprKind::Dollar)
                                || sel
                                    .greater_equal(&eval_fn_expr(lo, locals, elab, depth)?)
                                    .is_true();
                            let hi_ok = matches!(hi.kind, ExprKind::Dollar)
                                || sel
                                    .less_equal(&eval_fn_expr(hi, locals, elab, depth)?)
                                    .is_true();
                            lo_ok && hi_ok
                        } else {
                            let v = if has_ranges {
                                eval_fn_expr(pat, locals, elab, depth)?
                            } else {
                                fit(eval_fn_expr_ctx(pat, locals, elab, depth, context)?)
                            };
                            if v.is_real && *kind != CaseKind::CaseInside {
                                return None;
                            }
                            match kind {
                                CaseKind::Casex => sel.casex_eq(&v),
                                CaseKind::Casez => sel.casez_eq(&v),
                                CaseKind::CaseInside if sel.is_real || v.is_real => {
                                    sel.is_equal(&v)
                                }
                                // §12.5.4: an integral value item matches as `==?`.
                                CaseKind::CaseInside => sel.wildcard_eq(&v),
                                CaseKind::Case => sel.case_eq(&v),
                            }
                            .is_true()
                        };
                        if hit_now {
                            hit = true;
                            break;
                        }
                    }
                    if hit {
                        chosen = Some(&item.stmt);
                        break;
                    }
                }
                if chosen.is_none() {
                    chosen = items.iter().find(|i| i.is_default).map(|i| &i.stmt);
                }
                match chosen {
                    Some(st) => exec_stmt(st, locals, fd, geom, elab, depth, fuel),
                    None => Some(Flow::Normal),
                }
            }
            SK::Return(e) => {
                let ret_arr = CONST_FN_RET_ARRAY.with(|c| c.borrow().clone());
                if let Some((nd, elem_w, signed)) = ret_arr {
                    if let Some(e) = e {
                        let tuples = const_fn_array_tuples(&nd);
                        let mut slots: Vec<Value> = tuples
                            .iter()
                            .map(|_| {
                                let mut v = Value::zero(elem_w);
                                v.is_signed = signed;
                                v
                            })
                            .collect();
                        array_fill_slots(e, &mut slots, &tuples, locals, elab, depth)?;
                        for (t, v) in tuples.iter().zip(slots) {
                            let v = two_state_value(fname, "", v);
                            locals.insert(const_fn_array_key(&fname, t), v);
                        }
                    }
                    return Some(Flow::Returned);
                }
                if let Some(e) = e {
                    let storage = local_storage(fname, locals.get(fname)?);
                    let v = eval_for_declared_storage(e, &storage, &fd.return_type, locals, elab, depth)?;
                    locals.insert(fname.to_string(), two_state_value(fname, "", v));
                }
                Some(Flow::Returned)
            }
            // Expression statements with side-effect ops (i++ in step position
            // arrives here as Expr) — support inc/dec on locals.
            SK::Expr(e) => {
                if let ExprKind::Unary { op, operand } = &e.kind {
                    use crate::ast::expr::UnaryOp;
                    if matches!(
                        op,
                        UnaryOp::PostIncr | UnaryOp::PreIncr | UnaryOp::PostDecr | UnaryOp::PreDecr
                    ) {
                        if let ExprKind::Ident(bx_ident11) = &operand.kind { let h = &**bx_ident11;
                            if h.path.len() == 1 && h.path[0].selects.is_empty() {
                                let n = h.path[0].name.name.clone();
                                let cur_v = locals.get(&n)?.clone();
                                // Real-aware: `++x` on a real formal stepped
                                // through to_i64 (None on a real) and reset to
                                // 0.
                                if cur_v.is_real {
                                    let f = cur_v.to_f64();
                                    let nf = if matches!(op, UnaryOp::PostIncr | UnaryOp::PreIncr) {
                                        f + 1.0
                                    } else {
                                        f - 1.0
                                    };
                                    locals.insert(n, Value::from_f64(nf));
                                    return Some(Flow::Normal);
                                }
                                // §11.4.2: retain both the width and signing of the lvalue.
                                let mut one = Value::from_u64(1, cur_v.width);
                                one.is_signed = cur_v.is_signed;
                                let mut next = if matches!(op, UnaryOp::PostIncr | UnaryOp::PreIncr) {
                                    cur_v.add(&one)
                                } else {
                                    cur_v.sub(&one)
                                };
                                next.is_signed = cur_v.is_signed;
                                locals.insert(n, next);
                                return Some(Flow::Normal);
                            }
                        }
                    }
                }
                // Any OTHER expression statement is presumed side-effecting
                // (part-select inc/dec, assignment-expression on a select…):
                // bail so the parameter defers instead of silently dropping
                // the effect.
                None
            }
            _ => None,
        }
    }

    fn step_expr(
        e: &Expression,
        locals: &mut HashMap<String, Value>,
        fd: &FunctionDeclaration,
        elab: &ElaboratedModule,
        depth: u32,
    ) -> Option<()> {
        use crate::ast::expr::UnaryOp;
        match &e.kind {
            ExprKind::Unary { op, operand }
                if matches!(
                    op,
                    UnaryOp::PostIncr | UnaryOp::PreIncr | UnaryOp::PostDecr | UnaryOp::PreDecr
                ) =>
            {
                if let ExprKind::Ident(bx_ident12) = &operand.kind { let h = &**bx_ident12;
                    if h.path.len() == 1 && h.path[0].selects.is_empty() {
                        let n = h.path[0].name.name.clone();
                        let cur_v = locals.get(&n)?.clone();
                        if cur_v.is_real {
                            let f = cur_v.to_f64();
                            let nf = if matches!(op, UnaryOp::PostIncr | UnaryOp::PreIncr) {
                                f + 1.0
                            } else {
                                f - 1.0
                            };
                            locals.insert(n, Value::from_f64(nf));
                            return Some(());
                        }
                        // §11.4.2: retain both the width and signing of the lvalue.
                        let mut one = Value::from_u64(1, cur_v.width);
                        one.is_signed = cur_v.is_signed;
                        let mut next = if matches!(op, UnaryOp::PostIncr | UnaryOp::PreIncr) {
                            cur_v.add(&one)
                        } else {
                            cur_v.sub(&one)
                        };
                        next.is_signed = cur_v.is_signed;
                        locals.insert(n, next);
                        return Some(());
                    }
                }
                None
            }
            ExprKind::Binary {
                op: crate::ast::expr::BinaryOp::Assign,
                left,
                right,
            }
            | ExprKind::AssignExpr {
                lvalue: left,
                rvalue: right,
            } => {
                let v = eval_assignment(right, left, locals, fd, elab, depth)?;
                assign_local(left, v, locals, elab, depth)
            }
            _ => None,
        }
    }

    fn eval_fn_expr(
        e: &Expression,
        locals: &HashMap<String, Value>,
        elab: &ElaboratedModule,
        depth: u32,
    ) -> Option<Value> {
        eval_fn_expr_ctx(e, locals, elab, depth, None)
    }

    /// §7.4.2 / §11.5.1: the base name and index expressions of `a[i0]…[in]`,
    /// in source order, across both `Index` nodes and identifier-segment
    /// selects (`f[i][j]` parses as either).
    fn const_fn_index_chain(e: &Expression) -> Option<(String, Vec<&Expression>)> {
        let mut idxs: Vec<&Expression> = Vec::new();
        let mut cur = e;
        loop {
            match &cur.kind {
                ExprKind::Index { expr, index } => {
                    idxs.push(index.as_ref());
                    cur = expr.as_ref();
                }
                ExprKind::Paren(inner) => cur = inner,
                ExprKind::Ident(bx_ident13) => { let h = &**bx_ident13;
                    if h.path.len() != 1 || h.root.is_some() {
                        return None;
                    }
                    for sel in h.path[0].selects.iter().rev() {
                        idxs.push(sel);
                    }
                    idxs.reverse();
                    return Some((h.path[0].name.name.clone(), idxs));
                }
                _ => return None,
            }
        }
    }

    /// §7.4.2 / §11.5.1: `a[i0]…[in]` over an unpacked-array local, the
    /// return variable or an array formal: the element local's key for the
    /// first `dims` indices, plus any further indices as bit selects of that
    /// element. `None` when the base is not an array local or an index falls
    /// outside its dimension.
    fn array_element_ref(
        e: &Expression,
        locals: &HashMap<String, Value>,
        elab: &ElaboratedModule,
        depth: u32,
    ) -> Option<(String, Vec<i64>)> {
        let (name, idxs) = const_fn_index_chain(e)?;
        let (nd, _, _) = CONST_FN_ARRAY_LOCALS.with(|c| c.borrow().get(&name).cloned())?;
        if idxs.len() < nd.len() {
            return None;
        }
        let mut dims = Vec::with_capacity(nd.len());
        for (k, ie) in idxs.iter().enumerate().take(nd.len()) {
            let v = index_value(eval_fn_expr(ie, locals, elab, depth)?)?;
            if !nd[k].contains(&v) {
                return None;
            }
            dims.push(v);
        }
        let mut bits = Vec::new();
        for ie in &idxs[nd.len()..] {
            bits.push(index_value(eval_fn_expr(ie, locals, elab, depth)?)?);
        }
        Some((const_fn_array_key(&name, &dims), bits))
    }

    fn eval_fn_expr_ctx(
        e: &Expression,
        locals: &HashMap<String, Value>,
        elab: &ElaboratedModule,
        depth: u32,
        context: Option<(u32, Option<bool>)>,
    ) -> Option<Value> {
        // Most loop expressions contain neither casts nor calls. Borrow
        // their AST instead of cloning it in both rewriting passes.
        let mut has_cast = false;
        let mut has_call = false;
        for_each_sub_expr(e, &mut |part| match &part.kind {
            ExprKind::Call(_bx_call) => { has_call = true },
            ExprKind::SystemCall(bx_system_call)
                if bx_system_call.name == "$__xz_named_cast" || bx_system_call.name == "$__xz_type_cast" =>
            {let _name = &bx_system_call.name;
                has_cast = true;
            }
            _ => {}
        });
        let resolved = has_cast.then(|| {
            resolve_const_fn_cast_targets(
                e,
                Some(&ParamEnv::Overlay {
                    base: &elab.parameters,
                    top: &*locals,
                }),
                elab,
            )
        });
        let e = resolved.as_ref().unwrap_or(e);
        if !const_fn_expr_supported(e) {
            return None;
        }
        // §7.4.2 / §11.5.1: an element of an unpacked-array local, the return
        // variable or an array formal, with any further index selecting a bit
        // of it.
        if let Some((key, bits)) = array_element_ref(e, locals, elab, depth)
            && let Some(v) = locals.get(&key)
        {
            if bits.is_empty() {
                return Some(v.clone());
            }
            let mut out = Value::zero(bits.len() as u32);
            for (pos, &b) in bits.iter().enumerate() {
                if b < 0 || b as u32 >= v.width {
                    return None;
                }
                out.set_bit(pos, v.get_bit(b as usize));
            }
            return Some(out);
        }
        // §6.20.2 / §11.5.1: a PARAMETER's seeded element locals `name[idx]`,
        // with any further index selecting a bit of that element. Only for
        // index CHAINS: a single `p[i]` is already resolved by the generic
        // path from the parameter's packed whole.
        if let Some((name, idxs)) = const_fn_index_chain(e)
            && idxs.len() >= 2
        {
            // §7.4.2: use the longest unpacked parameter path.
            // A multidimensional array need not have row entries.
            let mut key = name;
            let mut best = None;
            let mut indices = Vec::new();
            for ie in idxs {
                let index = eval_fn_expr(ie, locals, elab, depth)?.to_i64()?;
                indices.push(index);
                key.push_str(&format!("[{index}]"));
                if let Some(value) = locals.get(&key).or_else(|| elab.parameters.get(&key)) {
                    best = Some((value, indices.len()));
                }
            }
            let (value, consumed) = best?;
            let mut value = value.clone();
            for &bit in &indices[consumed..] {
                value = value.bit_select(usize::try_from(bit).ok()?);
            }
            return Some(value);
        }
        // §11.8.2 / §13.4: both arms determine the result type, but only
        // the selected arm runs. In particular an untaken recursive call
        // must not be substituted just to discover its declared width.
        if let ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } = &e.kind
        {
            let c = eval_fn_expr(condition, locals, elab, depth)?;
            let ty = const_context::infer(e, &ParamEnv::Overlay { base: &elab.parameters, top: &*locals }, &mut const_context::Types::default());
            let arm_context = ty.integral.then_some((
                context.map_or(ty.width, |(w, _)| w.max(ty.width)),
                Some(context.and_then(|(_, s)| s).unwrap_or(ty.signed)),
            ));
            // §11.4.11: only a condition with no known 1 bit is ambiguous.
            if c.is_nonzero().is_none() && (ty.integral || ty.real) {
                let left = eval_fn_expr_ctx(then_expr, locals, elab, depth, arm_context)?;
                let right = eval_fn_expr_ctx(else_expr, locals, elab, depth, arm_context)?;
                return Some(left.merge_unknown(&right));
            }
            let taken = if c.is_true() { then_expr } else { else_expr };
            let value = eval_fn_expr_ctx(taken, locals, elab, depth, arm_context)?;
            return Some(if ty.real && !value.is_real {
                Value::from_f64(value.to_f64())
            } else {
                value
            });
        }
        let subbed = if has_call {
            Some(substitute_const_fn_calls(e, Some(&ParamEnv::Overlay { base: &elab.parameters, top: &*locals }), elab, depth + 1)?)
        } else {
            None
        };
        let e = subbed.as_ref().unwrap_or(e);
        if expr_has_call(e) {
            return None;
        }
        let mut types = const_context::Types::default();
        if let Some((width, signed)) = context {
            let ty = const_context::infer(e, &ParamEnv::Overlay { base: &elab.parameters, top: &*locals }, &mut types);
            if ty.integral {
                return const_ctx_fold(
                    e,
                    &ParamEnv::Overlay { base: &elab.parameters, top: &*locals },
                    width.max(ty.width),
                    signed.unwrap_or(ty.signed),
                    &mut types,
                );
            }
        }
        Some(eval_const_expr_val_inner(e, &ParamEnv::Overlay { base: &elab.parameters, top: &*locals }, &mut types))
    }

    let prev_strings = CONST_FN_STRING_LOCALS.with(|c| c.replace(strings));
    let prev_ret_arr = CONST_FN_RET_ARRAY.with(|c| c.replace(ret_array.clone()));
    let prev_arr_locals = CONST_FN_ARRAY_LOCALS.with(|c| {
        let mut m = HashMap::default();
        if let Some(shape) = &ret_array {
            m.insert(fname.clone(), shape.clone());
        }
        std::mem::replace(&mut *c.borrow_mut(), m)
    });
    // §7.4.2: an unpacked-array FORMAL binds per-element locals, sliced from
    // the packed whole the caller passes (`array_params::packed` order: the
    // first index tuple at the MS end).
    let mut bound = true;
    for (i, port) in fd.ports.iter().enumerate() {
        let Some((nd, elem_w, signed)) =
            const_fn_array_shape(&port.data_type, &port.dimensions, &geom, elab)
        else {
            // A formal of another shape (a queue, an open array) has no
            // elements to read: leave the call to the caller's fallback.
            if !port.dimensions.is_empty() {
                bound = false;
            }
            continue;
        };
        let Some(v) = arg_vals.get(i) else {
            continue;
        };
        let tuples = const_fn_array_tuples(&nd);
        let n = tuples.len();
        if (v.width as usize) < n * elem_w as usize {
            bound &= port.dimensions.is_empty();
            continue;
        }
        locals.remove(&port.name.name);
        for (p, t) in tuples.iter().enumerate() {
            let lo = (n - 1 - p) * elem_w as usize;
            let mut e = v.range_select(lo + elem_w as usize - 1, lo);
            e.is_signed = signed;
            let e = two_state_value(&port.name.name, "", e);
            locals.insert(const_fn_array_key(&port.name.name, t), e);
        }
        CONST_FN_ARRAY_LOCALS.with(|c| {
            c.borrow_mut()
                .insert(port.name.name.clone(), (nd, elem_w, signed));
        });
    }
    let mut fuel: u32 = 100_000;
    let ran = (|| -> Option<()> {
        if !bound {
            return None;
        }
        for st in &fd.items {
            match exec_stmt(st, &mut locals, fd, geom, elab, depth, &mut fuel)? {
                Flow::Normal => {}
                _ => break,
            }
        }
        Some(())
    })();
    CONST_FN_RET_ARRAY.with(|c| *c.borrow_mut() = prev_ret_arr);
    CONST_FN_STRING_LOCALS.with(|c| *c.borrow_mut() = prev_strings);
    CONST_FN_ARRAY_LOCALS.with(|c| *c.borrow_mut() = prev_arr_locals);
    ran?;
    if let Some((nd, _, _)) = &ret_array {
        let tuples = const_fn_array_tuples(nd);
        let mut items = Vec::with_capacity(tuples.len());
        for t in &tuples {
            let v = locals.get(&const_fn_array_key(&fname, t))?;
            if leaves && holds_two_state_x(&fd.return_type, v, &geom, elab) {
                return None;
            }
            items.push(const_value_literal(v, fd.name.span)?);
        }
        // §10.9.1: a pattern for a multi-dimensional array nests one pattern
        // level per unpacked dimension, so group the elements into rows from
        // the innermost dimension out.
        for dim in nd[1..].iter().rev() {
            items = items
                .chunks(dim.len().max(1))
                .map(|row| {
                    Expression::new(
                        ExprKind::AssignmentPattern(
                            row.iter().cloned().map(AssignmentPatternItem::Ordered).collect(),
                        ),
                        fd.name.span,
                    )
                })
                .collect();
        }
        return Some(ConstFnResult::Array(items));
    }
    let v = locals.remove(&fname)?;
    // A REAL return keeps its representation — resize() reinterprets the
    // IEEE-754 bits (f_id(5) came back 0.0).
    if is_type_real(return_type) {
        return Some(ConstFnResult::Scalar(if v.is_real {
            v
        } else {
            Value::from_f64(v.to_f64())
        }));
    }
    if is_string_data_type(return_type) {
        return Some(ConstFnResult::Text(v));
    }
    // §13.4.1: the result takes the DECLARED return type — a
    // `function [3:0]` returning 20 yields 4, not 20. Unresolvable return
    // widths bail (deferral) rather than guessing.
    let rw = return_width;
    if rw == 0 {
        return None;
    }
    let mut v = v.resize(rw);
    if leaves && holds_two_state_x(&fd.return_type, &v, &geom, elab) {
        return None;
    }
    v.is_signed = is_type_signed(return_type);
    Some(ConstFnResult::Scalar(v))
}

/// STRICT support check: only expression shapes we KNOW
/// eval_const_expr_val computes faithfully. Anything else (size casts,
/// part-selects, side-effect operators, unknown system calls) bails the
/// whole const-fn evaluation so the parameter falls back to sim-time
/// deferral rather than silently computing a wrong value.
pub(super) fn const_fn_expr_supported(e: &Expression) -> bool {
    use crate::ast::expr::{BinaryOp, UnaryOp};
    match &e.kind {
        ExprKind::Number(_) | ExprKind::StringLiteral(_) => true,
        // 1 segment: local/param. 2 segments: a SCOPED package param
        // (`q::DEPTH`) — eval_const_expr_val resolves it via the `q::DEPTH`
        // alias, so `LOG2(q::DEPTH)` args are safe to admit.
        // §7.2.1: 3+ segments are a nested member of a packed-struct local,
        // formal or return variable (`f.mid.u`; a constant function names no
        // hierarchy, §13.4.3); they read and write through its flattened
        // layout, which has no per-segment selects.
        ExprKind::Ident(bx_ident14) => { let h = &**bx_ident14;
            (h.path.len() <= 2
                && h.path
                    .iter()
                    .all(|seg| seg.selects.iter().all(const_fn_expr_supported)))
                || h.path.iter().all(|seg| seg.selects.is_empty())
        }
        ExprKind::Index { expr, index } => {
            const_fn_expr_supported(expr) && const_fn_expr_supported(index)
        }
        ExprKind::RangeSelect(bx_range_select1) => {let (expr, left, right) = (&bx_range_select1.expr, &bx_range_select1.left, &bx_range_select1.right);
            const_fn_expr_supported(expr)
                && const_fn_expr_supported(left)
                && const_fn_expr_supported(right)
        }
        // `q::DEPTH` also parses as MemberAccess{Ident(q), DEPTH};
        // eval_const_expr_val resolves it through the scoped alias (and falls
        // back to struct-param field slicing, also supported).
        // `ENC[fmt].exp_bits` is a field of one packed element. The index
        // arm slices the element and the member arm slices the field; without
        // admitting it, `fp_width` bailed and a generated instance kept the
        // localparam at 0 (`slice_result[-1:0]`).
        ExprKind::MemberAccess(bx_member_access2) => { let base = &bx_member_access2.expr; match &base.kind {
            ExprKind::Ident(bx_ident15)
                if (&**bx_ident15).path.len() == 1 && (&**bx_ident15).path[0].selects.is_empty() =>
            { let _h = &**bx_ident15;
                true
            }
            ExprKind::Index { .. } => {
                const_fn_expr_supported(base)
             },
            ExprKind::MemberAccess(_bx_member_access3) => {
                const_fn_expr_supported(base)
             }
            _ => false,
        } },
        ExprKind::Paren(i) => const_fn_expr_supported(i),
        ExprKind::Unary { op, operand } => {
            !matches!(
                op,
                UnaryOp::PreIncr | UnaryOp::PostIncr | UnaryOp::PreDecr | UnaryOp::PostDecr
            ) && const_fn_expr_supported(operand)
        }
        ExprKind::Binary { op, left, right } => {
            !matches!(op, BinaryOp::Assign)
                && const_fn_expr_supported(left)
                && const_fn_expr_supported(right)
        }
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => {
            const_fn_expr_supported(condition)
                && const_fn_expr_supported(then_expr)
                && const_fn_expr_supported(else_expr)
        }
        ExprKind::Concatenation(items) => items.iter().all(const_fn_expr_supported),
        ExprKind::Replication(bx_replication) => {let (count, exprs) = (&bx_replication.count, &bx_replication.exprs);
            const_fn_expr_supported(count) && exprs.iter().all(const_fn_expr_supported)
        }
        ExprKind::Call(bx_call1) => { let args = &bx_call1.args; args.iter().all(const_fn_expr_supported) },
        // §6.24.1: `signed'(e)` / `unsigned'(e)` reach here lowered onto
        // `$signed` / `$unsigned`. They only REINTERPRET signedness — no width
        // is resolved and no type table is consulted — so `eval_const_expr_val`
        // computes them faithfully with nothing more than `params`, which is
        // the bar this list is guarding.
        //
        //
        // §6.24.1 casts. A size cast (`32'(e)`) takes its width from an
        // expression this list already vets. A type cast (`int'(e)`,
        // `logic [N-1:0]'(e)`, an enum) is admitted only when the target
        // type alone fixes its width and signing: `eval_const_expr_val` then
        // sizes it without the `TYPEDEFS_TLS` width table, where a missing
        // entry silently yields width 1. A cast to a typedef reaches here
        // already replaced by its declared type
        // (`resolve_const_fn_cast_targets`); one that could not be resolved
        // (`$__xz_named_cast`, a type reference) still bails.
        ExprKind::SystemCall(bx_system_call1) if bx_system_call1.name == "$__xz_size_cast" => {let (_name, args) = (&bx_system_call1.name, &bx_system_call1.args);
            args.len() == 2 && args.iter().all(const_fn_expr_supported)
        }
        ExprKind::SystemCall(bx_system_call2) if bx_system_call2.name == "$__xz_type_cast" => {let (_name, args) = (&bx_system_call2.name, &bx_system_call2.args);
            args.len() == 2
                && matches!(&args[0].kind, ExprKind::TypeLiteral(dt) if const_fn_cast_type_static(dt))
                && const_fn_expr_supported(&args[1])
        }
        ExprKind::SystemCall(bx_system_call3) => {let (name, args) = (&bx_system_call3.name, &bx_system_call3.args);
            (matches!(name.as_str(), "$clog2" | "$bits" | "$signed" | "$unsigned")
                || (name == crate::ast::expr::TOLERANCE_BOUND_FN && args.len() == 3)
                || (matches!(
                    name.as_str(),
                    "$rtoi"
                        | "$itor"
                        | "$realtobits"
                        | "$bitstoreal"
                        | "$shortrealtobits"
                        | "$bitstoshortreal"
                ) && args.len() == 1)
                || const_real_math_arity(name) == Some(args.len()))
                && args.iter().all(const_fn_expr_supported)
        }
        _ => false,
    }
}

/// §6.24.1: a cast target type whose width and signing follow from the type
/// itself: an integer atom, or an integer vector or enum whose dimension
/// bounds `const_fn_expr_supported` admits. Anything naming another type
/// (a type reference, a struct member type) would need the width table.
fn const_fn_cast_type_static(dt: &DataType) -> bool {
    let dims_ok = |dims: &[PackedDimension]| {
        dims.iter().all(|d| {
            matches!(d, PackedDimension::Range { left, right, .. }
                if const_fn_expr_supported(left) && const_fn_expr_supported(right))
        })
    };
    match dt {
        DataType::IntegerAtom { .. } => true,
        DataType::IntegerVector { dimensions, .. } => dims_ok(dimensions),
        DataType::Enum(e) => {
            dims_ok(&e.dimensions) && e.base_type.as_deref().is_none_or(const_fn_cast_type_static)
        }
        DataType::Struct(s) if s.packed => {
            dims_ok(&s.dimensions)
                && !s.members.is_empty()
                && s.members.iter().all(|m| {
                    !m.declarators.is_empty()
                        && m.declarators.iter().all(|d| d.dimensions.is_empty())
                        && const_fn_cast_type_static(&m.data_type)
                })
        }
        _ => false,
    }
}

thread_local! {
    /// Set while an instantiated module is elaborated. Its own typedefs are
    /// kept in a per-instance table, not in `elab.typedef_types`, so there a
    /// bare typedef name could resolve to a same-named typedef of another
    /// scope; `const_fn_cast_typedef` resolves it through
    /// `CONST_FN_LOCAL_TYPES` instead.
    pub(super) static CONST_FN_IN_INSTANCE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The instance's own typedefs and type parameters while its body
    /// localparams are folded, so a bare cast target inside an instantiated
    /// module resolves in that instance and nowhere else.
    pub(super) static CONST_FN_LOCAL_TYPES: std::cell::RefCell<Option<HashMap<String, DataType>>> =
        const { std::cell::RefCell::new(None) };
    /// The instance's own typedef UNPACKED dimensions while its body
    /// localparams are folded — the shared table does not hold them yet.
    pub(super) static CONST_FN_LOCAL_DIMS:
        std::cell::RefCell<Option<HashMap<String, Vec<crate::ast::types::UnpackedDimension>>>> =
        const { std::cell::RefCell::new(None) };
    /// The functions the instance being elaborated declares itself. A
    /// constant function it calls but does not declare (a `$unit` one)
    /// resolves the typedefs it casts to in its own scope, not through
    /// `CONST_FN_LOCAL_TYPES`.
    pub(super) static CONST_FN_LOCAL_FUNCS: std::cell::RefCell<Option<HashSet<String>>> =
        const { std::cell::RefCell::new(None) };
    /// The declarations of the functions the instance being elaborated
    /// declares ITSELF, by bare name. `elab.functions` is keyed by the bare
    /// name design-wide and `insert_if_absent_with` keeps the first one, so
    /// two modules that each define a helper of the same name (verilog-axi's
    /// `axi_interconnect` and an `axi_apb_bridge` both declare
    /// `calcBaseAddrs`) folded a call in one module through the OTHER's body —
    /// with mismatched parameters, which collapsed a 128-bit address map to a
    /// 32-bit zero and mis-decoded every APB slave. A call the instance
    /// declares at its own scope resolves here first.
    pub(super) static CONST_FN_LOCAL_BODIES:
        std::cell::RefCell<Option<HashMap<String, FunctionDeclaration>>> =
        const { std::cell::RefCell::new(None) };
    /// Set while a `$unit` constant function called from inside an instance
    /// is folded: its bare cast targets resolve in `CONST_FN_UNIT_TYPES`.
    pub(super) static CONST_FN_IN_UNIT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// (name, span start, span end) of each `$unit` function or task. They
    /// are injected into every module's items, where they look like the
    /// module's own; see `set_unit_function_sites`. Besides constant
    /// folding, the end-of-elaboration pass marks the bare entries that
    /// are these copies (`ElaboratedModule::unit_subr_scope`), so `%m`
    /// inside one renders at unit scope.
    pub(super) static UNIT_FUNCTION_SITES: std::cell::RefCell<HashSet<(String, u32, u32)>> =
        std::cell::RefCell::new(HashSet::default());
    /// The `$unit` typedefs' declared types, taken once they are all
    /// registered. The shared typedef table is overwritten by an instance's
    /// same-named body typedefs, so it cannot answer for `$unit` there.
    pub(super) static CONST_FN_UNIT_TYPES: std::cell::RefCell<Option<HashMap<String, DataType>>> =
        const { std::cell::RefCell::new(None) };
    /// The package that declares the constant function being folded, if
    /// any. Its body sees that package's typedefs (and what it imports), not
    /// those of the scope that called it.
    pub(super) static CONST_FN_PACKAGE: std::cell::RefCell<Option<String>> =
        const { std::cell::RefCell::new(None) };
}

/// §26.3: an unqualified nested call starts in the function's package.
pub(super) fn const_fn_lexical_key(name: &str) -> Option<String> {
    CONST_FN_PACKAGE.with(|c| {
        c.borrow().as_ref().map(|pkg| format!("{pkg}::{name}"))
    })
}

/// §13.4.3, §26.3: resolve a function's declaration in the same scope for
/// both evaluation and operations on its declared return type.
fn const_fn_decl<'a>(
    elab: &'a ElaboratedModule,
    name: &str,
    scoped: Option<&str>,
) -> Option<(Option<&'a str>, std::borrow::Cow<'a, FunctionDeclaration>)> {
    use std::borrow::Cow;
    if scoped.is_none()
        && let Some(local) = CONST_FN_LOCAL_BODIES.with(|bodies| {
            bodies.borrow().as_ref().and_then(|bodies| bodies.get(name).cloned())
        })
    {
        return Some((None, Cow::Owned(local)));
    }
    let (key, decl) = scoped
        .and_then(|key| elab.functions.get_key_value(key))
        .or_else(|| elab.functions.get_key_value(name))?;
    Some((Some(key.as_str()), Cow::Borrowed(decl)))
}

/// The package that declares `fd`, found through its qualified registration
/// (`pkg::f`), so a module function that happens to share a package
/// function's name is not attributed to the package.
fn const_fn_owner_package(
    fname: &str,
    scoped_key: Option<&str>,
    fd: &FunctionDeclaration,
    elab: &ElaboratedModule,
) -> Option<String> {
    let pkg = match scoped_key.and_then(|k| k.split_once("::")) {
        Some((pkg, _)) => pkg.to_string(),
        None => elab.pkg_subr_owner.get(fname)?.clone(),
    };
    let registered = elab.functions.get(&format!("{pkg}::{fname}"))?;
    (registered.span == fd.span).then_some(pkg)
}

/// A typedef `leaf` as seen from package `pkg`: its own declaration, else the
/// one package that declares that name (an imported typedef), else the bare
/// entry, which no package declares and so is the `$unit` one. `None` when
/// several packages declare it, rather than guess which one is imported.
fn const_fn_package_typedef<'a>(
    pkg: &str,
    leaf: &str,
    elab: &'a ElaboratedModule,
) -> Option<&'a DataType> {
    if let Some(dt) = elab.typedef_types.get(&format!("{pkg}::{leaf}")) {
        return Some(dt);
    }
    const_fn_imported_typedef(leaf, elab)
}

/// A typedef `leaf` that the current scope does not declare: the one package
/// that declares it (an imported typedef), else the bare `$unit` entry.
/// `None` when several packages declare it.
fn const_fn_imported_typedef<'a>(leaf: &str, elab: &'a ElaboratedModule) -> Option<&'a DataType> {
    let suffix = format!("::{leaf}");
    let mut found = elab
        .typedef_types
        .iter()
        .filter(|(k, _)| k.ends_with(&suffix) && k.matches("::").count() == 1);
    match found.next() {
        None => elab.typedef_types.get(leaf),
        Some((_, dt)) => found.next().is_none().then_some(dt),
    }
}

/// A bare type name inside an instantiated module: the instance's own typedef
/// or type parameter (`CONST_FN_LOCAL_TYPES`), else a package typedef it
/// imports or a `$unit` one. `None` outside the instance's body localparams,
/// where its own typedefs are not known: the cast then defers rather than pick
/// a same-named type of another scope.
fn const_fn_local_typedef(name: &str, elab: &ElaboratedModule) -> Option<DataType> {
    CONST_FN_LOCAL_TYPES.with(|c| {
        let local = c.borrow();
        let local = local.as_ref()?;
        local
            .get(name)
            .or_else(|| const_fn_imported_typedef(name, elab))
            .cloned()
    })
}

/// Record the `$unit` functions and tasks of the design being elaborated
/// (name and declaration span), so an injected copy in a module is not
/// taken for a subroutine the module declares itself.
pub(crate) fn set_unit_function_sites(sites: HashSet<(String, u32, u32)>) {
    UNIT_FUNCTION_SITES.with(|c| *c.borrow_mut() = sites);
}

/// A bare type name inside a `$unit` constant function folded for an
/// instance: the `$unit` typedef of that name, else the one package that
/// declares it (an imported typedef).
fn const_fn_unit_typedef(name: &str, elab: &ElaboratedModule) -> Option<DataType> {
    CONST_FN_UNIT_TYPES
        .with(|c| c.borrow().as_ref()?.get(name).cloned())
        .or_else(|| const_fn_imported_typedef(name, elab).cloned())
}

/// The declared type of the typedef a cast target names (`dir_e`, `p::dir_e`,
/// or a type literal referring to one), followed through typedefs of
/// typedefs. `None` when the target is not a typedef of `elab`, e.g. a
/// parameter used as a size (`AW'(v)`). A bare name resolves in the package
/// that declares the function being folded (`CONST_FN_PACKAGE`); outside a
/// package function it is refused inside an instantiated module (see
/// `CONST_FN_IN_INSTANCE`).
fn const_fn_cast_typedef(target: &Expression, elab: &ElaboratedModule) -> Option<DataType> {
    let (leaf, scoped) = match &target.kind {
        ExprKind::Ident(bx_ident16) if (&**bx_ident16).path.iter().all(|s| s.selects.is_empty()) => { let h = &**bx_ident16; match h.path.len() {
            1 => (h.path[0].name.name.clone(), None),
            2 => (
                h.path[1].name.name.clone(),
                Some(format!("{}::{}", h.path[0].name.name, h.path[1].name.name)),
            ),
            _ => return None,
        } },
        ExprKind::MemberAccess(bx_member_access4) => { let (base, member) = (&bx_member_access4.expr, &bx_member_access4.member); match &base.kind {
            ExprKind::Ident(bx_ident17) if (&**bx_ident17).path.len() == 1 && (&**bx_ident17).path[0].selects.is_empty() => { let bh = &**bx_ident17; (
                member.name.clone(),
                Some(format!("{}::{}", bh.path[0].name.name, member.name)),
            ) },
            _ => return None,
        } },
        ExprKind::TypeLiteral(dt) => match dt.as_ref() {
            DataType::TypeReference {
                name, dimensions, ..
            } if dimensions.is_empty() => (
                name.name.name.clone(),
                (!name.scopes.is_empty()).then(|| name.qualified()),
            ),
            _ => return None,
        },
        _ => return None,
    };
    let pkg = CONST_FN_PACKAGE.with(|c| c.borrow().clone());
    let mut dt = match (&scoped, &pkg) {
        (Some(k), _) => elab.typedef_types.get(k)?.clone(),
        (None, Some(pkg)) => const_fn_package_typedef(pkg, &leaf, elab)?.clone(),
        (None, None) if CONST_FN_IN_UNIT.with(|c| c.get()) => const_fn_unit_typedef(&leaf, elab)?,
        (None, None) if CONST_FN_IN_INSTANCE.with(|c| c.get()) => {
            const_fn_local_typedef(&leaf, elab)?
        }
        (None, None) => elab.typedef_types.get(&leaf)?.clone(),
    };
    for _ in 0..16 {
        match &dt {
            DataType::TypeReference {
                name, dimensions, ..
            } if dimensions.is_empty() => {
                dt = match &pkg {
                    Some(pkg) if name.scopes.is_empty() => {
                        const_fn_package_typedef(pkg, &name.name.name, elab)?.clone()
                    }
                    None if name.scopes.is_empty() && CONST_FN_IN_UNIT.with(|c| c.get()) => {
                        const_fn_unit_typedef(&name.name.name, elab)?
                    }
                    None if name.scopes.is_empty() && CONST_FN_IN_INSTANCE.with(|c| c.get()) => {
                        const_fn_local_typedef(&name.name.name, elab)?
                    }
                    _ => lookup_scoped_type(name, &elab.typedef_types)?.clone(),
                };
            }
            DataType::TypeReference { .. } => return None,
            _ => return const_fn_inline_cast_type(dt, pkg.as_deref(), elab, 0),
        }
    }
    None
}

/// Recursively resolve nested `TypeReference`s inside a cast target's packed
/// struct/union member types or enum base type so `const_fn_cast_type_static`
/// and `resolve_type_width_env` can size the cast without relying on ambient
/// `TYPEDEFS_TLS`.
fn const_fn_inline_cast_type(
    dt: DataType,
    pkg: Option<&str>,
    elab: &ElaboratedModule,
    depth: usize,
) -> Option<DataType> {
    if depth >= 16 {
        return None;
    }
    match dt {
        DataType::TypeReference {
            name, dimensions, ..
        } if dimensions.is_empty() => {
            let resolved = match pkg {
                Some(p) if name.scopes.is_empty() => {
                    const_fn_package_typedef(p, &name.name.name, elab)?.clone()
                }
                None if name.scopes.is_empty() && CONST_FN_IN_UNIT.with(|c| c.get()) => {
                    const_fn_unit_typedef(&name.name.name, elab)?
                }
                None if name.scopes.is_empty() && CONST_FN_IN_INSTANCE.with(|c| c.get()) => {
                    const_fn_local_typedef(&name.name.name, elab)?
                }
                _ => lookup_scoped_type(&name, &elab.typedef_types)?.clone(),
            };
            const_fn_inline_cast_type(resolved, pkg, elab, depth + 1)
        }
        DataType::Enum(mut e) => {
            if let Some(base) = e.base_type.take() {
                e.base_type = Some(Box::new(const_fn_inline_cast_type(
                    *base,
                    pkg,
                    elab,
                    depth + 1,
                )?));
            }
            Some(DataType::Enum(e))
        }
        DataType::Struct(mut s) if s.packed => {
            for m in &mut s.members {
                let mdt = std::mem::replace(&mut m.data_type, DataType::Void(Span::dummy()));
                m.data_type = const_fn_inline_cast_type(mdt, pkg, elab, depth + 1)?;
            }
            Some(DataType::Struct(s))
        }
        other => Some(other),
    }
}

/// §6.24.1: inside a constant function, replace each cast to a typedef
/// (`dir_e'(d)` lowers to `$__xz_named_cast`, `T'(e)` with a type operand to
/// `$__xz_type_cast` of a type reference) with a `$__xz_type_cast` of the
/// typedef's declared type, so `const_fn_expr_supported` can judge the cast
/// from the type itself. A named positive integral value in the call's
/// parameter/local scope is a size cast instead (§6.24.1, §13.4.3).
/// Other expressions are rebuilt unchanged.
/// §26.3: is `t` a BARE const-fn param (`PW`) that the active package
/// (`CONST_FN_PACKAGE`) declares, so a size cast `PW'(e)` inside a package
/// function body should lower to `$__xz_size_cast`? `is_const_expr` only
/// consults the caller's param map, which does not re-import the package's
/// own bare name; this resolves through the qualified fallback the way
/// `eval_const_expr_val_inner` does.
fn const_fn_bare_param_is_const<P: ParamLookup>(t: &Expression, params: Option<&P>) -> bool {
    let ExprKind::Ident(h) = &t.kind else {
        return false;
    };
    if h.path.len() != 1 {
        return false;
    }
    let name = h.path[0].name.name.as_str();
    if params.is_some_and(|p| p.contains_key(name)) {
        return true;
    }
    CONST_FN_PACKAGE.with(|c| {
        let Some(pkg) = c.borrow().clone() else {
            return false;
        };
        param_fallback_get(&format!("{pkg}::{name}")).is_some()
            || param_fallback_get(&format!("{pkg}.{name}")).is_some()
    })
}

fn resolve_const_fn_cast_targets<P: ParamLookup>(
    e: &Expression,
    params: Option<&P>,
    elab: &ElaboratedModule,
) -> Expression {
    let rec = |x: &Expression| resolve_const_fn_cast_targets(x, params, elab);
    let rebuild = |k: ExprKind| Expression::new(k, e.span);
    match &e.kind {
        ExprKind::SystemCall(bx_system_call4)
            if bx_system_call4.args.len() == 2 && (bx_system_call4.name == "$__xz_named_cast" || bx_system_call4.name == "$__xz_type_cast") =>
        {let (name, args) = (&bx_system_call4.name, &bx_system_call4.args);
            match const_fn_cast_typedef(&args[0], elab) {
                Some(dt) => rebuild(ExprKind::SystemCall(Box::new(SystemCallData {
                    name: "$__xz_type_cast".to_string(),
                    args: vec![
                        Expression::new(ExprKind::TypeLiteral(Box::new(dt)), args[0].span),
                        rec(&args[1]),
                    ],
                }))),
                // `W'(x)` is parsed as a named cast too. The instance's
                // value parameters are already in `params`; leaving this as
                // a named cast made the support check reject the whole call.
                // Only admit a known positive integral size, so an unresolved
                // type/name still takes the prior deferral path.
                None if name == "$__xz_named_cast"
                    && (is_const_expr(&args[0], params.expect("cast params"))
                        // §26.3 / §13.4.3: inside a package function body a
                        // bare size cast names the package's OWN parameter
                        // (`PW'(x)` where `widths::PW`). `is_const_expr` above
                        // only sees the caller's map, which does not re-import
                        // the bare name; resolve it through the active package
                        // like `eval_const_expr_val_inner` does, so the
                        // size-cast lowering still happens.
                        || const_fn_bare_param_is_const(&args[0], params)) &&
                {
                    let size = eval_const_expr_val_inner(
                        &args[0],
                        params.expect("cast params"),
                        &mut const_context::Types::default(),
                    );
                    !size.is_real && size.to_i64().is_some_and(|n| n > 0)
                } =>
                {
                    rebuild(ExprKind::SystemCall(Box::new(SystemCallData {
                        name: "$__xz_size_cast".to_string(),
                        args: vec![args[0].clone(), rec(&args[1])],
                    })))
                }
                None => rebuild(ExprKind::SystemCall(Box::new(SystemCallData {
                    name: name.clone(),
                    args: vec![args[0].clone(), rec(&args[1])],
                }))),
            }
        }
        ExprKind::SystemCall(bx_system_call5) => { let (name, args) = (&bx_system_call5.name, &bx_system_call5.args); rebuild(ExprKind::SystemCall(Box::new(SystemCallData {
            name: name.clone(),
            args: args.iter().map(rec).collect(),
        }))) },
        ExprKind::Call(bx_call2) => { let (func, args) = (&bx_call2.func, &bx_call2.args); rebuild(ExprKind::Call(Box::new(CallData {
            func: func.clone(),
            args: args.iter().map(rec).collect(),
        }))) },
        ExprKind::Binary { op, left, right } => rebuild(ExprKind::Binary {
            op: *op,
            left: Box::new(rec(left)),
            right: Box::new(rec(right)),
        }),
        ExprKind::Unary { op, operand } => rebuild(ExprKind::Unary {
            op: *op,
            operand: Box::new(rec(operand)),
        }),
        ExprKind::Paren(inner) => rebuild(ExprKind::Paren(Box::new(rec(inner)))),
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => rebuild(ExprKind::Conditional {
            condition: Box::new(rec(condition)),
            then_expr: Box::new(rec(then_expr)),
            else_expr: Box::new(rec(else_expr)),
        }),
        ExprKind::Concatenation(items) => {
            rebuild(ExprKind::Concatenation(items.iter().map(rec).collect()))
        }
        ExprKind::Replication(bx_replication1) => { let (count, exprs) = (&bx_replication1.count, &bx_replication1.exprs); rebuild(ExprKind::Replication(Box::new(ReplicationData {
            count: Box::new(rec(count)),
            exprs: exprs.iter().map(rec).collect(),
        }))) },
        _ => e.clone(),
    }
}

/// The name a constant-function call `func(...)` resolves by, and the
/// package-qualified key it prefers (`pkg::f`, see `substitute_const_fn_calls`).
pub(super) fn const_fn_call_name(func: &Expression) -> Option<(String, Option<String>)> {
    match &func.kind {
        ExprKind::Ident(bx_ident18) => { let h = &**bx_ident18;
            let leaf = h.path.last().map(|s| s.name.name.clone())?;
            let sk = (h.path.len() >= 2)
                .then(|| format!("{}::{}", h.path[h.path.len() - 2].name.name, leaf));
            Some((leaf, sk))
        }
        ExprKind::MemberAccess(bx_member_access5) => {let (base, member) = (&bx_member_access5.expr, &bx_member_access5.member);
            let sk = match &base.kind {
                ExprKind::Ident(bx_ident19) if (&**bx_ident19).path.len() == 1 => { let bh = &**bx_ident19;
                    Some(format!("{}::{}", bh.path[0].name.name, member.name))
                }
                _ => None,
            };
            Some((member.name.clone(), sk))
        }
        _ => None,
    }
}

/// §13.4.3, §8.10, §13.8: a call of a static function of a class, possibly a
/// specialization (`C#(PW)::id()`, `C::f(3)`), in a constant expression. The
/// function is a parameterized function of §13.8: its body is evaluated as a
/// constant function with the constants of the class (its parameters bound
/// from the `#(...)` arguments, read in the calling scope) in view. None
/// when `func` names no static function of a class, or it cannot be folded.
fn const_class_static_call<P: ParamLookup>(
    func: &Expression,
    args: &[Expression],
    params: Option<&P>,
    elab: &ElaboratedModule,
    depth: u32,
) -> Option<Value> {
    let (base, method): (&Expression, &str) = match &func.kind {
        ExprKind::MemberAccess(bx_member_access6) => { let (expr, member) = (&bx_member_access6.expr, &bx_member_access6.member); (expr, member.name.as_str()) },
        _ => return None,
    };
    let (scope, spec_args) = match &base.kind {
        ExprKind::Specialization(bx_specialization) => { let (inner, type_args_text) = (&bx_specialization.base, &bx_specialization.type_args_text); (&**inner, parse_spec_args(type_args_text)) },
        _ => (base, Vec::new()),
    };
    let cls_name = match &scope.kind {
        ExprKind::Ident(bx_ident20) if (&**bx_ident20).path.iter().all(|s| s.selects.is_empty()) => { let h = &**bx_ident20;
            h.path.last()?.name.name.as_str()
        }
        ExprKind::MemberAccess(bx_member_access7) => { let member = &bx_member_access7.member; member.name.as_str() },
        _ => return None,
    };
    let cls = elab.classes.get(cls_name)?;
    let m = cls.methods.get(method)?;
    let crate::ast::decl::ClassMethodKind::Function(fd) = &m.kind else {
        return None;
    };
    if !m
        .qualifiers
        .iter()
        .any(|q| matches!(q, crate::ast::decl::ClassQualifier::Static))
    {
        return None;
    }
    let mut env = params.map(|p| p.to_hashmap().into_owned()).unwrap_or_default();
    let mut consts = Vec::new();
    if class_spec_consts(cls_name, &spec_args, &env, 0, &mut consts).is_some() {
        env.extend(consts);
    } else if !spec_args.is_empty() {
        return None;
    }
    let mut argv = Vec::with_capacity(args.len());
    for a in args {
        let a = resolve_const_fn_cast_targets(a, params, elab);
        if !const_fn_expr_supported(&a) {
            return None;
        }
        let sa = substitute_const_fn_calls(&a, params, elab, depth)?;
        if expr_has_call(&sa) {
            return None;
        }
        argv.push(const_function_actual(
            fd.ports.get(argv.len()),
            &sa,
            params,
            elab,
        ));
    }
    match eval_const_user_function(fd, &argv, Some(&env), elab, depth + 1)? {
        ConstFnResult::Scalar(v) | ConstFnResult::Text(v) => Some(v),
        ConstFnResult::Array(_) => None,
    }
}

/// Rewrite `expr`, replacing each call to a KNOWN simple user function with the
/// literal it evaluates to (arguments const-evaluated against `params`).
/// Returns None when a call can't be resolved — callers then fall back to
/// the old deferral behavior.
pub(super) fn substitute_const_fn_calls<P: ParamLookup>(
    expr: &Expression,
    params: Option<&P>,
    elab: &ElaboratedModule,
    depth: u32,
) -> Option<Expression> {
    let substitute = || substitute_calls_in(expr, params, elab, depth);
    if matches!(expr.kind, ExprKind::Call(_)) {
        call_or_as_before(substitute)
    } else {
        substitute()
    }
}

fn substitute_calls_in<P: ParamLookup>(
    expr: &Expression,
    params: Option<&P>,
    elab: &ElaboratedModule,
    depth: u32,
) -> Option<Expression> {
    if depth > 64 {
        return None;
    }
    let rebuild = |k: ExprKind| Expression::new(k, expr.span);
    let sub = |e: &Expression| substitute_const_fn_calls(e, params, elab, depth);
    Some(match &expr.kind {
        // §10.9, §13.4.3: fold calls before packing the pattern by slot.
        ExprKind::AssignmentPattern(items) => {
            use crate::ast::expr::AssignmentPatternItem::*;
            let mut items = items.clone();
            for item in &mut items {
                let value = match item {
                    Ordered(e) | Named(_, e) | Typed(_, e) | Default(e) | Keyed(_, e) => e,
                };
                *value = sub(value)?;
            }
            rebuild(ExprKind::AssignmentPattern(items))
        }
        ExprKind::TypedPattern { ty, pattern } => rebuild(ExprKind::TypedPattern {
            ty: ty.clone(), pattern: Box::new(sub(pattern)?),
        }),
        ExprKind::Call(bx_call3) => {let (func, args) = (&bx_call3.func, &bx_call3.args);
            // §26.3: a scoped call `pkg::f(...)` reaches this pass as
            // MemberAccess{Ident(pkg), f} in inlined-submodule items (the
            // top-module path sees a flat 2-segment Ident) — both forms
            // resolve, preferring the package-qualified registration.
            if let Some(v) = const_class_static_call(func, args, params, elab, depth) {
                return const_value_literal(&v, expr.span);
            }
            // §11.2.1: a built-in method of a parameter, `STR.len()`.
            let method = match params {
                Some(p) => const_method_literal(expr, p, elab),
                None => const_method_literal(expr, &elab.parameters, elab),
            };
            if method.is_some() {
                return method;
            }
            // The same of a constant function's result, `f(X).len()`.
            if let ExprKind::MemberAccess(access) = &func.kind
                && matches!(access.expr.kind, ExprKind::Call(_))
                && let Some(base) = sub(&access.expr)
                && !matches!(base.kind, ExprKind::Call(_))
            {
                let mut access = access.clone();
                access.expr = Box::new(base);
                let func = Expression::new(ExprKind::MemberAccess(access), func.span);
                let call = CallData { func: Box::new(func), args: args.clone() };
                return sub(&rebuild(ExprKind::Call(Box::new(call))));
            }
            let (fname, scoped_key) = match &func.kind {
                ExprKind::Ident(_) => const_fn_call_name(func)?,
            ExprKind::MemberAccess(_bx_member_access8) => const_fn_call_name(func)?,
                other => {
                    param_trace(
                        "const-fn:unsupported-func-shape",
                        "call",
                        &format!("{:?}", std::mem::discriminant(other)),
                    );
                    return None;
                }
            };
            let scoped_key = scoped_key.or_else(|| const_fn_lexical_key(&fname));
            let Some((resolved_key, mut fd)) = const_fn_decl(elab, &fname, scoped_key.as_deref()) else {
                param_trace("const-fn:MISS", &fname, "no function registration");
                return None;
            };
            if let Some(key) = resolved_key
                && let Some(items) = crate::ast::cache::without_scope_caches(|| {
                    elab.materialize_function_body(key, &fd)
                })
            {
                fd.to_mut().items = items;
            }
            let owner = const_fn_owner_package(&fname, scoped_key.as_deref(), &fd, elab);
            // §13.4.3/§6.24.1: a function the instance calls but does not
            // declare (a `$unit` one) casts to the typedefs of ITS scope.
            // Folded as the instance's own, `w_t'(x)` took the instance's
            // `w_t` when the body declared one of that name.
            let foreign = owner.is_none()
                && scoped_key.is_none()
                && CONST_FN_LOCAL_FUNCS
                    .with(|c| c.borrow().as_ref().is_some_and(|own| !own.contains(&fname)));
            let mut argv = Vec::with_capacity(args.len());
            for a in args {
                // §6.24.1: a typedef cast in an actual (`num_operands(opgroup_e'(i))`,
                // including a generate-for genvar) is lowered to `$__xz_named_cast`.
                // The support check rejects that intrinsic, so the whole call
                // bailed and the localparam stayed 0 — fpnew's per-opgroup
                // operand count, and every width derived from it. Resolve the
                // cast to its declared type first, the same way the function
                // body does, and then judge the converted expression.
                let a = resolve_const_fn_cast_targets(a, params, elab);
                // §10.9.2, §13.5: a pattern actual of a packed-struct formal
                // is packed by the formal's members, by name or position
                // (#680); the support check below admits no pattern.
                if let Some(v) = const_fn_struct_pattern_actual(
                    &fd,
                    argv.len(),
                    &a,
                    params,
                    elab,
                    &owner,
                    foreign,
                ) {
                    argv.push(v);
                    continue;
                }
                if !const_fn_expr_supported(&a) {
                    return None;
                }
                let sa = sub(&a)?;
                if expr_has_call(&sa) {
                    return None;
                }
                argv.push(const_function_actual(
                    fd.ports.get(argv.len()),
                    &sa,
                    params,
                    elab,
                ));
            }
            let prev_in_unit = CONST_FN_IN_UNIT.with(|c| c.replace(foreign));
            let prev_owner = CONST_FN_PACKAGE.with(|c| c.replace(owner));
            let v = eval_const_user_function(&fd, &argv, params, elab, depth);
            CONST_FN_PACKAGE.with(|c| *c.borrow_mut() = prev_owner);
            CONST_FN_IN_UNIT.with(|c| c.set(prev_in_unit));
            match v? {
                ConstFnResult::Scalar(v) => const_value_literal(&v, expr.span)?,
                ConstFnResult::Text(v) => {
                    Expression::new(ExprKind::StringLiteral(v.to_sv_string()), expr.span)
                }
                ConstFnResult::Array(items) => Expression::new(
                    ExprKind::AssignmentPattern(
                        items.into_iter().map(AssignmentPatternItem::Ordered).collect(),
                    ),
                    expr.span,
                ),
            }
        }
        ExprKind::Binary { op, left, right } => rebuild(ExprKind::Binary {
            op: *op,
            left: Box::new(sub(left)?),
            right: Box::new(sub(right)?),
        }),
        ExprKind::Unary { op, operand } => rebuild(ExprKind::Unary {
            op: *op,
            operand: Box::new(sub(operand)?),
        }),
        ExprKind::Paren(inner) => rebuild(ExprKind::Paren(Box::new(sub(inner)?))),
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => rebuild(ExprKind::Conditional {
            condition: Box::new(sub(condition)?),
            then_expr: Box::new(sub(then_expr)?),
            else_expr: Box::new(sub(else_expr)?),
        }),
        ExprKind::Concatenation(items) => rebuild(ExprKind::Concatenation(
            items.iter().map(&sub).collect::<Option<Vec<_>>>()?,
        )),
        ExprKind::Replication(bx_replication2) => { let (count, exprs) = (&bx_replication2.count, &bx_replication2.exprs); rebuild(ExprKind::Replication(Box::new(ReplicationData {
            count: Box::new(sub(count)?),
            exprs: exprs.iter().map(&sub).collect::<Option<Vec<_>>>()?,
        }))) },
        ExprKind::SystemCall(bx_system_call6) => { let (name, args) = (&bx_system_call6.name, &bx_system_call6.args); rebuild(ExprKind::SystemCall(Box::new(SystemCallData {
            name: name.clone(),
            args: args.iter().map(sub).collect::<Option<Vec<_>>>()?,
        }))) },
        // #341, §11.5.1 / §7.2.1: a select whose BASE is a constant-function
        // call (`f()[3:0]`, `f().field`, `f()[i]`) must have that call folded
        // too; leaving it untouched kept the whole initializer unresolved and
        // the parameter was stored as a deferred zero.
        ExprKind::RangeSelect(bx_range_select2) => { let (expr, left, right, kind) = (&bx_range_select2.expr, &bx_range_select2.left, &bx_range_select2.right, &bx_range_select2.kind); rebuild(ExprKind::RangeSelect(Box::new(RangeSelectData {
            expr: Box::new(sub(expr)?),
            left: Box::new(sub(left)?),
            right: Box::new(sub(right)?),
            kind: *kind,
        }))) },
        ExprKind::Index { expr, index } => rebuild(ExprKind::Index {
            expr: Box::new(sub(expr)?),
            index: Box::new(sub(index)?),
        }),
        ExprKind::MemberAccess(bx_member_access9) => {let (base, member) = (&bx_member_access9.expr, &bx_member_access9.member);
            // §7.2.1: `f().a.b` selects the member by the layout of the
            // function's packed-struct return type; the folded call is a plain
            // literal that no longer carries that layout.
            if let Some((call, path)) = call_member_path(expr) {
                return const_fn_call_member(call, &path, params, elab, depth, expr.span);
            }
            rebuild(ExprKind::MemberAccess(Box::new(MemberAccessData {
                scoped: bx_member_access9.scoped,
                expr: Box::new(sub(base)?),
                member: member.clone(),
            })))
        }
        // Leaves (idents, numbers, strings, …): unchanged.
        _ => expr.clone(),
    })
}

/// The call under a member-select chain (`f().a.b`, `(f()).a`) and the
/// member path (`a.b`); `None` when the chain does not start at a call.
fn call_member_path(expr: &Expression) -> Option<(&Expression, String)> {
    let mut path = Vec::new();
    let mut cur = expr;
    loop {
        match &cur.kind {
            ExprKind::MemberAccess(bx_member_access10) => {let (expr, member) = (&bx_member_access10.expr, &bx_member_access10.member);
                path.push(member.name.as_str());
                cur = expr;
            }
            ExprKind::Paren(inner) if !path.is_empty() => cur = inner,
            ExprKind::Call(bx_call4) if !path.is_empty() => { break },
            _ => return None,
        }
    }
    path.reverse();
    Some((cur, path.join(".")))
}

/// §7.2.1, §11.5.1: fold `call.path` to a part-select of the folded call at
/// the member's position in the packed-struct return type, signed when the
/// member's own type is. `None` (left unresolved) when the return type is not
/// a packed struct or has no such member.
fn const_fn_call_member<P: ParamLookup>(
    call: &Expression,
    path: &str,
    params: Option<&P>,
    elab: &ElaboratedModule,
    depth: u32,
    span: crate::ast::Span,
) -> Option<Expression> {
    let ExprKind::Call(bx_call5) = &call.kind else {
        return None;
    };let func = &bx_call5.func;
    let (fname, scoped_key) = const_fn_call_name(func)?;
    let scoped_key = scoped_key.or_else(|| const_fn_lexical_key(&fname));
    let (_, fd) = const_fn_decl(elab, &fname, scoped_key.as_deref())?;
    let inlined = inline_instance_typedefs(&fd.return_type);
    let ret = inlined.as_ref().unwrap_or(&fd.return_type);
    let env: &dyn ParamLookup = match params {
        Some(p) => p,
        None => &elab.parameters,
    };
    let fields = packed_struct_field_layout_env(ret, env, &elab.typedefs, &elab.typedef_types)?;
    let idx = fields.iter().position(|(f, _, _)| f == path)?;
    let (_, off, w) = fields[idx];
    if w == 0 {
        return None;
    }
    let signed = struct_member_signs(ret, &fields, &elab.typedef_types)[idx];
    let folded = substitute_const_fn_calls(call, params, elab, depth)?;
    if in_struct_arrays_call()
        && holds_two_state_x(ret, &eval_const_expr_val_env(&folded, &env), env, elab)
    {
        return None;
    }
    let sel = Expression::new(
        ExprKind::RangeSelect(Box::new(RangeSelectData {
            expr: Box::new(folded),
            kind: crate::ast::expr::RangeKind::Constant,
            left: Box::new(make_i64_literal(i64::from(off + w - 1), span)),
            right: Box::new(make_i64_literal(i64::from(off), span)),
        })),
        span,
    );
    Some(if signed {
        Expression::new(
            ExprKind::SystemCall(Box::new(SystemCallData {
                name: "$signed".to_string(),
                args: vec![sel],
            })),
            span,
        )
    } else {
        sel
    })
}

/// A signed decimal literal expression for elaboration-substituted values.
pub(super) fn make_i64_literal(v: i64, span: crate::ast::Span) -> Expression {
    let (txt, neg) = if v < 0 {
        ((-v).to_string(), true)
    } else {
        (v.to_string(), false)
    };
    let num = Expression::new(
        ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::Integer {
            size: None,
            signed: true,
            base: crate::ast::expr::NumberBase::Decimal,
            value: txt,
            cached_val: crate::ast::cache::LiteralCache::new(None),
        })),
        span,
    );
    if neg {
        Expression::new(
            ExprKind::Unary {
                op: crate::ast::expr::UnaryOp::Minus,
                operand: Box::new(num),
            },
            span,
        )
    } else {
        num
    }
}
