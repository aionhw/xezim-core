use super::*;

/// §11.2.1: the receiver, name and arguments of a method call that can be a
/// constant built-in one, `S.len()` or `pkg::A.sum`: the parentheses are
/// optional without arguments. A scoped name (`pkg::len()`) is a function.
fn method_call(expr: &Expression) -> Option<(Expression, &str, &[Expression])> {
    let (func, args): (&Expression, &[Expression]) = match &expr.kind {
        ExprKind::Call(call) => (&call.func, &call.args),
        ExprKind::Paren(inner) => return method_call(inner),
        _ => (expr, &[]),
    };
    let known = |method: &str| {
        matches!(
            method,
            "len" | "getc" | "substr" | "toupper" | "tolower" | "compare" | "icompare"
                | "atoi" | "atohex" | "atooct" | "atobin"
                | "sum" | "product" | "and" | "or" | "xor"
                | "first" | "last" | "next" | "prev" | "num" | "name"
        )
    };
    match &func.kind {
        ExprKind::MemberAccess(access) if !access.scoped && known(&access.member.name) => {
            Some(((*access.expr).clone(), access.member.name.as_str(), args))
        }
        ExprKind::Ident(h) if h.root.is_none() && h.path.len() >= 2 => {
            let (last, prefix) = h.path.split_last()?;
            if last.scoped || !last.selects.is_empty() || !known(&last.name.name) {
                return None;
            }
            let mut receiver = (**h).clone();
            receiver.path = prefix.to_vec();
            receiver.cached_signal_id = Default::default();
            let receiver = Expression::new(ExprKind::Ident(Box::new(receiver)), func.span);
            Some((receiver, last.name.name.as_str(), args))
        }
        _ => None,
    }
}

/// §6.16, §6.19.5, §7.12.3, §11.2.1: the value of a built-in method call on a
/// `string`, unpacked-array or enumeration parameter. None for a receiver
/// that is no such parameter of the scope, or when an argument or the call
/// does not fold.
pub(super) fn const_method_value<P: ParamLookup>(expr: &Expression, params: &P) -> Option<Value> {
    const_method_value_with(expr, params, None)
}

/// `const_method_value` with the types of the elaboration at hand, for a
/// parameter evaluated before the thread's copy of them is made.
fn const_method_value_with<P: ParamLookup>(
    expr: &Expression,
    params: &P,
    elab_types: Option<&SharedMap<DataType>>,
) -> Option<Value> {
    if let ExprKind::WithClause { expr, filter } = &expr.kind {
        return array_with_method(expr, filter, params);
    }
    let (receiver, method, args) = method_call(expr)?;
    let mut base = &receiver;
    while let ExprKind::Paren(inner) = &base.kind {
        base = inner;
    }
    let mut types = const_context::Types::default();
    // A constant function that returns a string is a literal by now.
    if matches!(base.kind, ExprKind::StringLiteral(_))
        || names_string_param(base, params)
        || returns_string(base, params)
    {
        let text = eval_const_expr_val_inner(base, params, &mut types);
        let argv: Vec<Value> = args
            .iter()
            .map(|a| eval_const_expr_val_inner(a, params, &mut types))
            .collect();
        return string_method(&text, method, &argv);
    }
    if args.is_empty()
        && matches!(method, "sum" | "product" | "and" | "or" | "xor")
        && let Some(value) = array_method(base, method, params)
    {
        return Some(value);
    }
    if matches!(method, "first" | "last" | "next" | "prev" | "num" | "name") {
        let ty = enum_param_type(base, params, elab_types)?;
        let step = match args {
            [] => 1,
            [n] => eval_const_expr_val_inner(n, params, &mut types).to_u64()?,
            _ => return None,
        };
        let value = eval_const_expr_val_inner(base, params, &mut types);
        return enum_method(&ty, &value, method, step, params);
    }
    None
}

/// `const_method_value` as a literal: a string result stays a string.
pub(super) fn const_method_literal<P: ParamLookup>(
    expr: &Expression,
    params: &P,
    elab: &ElaboratedModule,
) -> Option<Expression> {
    let value = const_method_value_with(expr, params, Some(&elab.typedef_types))
        .or_else(|| const_method_value_on_variable(expr, params, elab))?;
    if method_call(expr).is_some_and(|(_, m, _)| {
        matches!(m, "substr" | "toupper" | "tolower" | "name")
    }) {
        return Some(Expression::new(
            ExprKind::StringLiteral(value.to_sv_string()),
            expr.span,
        ));
    }
    const_value_literal(&value, expr.span)
}

/// §11.2.1: a built-in method call whose result does not depend on a VARIABLE
/// identifier's value (`ev.num()`/`ev.first()`/`ev.last()`, and the value
/// forms of `name`/`next`/`prev`) is constant even when the identifier is a
/// plain variable of an enumeration, usable in a generate condition / localparam.
/// The receiver's declared type is resolved through the elaborated module's
/// signal table (`ev` -> `color_t` -> the enum `DataType`).
fn const_method_value_on_variable<P: ParamLookup>(
    expr: &Expression,
    params: &P,
    elab: &ElaboratedModule,
) -> Option<Value> {
    let (receiver, method, args) = method_call(expr)?;
    // `\.num()`/`.first()`/`.last()`/`.next()`/`.prev()`/`.name()` on a plain
    // (non-indexed) variable identifier.
    let ExprKind::Ident(h) = &receiver.kind else {
        return None;
    };
    if h.root.is_some() || h.path.len() != 1 || !h.path[0].selects.is_empty() {
        return None;
    }
    let name = &h.path[0].name.name;
    if !matches!(method, "num" | "first" | "last" | "next" | "prev" | "name") {
        return None;
    }
    let sig = elab.signals.get(name.as_str())?;
    let type_name = sig.type_name.as_ref().map(|s| s.as_str())?;
    let mut ty = elab.typedef_types.get(type_name)?;
    // Follow typedef-of-typedef chains back to the enum.
    while let DataType::TypeReference { name, .. } = ty
        && let Some(next) = elab.typedef_types.get(name.name.name.as_str())
    {
        ty = next;
    }
    if !matches!(ty, DataType::Enum(_)) {
        return None;
    }
    let step = match args {
        [] => 1,
        [n] => eval_const_expr_val_env(n, params).to_u64()?,
        _ => return None,
    };
    // For `next`/`prev`/`name` the current value matters; read the variable's
    // elaboration-time constant value if it has one (it is 0 for a non-const
    // variable, matching `name()` of an uninitialised enum falling back to 0).
    let value = eval_const_expr_val_env(&receiver, params);
    enum_method(ty, &value, method, step, params)
}

/// Whether `expr` is a constant method call with a string result.
pub(super) fn returns_string<P: ParamLookup>(expr: &Expression, params: &P) -> bool {
    method_call(expr)
        .is_some_and(|(_, m, _)| matches!(m, "substr" | "toupper" | "tolower" | "name"))
        && const_method_value(expr, params).is_some()
}

fn int_value(v: i64) -> Value {
    let mut value = Value::from_u64(v as u64, 32);
    value.is_signed = true;
    value
}

/// §6.16.1-§6.16.10: the methods that read a string.
fn string_method(text: &Value, method: &str, args: &[Value]) -> Option<Value> {
    let radix_value = |radix: u32| {
        // §6.16.9: leading digits, `_` allowed; the conversion stops at the
        // first character that is no digit.
        let bytes = text.sv_string_bytes_cow();
        let digits = bytes.iter().skip_while(|b| b.is_ascii_whitespace());
        let mut digits = digits.copied().peekable();
        let mut negative = false;
        if let Some(sign @ (b'-' | b'+')) = digits.peek().copied() {
            negative = sign == b'-';
            digits.next();
        }
        let mut n: u64 = 0;
        for b in digits {
            if b == b'_' {
                continue;
            }
            let Some(d) = (b as char).to_digit(radix) else { break };
            n = n.wrapping_mul(u64::from(radix)).wrapping_add(u64::from(d));
        }
        int_value(if negative { (n as i64).wrapping_neg() } else { n as i64 })
    };
    Some(match (method, args) {
        ("len", []) => int_value(text.sv_string_len() as i64),
        ("getc", [index]) => string_param_char(text, index.to_i64()),
        ("substr", [first, last]) => {
            let (first, last) = (first.to_i64()?, last.to_i64()?);
            // §6.16.8: a range that is not within the string gives "".
            if first < 0 || last < first || last >= text.sv_string_len() as i64 {
                Value::from_string("")
            } else {
                text.sv_string_slice(first as usize, last as usize)
            }
        }
        ("toupper", []) => text.sv_string_ascii_case(true),
        ("tolower", []) => text.sv_string_ascii_case(false),
        ("compare", [other]) => int_value(text.sv_string_cmp(&other.sv_string_strip_nul(), false)),
        ("icompare", [other]) => int_value(text.sv_string_cmp(&other.sv_string_strip_nul(), true)),
        ("atoi", []) => radix_value(10),
        ("atohex", []) => radix_value(16),
        ("atooct", []) => radix_value(8),
        ("atobin", []) => radix_value(2),
        _ => return None,
    })
}

/// The elements of the unpacked-array parameter `base` names, bound as
/// `A[i]`, by index. An element of more dimensions has no value of its own.
fn array_elements<P: ParamLookup>(
    base: &Expression,
    params: &P,
) -> Option<Vec<(i64, Option<Value>)>> {
    let mut names = Vec::new();
    const_index_base_keys(base, Some(params), &mut names);
    if let ExprKind::Ident(h) = &base.kind
        && let [name] = h.path.as_slice()
        && let Some(pkg) = param_import_package(&name.name.name, params)
    {
        names.push(format!("{pkg}::{}", name.name.name));
    }
    let elements = |env: &dyn ParamLookup| {
        names.iter().find_map(|name| {
            let mut found: Vec<(i64, Option<Value>)> = env
                .rows()
                .into_iter()
                .filter_map(|(key, value)| {
                    let rest = key.strip_prefix(name.as_str())?.strip_prefix('[')?;
                    let (index, rest) = rest.split_once(']')?;
                    Some((index.parse().ok()?, rest.is_empty().then(|| value.clone())))
                })
                .collect();
            found.sort_by_key(|(index, _)| *index);
            found.dedup_by_key(|(index, _)| *index);
            (!found.is_empty()).then_some(found)
        })
    };
    elements(params).or_else(|| param_fallback_with(|fallback| elements(fallback)))
}

/// The indices of the first dimension of an unpacked-array parameter.
pub(super) fn array_param_indices<P: ParamLookup>(
    base: &Expression,
    params: &P,
) -> Option<Vec<i64>> {
    Some(array_elements(base, params)?.into_iter().map(|(i, _)| i).collect())
}

/// §7.12.4: a reduction `with (expr)` of an unpacked-array parameter. The
/// result has the type of the `with` expression.
fn array_with_method<P: ParamLookup>(
    call: &Expression,
    with: &Expression,
    params: &P,
) -> Option<Value> {
    let (receiver, method, _) = method_call(call)?;
    let iterator = match &call.kind {
        ExprKind::Call(call) => match call.args.as_slice() {
            [] => "item",
            [Expression { kind: ExprKind::Ident(h), .. }] => h.path.last()?.name.name.as_str(),
            _ => return None,
        },
        _ => "item",
    };
    if !matches!(method, "sum" | "product" | "and" | "or" | "xor") {
        return None;
    }
    let base = params.to_hashmap();
    let values = array_elements(&receiver, params)?
        .into_iter()
        .map(|(_, value)| {
            let mut top = HashMap::default();
            top.insert(iterator.to_string(), value?);
            let env = ParamEnv::Overlay { base: &base, top: &top };
            Some(eval_const_expr_val_inner(with, &env, &mut const_context::Types::default()))
        })
        .collect::<Option<Vec<_>>>()?;
    reduce(method, values)
}

/// §7.12.3: the reductions of an unpacked-array parameter, whose
/// elements are bound as `A[i]`. A reduction has the type of the elements.
fn array_method<P: ParamLookup>(base: &Expression, method: &str, params: &P) -> Option<Value> {
    let found = array_elements(base, params)?;
    reduce(method, found.into_iter().map(|(_, value)| value).collect::<Option<_>>()?)
}

fn reduce(method: &str, values: Vec<Value>) -> Option<Value> {
    let mut values = values.into_iter();
    let mut total = values.next()?;
    let (width, signed) = (total.width, total.is_signed);
    for value in values {
        total = match method {
            "sum" if total.is_real => Value::from_f64(total.to_f64() + value.to_f64()),
            "product" if total.is_real => Value::from_f64(total.to_f64() * value.to_f64()),
            "sum" => total.add(&value),
            "product" => total.mul(&value),
            "and" => total.bitwise_and(&value),
            "or" => total.bitwise_or(&value),
            _ => total.bitwise_xor(&value),
        };
        if !total.is_real {
            total = total.resize(width);
            total.is_signed = signed;
        }
    }
    Some(total)
}

/// §6.19.5: the methods of an enumeration, over its members in declaration
/// order. `next` and `prev` wrap around.
fn enum_method<P: ParamLookup>(
    ty: &DataType,
    value: &Value,
    method: &str,
    step: u64,
    params: &P,
) -> Option<Value> {
    let DataType::Enum(members) = ty else {
        return None;
    };
    let width = resolve_type_width_env(ty, Some(params), None);
    let members = enum_members_values(members, width, is_type_signed(ty), &params.to_hashmap());
    let count = members.len();
    let at = || members.iter().position(|(_, _, v)| v.to_u64() == value.to_u64());
    let member = |i: usize| members.get(i).map(|(_, _, v)| v.clone());
    match method {
        "num" => Some(int_value(count as i64)),
        "first" => member(0),
        "last" => member(count.checked_sub(1)?),
        "next" => member((at()? + (step % count as u64) as usize) % count),
        "prev" => member((at()? + count - (step % count as u64) as usize) % count),
        "name" => Some(Value::from_string(at().map_or("", |i| members[i].0.as_str()))),
        _ => None,
    }
}
