//! IEEE 1800-2023 §11.8.2: type constant operands before applying operators.
//!
//! The cache belongs to one expression and one immutable parameter scope.
//! Self-determined leaves evaluated to discover their type are consumed once;
//! nested casts/selects must not multiply evaluation work at each boundary.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Type {
    pub width: u32,
    pub signed: bool,
    pub integral: bool,
    pub real: bool,
}
impl Type {
    fn integer(width: u32, signed: bool) -> Self {
        Self {
            width,
            signed,
            integral: true,
            real: false,
        }
    }
    fn of(value: &Value) -> Self {
        Self {
            width: value.width,
            signed: value.is_signed,
            integral: !value.is_real,
            real: value.is_real,
        }
    }
    fn common(self, other: Self) -> Self {
        Self {
            width: self.width.max(other.width),
            signed: self.signed && other.signed,
            integral: self.integral && other.integral,
            real: self.real || other.real,
        }
    }
}

struct Entry {
    ty: Type,
    value: Option<Value>,
}
#[derive(Default)]
pub(super) struct Types(HashMap<usize, Entry>);
impl Types {
    pub fn take_value(&mut self, expr: &Expression) -> Option<Value> {
        self.0.get_mut(&(expr as *const _ as usize))?.value.take()
    }
}

pub(super) fn infer<P: ParamLookup>(expr: &Expression, params: &P, types: &mut Types) -> Type {
    // A bound name already carries its type. Reading it for type inference
    // must not clone its value or allocate a cache entry on each loop step.
    if let ExprKind::Ident(bx_ident) = &expr.kind { let h = &**bx_ident;
        if h.root.is_none() && h.path.len() == 1 && h.path[0].selects.is_empty() {
            let name = &h.path[0].name.name;
            if let Some(value) = params.get(name) {
                let mut ty = Type::of(value);
                ty.integral &= !tls_is_string_param(name);
                return ty;
            }
        }
    }
    let key = expr as *const _ as usize;
    if let Some(entry) = types.0.get(&key) {
        return entry.ty;
    }
    let mut cached = None;
    let ty = match &expr.kind {
        ExprKind::Number(bx_number) if matches!(&**bx_number, NumberLiteral::Integer { signed: _, .. })  => { let num = &**bx_number; let NumberLiteral::Integer { signed, .. } = &**bx_number else { unreachable!() };
            // §5.7.1 — share the literals' width oracle (Part 3.2) rather
            // than re-inlining `unsized_integer_width`.
            Type::integer(number_literal_width(num), *signed)
        }
        ExprKind::Number(bx_number1) if matches!(&**bx_number1, NumberLiteral::UnbasedUnsized(_))  => { let NumberLiteral::UnbasedUnsized(_) = &**bx_number1 else { unreachable!() }; Type::integer(1, false) },
        ExprKind::Number(bx_number2) if matches!(&**bx_number2, NumberLiteral::Real(_))  => { let NumberLiteral::Real(_) = &**bx_number2 else { unreachable!() }; Type {
            width: 64,
            signed: false,
            integral: false,
            real: true,
        } },
        ExprKind::StringLiteral(text) => Type {
            // An empty literal `""` is a single NUL byte, width 8 (§6.16 /
            // issue #2029 #2).
            width: text.len().max(1) as u32 * 8,
            signed: false,
            integral: false,
            real: false,
        },
        ExprKind::Paren(inner) => infer(inner, params, types),
        ExprKind::Binary { op, left, right } if is_context_operator(expr) => {
            let left = infer(left, params, types);
            if matches!(
                op,
                BinaryOp::ShiftLeft
                    | BinaryOp::ShiftRight
                    | BinaryOp::ArithShiftLeft
                    | BinaryOp::ArithShiftRight
            ) {
                left
            } else if matches!(op, BinaryOp::Power) {
                // §11.4.5, §11.8.1: the exponent does not size the result,
                // but a real exponent makes the power real.
                let right = infer(right, params, types);
                if right.real { left.common(right) } else { left }
            } else {
                left.common(infer(right, params, types))
            }
        }
        // §11.4.13: `inside` yields a 1-bit result.
        ExprKind::Inside(_bx_inside) => { Type::integer(1, false) },
        ExprKind::Binary { op, .. }
            if is_comparison(*op)
                || matches!(
                    op,
                    BinaryOp::LogAnd
                        | BinaryOp::CondAnd
                        | BinaryOp::LogOr
                        | BinaryOp::LogImplies
                        | BinaryOp::LogEquiv
                ) =>
        {
            Type::integer(1, false)
        }
        ExprKind::Unary { op, operand } => {
            if matches!(op, UnaryOp::Plus | UnaryOp::Minus | UnaryOp::BitNot) {
                infer(operand, params, types)
            } else {
                Type::integer(1, false)
            }
        }
        ExprKind::Conditional {
            then_expr,
            else_expr,
            ..
        } => infer(then_expr, params, types).common(infer(else_expr, params, types)),
        ExprKind::Concatenation(parts) => {
            let mut ty = Type::integer(0, false);
            for part in parts {
                let child = infer(part, params, types);
                ty.width = ty.width.saturating_add(child.width);
                ty.integral &= child.integral;
            }
            ty
        }
        ExprKind::Replication(bx_replication) => {let (count, exprs) = (&bx_replication.count, &bx_replication.exprs);
            let count = eval_const_expr_val_inner(count, params, types)
                .to_u64()
                .unwrap_or(0);
            let width: u32 = exprs
                .iter()
                .map(|part| infer(part, params, types).width)
                .fold(0, u32::saturating_add);
            Type::integer(
                (width as u64).saturating_mul(count).min(u32::MAX as u64) as u32,
                false,
            )
        }
        ExprKind::SystemCall(bx_system_call)
            if const_real_math_arity(&bx_system_call.name).is_some()
                || matches!(bx_system_call.name.as_str(), "$itor" | "$bitstoreal" | "$bitstoshortreal") =>
        {let _name = &bx_system_call.name;
            Type {
                width: 64,
                signed: false,
                integral: false,
                real: true,
            }
        }
        ExprKind::Call(bx_call) => { let func = &bx_call.func; match function_type(func, params) {
            Some(ty) => ty,
            None => {
                let value = eval_const_expr_val_inner(expr, params, types);
                let ty = Type::of(&value);
                cached = Some(value);
                ty
            }
        } },
        _ => {
            let value = eval_const_expr_val_inner(expr, params, types);
            let mut ty = Type::of(&value);
            if let ExprKind::Ident(bx_ident1) = &expr.kind { let h = &**bx_ident1;
                ty.integral &= !h
                    .path
                    .last()
                    .is_some_and(|part| tls_is_string_param(&part.name.name));
            }
            cached = Some(value);
            ty
        }
    };
    // Integral operator types are cheap to derive and folding traverses
    // those operands directly. Cache only evaluated leaves and real trees:
    // leaves prevent repeated evaluation across casts/selects; real trees
    // prevent repeated type walks when ordinary evaluation visits children.
    if cached.is_some() || ty.real {
        types.0.insert(key, Entry { ty, value: cached });
    }
    ty
}

fn function_type<P: ParamLookup>(func: &Expression, params: &P) -> Option<Type> {
    function_type_inner(func, params, false)
}

/// [`function_type`] only when the declared return type resolves past every
/// type name: a typedef this scope cannot see would be sized from the width
/// table but read as unsigned, which an untyped parameter must not take.
pub(super) fn function_type_resolved<P: ParamLookup>(
    func: &Expression,
    params: &P,
) -> Option<Type> {
    function_type_inner(func, params, true)
}

fn function_type_inner<P: ParamLookup>(
    func: &Expression,
    params: &P,
    require_resolved: bool,
) -> Option<Type> {
    let (name, scoped) = const_fn_call_name(func)?;
    let declared = FUNCS_TLS.with(|f| {
        let funcs = f.borrow();
        let funcs = funcs.as_ref()?;
        scoped
            .as_deref()
            .and_then(|key| funcs.get(key))
            .or_else(|| funcs.get(&name))
            .map(|fd| fd.return_type.clone())
    })?;
    let resolved = TYPEDEF_TYPES_TLS
        .with(|t| {
            t.borrow()
                .as_ref()
                .map(|t| resolve_typedef_chain(&declared, t).clone())
        })
        .unwrap_or(declared);
    if require_resolved && matches!(resolved, DataType::TypeReference { .. }) {
        return None;
    }
    let real = is_type_real(&resolved);
    let text = is_string_data_type(&resolved);
    let width = if real {
        64
    } else {
        typedefs_snapshot(|td| resolve_type_width_env(&resolved, Some(params), td))
    };
    (width > 0 || text).then_some(Type {
        width,
        signed: is_type_signed(&resolved),
        integral: !real && !text,
        real,
    })
}

pub(super) fn is_comparison(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Eq
            | BinaryOp::Neq
            | BinaryOp::CaseEq
            | BinaryOp::CaseNeq
            | BinaryOp::WildcardEq
            | BinaryOp::WildcardNeq
            | BinaryOp::Lt
            | BinaryOp::Leq
            | BinaryOp::Gt
            | BinaryOp::Geq
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn expression(text: &str) -> Expression {
        let source = format!("module top; localparam P={text}; endmodule");
        let parsed = crate::parse_str(&source).expect("parse constant expression");
        let crate::ast::Description::Module(module) = &parsed.source.descriptions[0] else {
            panic!("module");
        };
        let ModuleItem::LocalparamDeclaration(param) = &module.items[0] else {
            panic!("localparam");
        };
        let ParameterKind::Data { assignments, .. } = &param.kind else {
            panic!("value parameter");
        };
        assignments[0].init.clone().unwrap()
    }

    /// §11.8.2: arithmetic sees the enclosing width before truncation.
    #[test]
    fn common_width_precedes_arithmetic_and_preserves_boundaries() {
        let params = HashMap::default();
        for (text, width, value) in [
            ("(3'd7*3'd7)+8'd0", 8, 49),
            ("(3'd7*3'd7)==8'd49", 1, 1),
            ("{3'd7*3'd7}+8'd0", 8, 1),
            ("8'h80 >> (2'b11+2'b01)", 8, 128),
            ("1'b1 ? 4'shf : 8'd0", 8, 15),
        ] {
            let value_expr = expression(text);
            let got = eval_const_expr_val(&value_expr, &params);
            assert_eq!((got.width, got.to_u64()), (width, Some(value)), "{text}");
        }
        let got = eval_const_expr_val(&expression("(4'sb1000 + 4'sbx000) >>> 1"), &params);
        assert_eq!(got.to_bin(), "xxxx");
        assert!(got.is_signed);
    }

    /// Alternating self-determined boundaries must not multiply evaluation
    /// work: evaluating an inner cast to infer its type consumes that value.
    #[test]
    fn nested_boundaries_consume_inferred_leaf_values() {
        // Match the parser/elaborator worker's stack instead of the test
        // harness's small default stack for this deliberately deep syntax.
        std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn(|| {
                let mut text = "8'd1".to_string();
                for _ in 0..32 {
                    text = format!("8'({{{text}}}+8'd1)");
                }
                let expr = expression(&text);
                let mut types = Types::default();
                let got = eval_const_expr_val_inner(&expr, &HashMap::default(), &mut types);
                assert_eq!(got.to_u64(), Some(33));
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
