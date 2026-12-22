//! Value parameters declared in a package or `$unit` body (IEEE 1800 §6.20.4,
//! §9.3.1).

use crate::ast::{
    Description,
    decl::*,
    expr::{ExprKind, Expression, SystemCallData},
    stmt::{Statement, StatementKind},
    types::{DataType, IntegerVectorType},
};
use crate::elaborate::for_each_sub_expr;
use crate::hasher::HashMap;
use crate::pkg_scope::{subst_expr, subst_type};

type Params = HashMap<String, Expression>;

/// A body's own `localparam` may size what it declares (`localparam int N =
/// P; bit [N-1:0] x;`), but nothing binds the name when the declaration is
/// sized, and `x` was one bit wide. Put the parameter's value in its place.
/// A module's bodies have their constants folded per instance instead
/// (`elaborate::literal_dims`). An unpacked dimension needs none of this: it
/// is sized when the declaration runs.
pub(crate) fn inline(descriptions: &mut [Description]) {
    for description in descriptions {
        match description {
            Description::Class(c) => class(c),
            Description::Package(p) => p.items.iter_mut().for_each(package_item),
            Description::PackageItem(item) => package_item(item),
            _ => {}
        }
    }
}

fn package_item(item: &mut PackageItem) {
    match item {
        PackageItem::Function(f) => body(&mut f.items),
        PackageItem::Task(t) => body(&mut t.items),
        PackageItem::Class(c) => class(c),
        _ => {}
    }
}

fn class(c: &mut ClassDeclaration) {
    for item in &mut c.items {
        match item {
            ClassItem::Method(m) => match &mut m.kind {
                ClassMethodKind::Function(f)
                | ClassMethodKind::PureVirtual(f)
                | ClassMethodKind::Extern(f) => body(&mut f.items),
                ClassMethodKind::Task(t) => body(&mut t.items),
            },
            ClassItem::Class(c) => class(c),
            _ => {}
        }
    }
}

fn body(stmts: &mut [Statement]) {
    scope(stmts, &mut Params::default());
}

/// One block. What it binds is gone after it.
fn scope(stmts: &mut [Statement], params: &mut Params) {
    let mut saved = Vec::new();
    for s in stmts {
        statement(s, params);
        let (declarators, param_type) = match &s.kind {
            StatementKind::ParamDecl {
                data_type,
                declarators,
                ..
            } => (declarators, Some(data_type)),
            StatementKind::VarDecl { declarators, .. } => (declarators, None),
            _ => continue,
        };
        for d in declarators {
            let name = &d.name.name;
            let value = param_type.zip(d.init.as_deref()).map(|(dt, init)| {
                let mut value = init.clone();
                subst_expr(&mut value, params);
                converted(value, dt)
            });
            // A variable hides an outer parameter of its name.
            let outer = match value {
                Some(value) => params.insert(name.clone(), value),
                None => params.remove(name),
            };
            saved.push((name.clone(), outer));
        }
    }
    for (name, outer) in saved.into_iter().rev() {
        match outer {
            Some(value) => params.insert(name, value),
            None => params.remove(&name),
        };
    }
}

/// `value` as a parameter declared `dt` holds it (§6.20.2): `bit [3:0] N = 17`
/// is 1. The result of a call stays as it is: the function's type has
/// sized it, and a size is not evaluated through a cast of a call.
fn converted(value: Expression, dt: &DataType) -> Expression {
    let mut calls = false;
    for_each_sub_expr(&value, &mut |e| {
        calls |= matches!(e.kind, ExprKind::Call { .. })
    });
    if calls {
        return value;
    }
    let dt = match dt {
        DataType::IntegerVector { .. }
        | DataType::IntegerAtom { .. }
        | DataType::TypeReference { .. } => dt.clone(),
        DataType::Implicit {
            signing,
            dimensions,
            span,
        } if !dimensions.is_empty() => DataType::IntegerVector {
            kind: IntegerVectorType::Logic,
            signing: *signing,
            dimensions: dimensions.clone(),
            span: *span,
        },
        _ => return value,
    };
    let span = value.span;
    let target = Expression::new(ExprKind::TypeLiteral(Box::new(dt)), span);
    let name = "$__xz_type_cast".to_string();
    let args = vec![target, value];
    Expression::new(
        ExprKind::SystemCall(Box::new(SystemCallData { name, args })),
        span,
    )
}

fn statement(s: &mut Statement, params: &mut Params) {
    match &mut s.kind {
        StatementKind::VarDecl { data_type, .. } | StatementKind::ParamDecl { data_type, .. }
            if !params.is_empty() =>
        {
            if let Some(dt) = subst_type(data_type, &HashMap::default(), params) {
                *data_type = dt;
            }
        }
        StatementKind::Typedef(td) if !params.is_empty() => {
            if let Some(dt) = subst_type(&td.data_type, &HashMap::default(), params) {
                td.data_type = dt;
            }
        }
        StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
            scope(stmts, params)
        }
        StatementKind::TimingControl { stmt, .. } | StatementKind::Wait { stmt, .. } => {
            statement(stmt, params)
        }
        StatementKind::If {
            then_stmt,
            else_stmt,
            ..
        } => {
            statement(then_stmt, params);
            if let Some(e) = else_stmt {
                statement(e, params);
            }
        }
        StatementKind::For { body, .. }
        | StatementKind::Foreach { body, .. }
        | StatementKind::While { body, .. }
        | StatementKind::DoWhile { body, .. }
        | StatementKind::Repeat { body, .. }
        | StatementKind::Forever { body, .. } => statement(body, params),
        StatementKind::Case { items, .. } => {
            for it in items {
                statement(&mut it.stmt, params);
            }
        }
        _ => {}
    }
}
