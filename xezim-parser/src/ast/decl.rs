//! SystemVerilog declarations (IEEE 1800-2017 §A.2)

use super::expr::Expression;
use super::stmt::{Statement, VarDeclarator};
use super::types::*;
use super::{Identifier, Span};

/// IEEE 1800-2017 §29 User-Defined Primitive declaration.
/// `primitive name(out, in..); ... table ... endtable endprimitive`
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct UdpDecl {
    pub name: Identifier,
    /// Port names in declaration order; `ports[0]` is the single output.
    pub ports: Vec<Identifier>,
    /// `reg out;` (or ANSI `output reg`) ⇒ sequential UDP.
    pub is_sequential: bool,
    /// §29.6 `initial out = 1'bX;` — start state ('0','1','x'); default 'x'.
    pub init: Option<char>,
    pub rows: Vec<UdpTableRow>,
    pub span: Span,
}

/// One row of a UDP truth table.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct UdpTableRow {
    /// One symbol per input port, declaration order. For edge-sequential rows
    /// exactly one entry is an `Edge`/`EdgeShort`.
    pub inputs: Vec<UdpSym>,
    /// Sequential middle field (current state); `None` for combinational rows.
    pub state: Option<UdpSym>,
    /// Output field.
    pub output: UdpOut,
    pub span: Span,
}

/// A UDP table input/state symbol (IEEE 1800-2017 Table 29-1/29-2).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum UdpSym {
    /// Level `0` `1` `x` (input `z` normalized to `x`).
    Level(char),
    /// `?` — matches 0, 1, or x (no edge).
    AnyQ,
    /// `b` — matches 0 or 1.
    B,
    /// Explicit edge `(vw)`, v,w ∈ {0,1,x,?} (`?` expands over levels).
    Edge { from: char, to: char },
    /// Edge shorthand: 'r'=(01), 'f'=(10), 'p'=(01)(0x)(x1),
    /// 'n'=(10)(1x)(x0), '*'=(??)=any change.
    EdgeShort(char),
}

/// A UDP output-field symbol.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum UdpOut {
    Level(char), // '0' '1' 'x'
    NoChange,    // '-' (sequential hold)
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ModuleItem {
    PortDeclaration(PortDeclaration),
    NetDeclaration(NetDeclaration),
    DataDeclaration(DataDeclaration),
    ParameterDeclaration(ParameterDeclaration),
    LocalparamDeclaration(ParameterDeclaration),
    TypedefDeclaration(Box<TypedefDeclaration>),
    AlwaysConstruct(Box<AlwaysConstruct>),
    InitialConstruct(Box<InitialConstruct>),
    FinalConstruct(Box<FinalConstruct>),
    ContinuousAssign(ContinuousAssign),
    ModuleInstantiation(ModuleInstantiation),
    GateInstantiation(GateInstantiation),
    GenerateRegion(GenerateRegion),
    /// Generate-if: condition + then-items, and a chain of (condition, items) for else-if/else
    GenerateIf(Box<GenerateIf>),
    GenerateFor(Box<GenerateFor>),
    /// Generate-case: case (constant_expr) values: items ... endcase
    /// Each arm matches one or more case values; an arm with empty `values`
    /// is the `default` arm. Used to pick between alternative module
    /// instantiations based on a parameter / genvar.
    GenerateCase(Box<GenerateCase>),
    GenvarDeclaration(GenvarDeclaration),
    FunctionDeclaration(Box<FunctionDeclaration>),
    TaskDeclaration(Box<TaskDeclaration>),
    ImportDeclaration(ImportDeclaration),
    TimeunitsDecl(TimeunitsDeclaration),
    ClassDeclaration(Box<ClassDeclaration>),
    AssertionItem(Box<super::stmt::AssertionStatement>),
    ModportDeclaration(ModportDeclaration),
    PropertyDeclaration(Box<PropertyDeclaration>),
    SequenceDeclaration(Box<SequenceDeclaration>),
    CovergroupDeclaration(Box<CovergroupDeclaration>),
    ClockingDeclaration(Box<ClockingDeclaration>),
    CheckerDeclaration(Box<CheckerDeclaration>),
    LetDeclaration(Box<LetDeclaration>),
    NettypeDeclaration(Box<NettypeDeclaration>),
    SpecifyBlock(SpecifyBlock),
    DPIImport(Box<DPIImport>),
    DPIExport(Box<DPIExport>),
    /// Out-of-class constraint definition: `constraint ClassName::cname { ... }`.
    /// Only the qualified name is tracked; body is not modeled.
    /// §18.5.1 `constraint Class::name { ... }` — the BODY is carried so the
    /// class's extern-constraint prototype can be filled in at elaboration
    /// (it used to be brace-skipped and discarded, so the constraints simply
    /// did not exist at solve time).
    OutOfClassConstraint {
        class_name: String,
        constraint_name: String,
        items: Vec<crate::ast::decl::ConstraintItem>,
    },
    /// `bind <target> <module> <inst>(<ports>);` appearing as a module item
    /// (rather than at compilation-unit scope). Treated by elaboration the
    /// same way as a top-level bind: the wrapped instantiation is appended
    /// to every instance of `target`.
    Bind(Box<BindDirective>),
    /// Deprecated hierarchical parameter override `defparam path.p = e, ...;`
    /// (LRM §23.10.1). Each entry is `(target_path, value)`; the target path's
    /// LAST segment is the parameter name and the leading segments are the
    /// instance path relative to the enclosing scope.
    Defparam(Vec<(Expression, Expression)>),
    Null,
    /// §23.4 NESTED module declaration. The top-level pipeline hoists these
    /// into the definitions map before elaboration (the nested module's
    /// access to the enclosing scope's names is NOT modeled — self-contained
    /// nested modules only). Appended last for bincode index stability.
    NestedModule(Box<crate::ast::module::ModuleDeclaration>),
    /// §10.11 `alias a = b [= c ...];` — the named nets are ONE net.
    /// Elaboration resolves the terms to flat names and the simulator maps
    /// them onto a single signal slot (true unification — an alias is NOT a
    /// pair of continuous assigns; a hand-written assign cycle reads x).
    AliasDecl(Vec<Expression>),
    /// §20.11 elaboration system task (`$fatal`, `$error`, `$warning` or
    /// `$info`) written as a module or generate item. Elaboration prints its
    /// message where the design elaborates the item, and `$error` / `$fatal`
    /// fail the elaboration. Appended last for bincode index stability.
    ElabSystemTask(Box<ElabSystemTask>),
}

/// IEEE 1800-2023 §20.11: `$info("i=%0d", i);` at module or generate level.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ElabSystemTask {
    /// `$fatal`, `$error`, `$warning` or `$info`.
    pub name: String,
    pub args: Vec<Expression>,
    /// §27.6: the generate block scope the task is elaborated in (`g[1].c`),
    /// set as the block is expanded, like a process's.
    #[cfg_attr(feature = "serde", serde(default))]
    pub gen_scope: String,
    pub span: Span,
}

/// IEEE 1800-2023 §23.11 — `bind` directive. A lightweight, top-level form
/// is supported: `bind <target_module> <bind_module> <inst_name>(.<port>(<expr>), ...);`
/// is desugared by elaboration into a `ModuleInstantiation` appended to
/// `target_module`'s item list, so every instance of `target_module` gets
/// the bound module attached (typically a covergroup / assertion / monitor
/// holder).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct BindDirective {
    /// Identifier of the module type the bind attaches to.
    pub target_module: Identifier,
    /// §23.11 bind_target_instance: when the target is written as a
    /// HIERARCHICAL instance path (`bind top.a.b.inst mod m ();`), the full
    /// dotted path (first segment = a top-level module name). Empty for the
    /// plain by-module-name form; `target_module` then holds the module.
    #[cfg_attr(feature = "serde", serde(default))]
    pub target_path: Vec<super::expr::HierPathSegment>,
    /// §23.11 colon form `bind <mod> : <inst>, <inst>, ... <binder> ...`:
    /// additional target-instance paths beyond `target_path` (which holds
    /// the first). Empty otherwise.
    #[cfg_attr(feature = "serde", serde(default))]
    pub extra_paths: Vec<Vec<super::expr::HierPathSegment>>,
    /// §27: elaborated generate scope containing this declaration.
    #[cfg_attr(feature = "serde", serde(default))]
    pub gen_scope: String,
    /// The instantiation appended into every instance of `target_module`.
    pub instantiation: ModuleInstantiation,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct CheckerDeclaration {
    pub name: Identifier,
    pub ports: super::module::PortList,
    pub items: Vec<ModuleItem>,
    pub endlabel: Option<Identifier>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct LetDeclaration {
    pub name: Identifier,
    pub ports: super::module::PortList, // let parameters look like ports
    pub expr: Expression,
    pub span: Span,
}

impl LetDeclaration {
    /// The formal arguments: name, declared type (None when untyped), the
    /// unpacked array dimensions written after the type (`int v [3]`) and
    /// default actual.
    pub fn formals(&self) -> Vec<(&Identifier, Option<&DataType>, &[UnpackedDimension], Option<&Expression>)> {
        use super::module::PortList;
        match &self.ports {
            PortList::Empty => Vec::new(),
            PortList::NonAnsi(names) => names.iter().map(|n| (n, None, &[][..], None)).collect(),
            PortList::Ansi(ports) => ports
                .iter()
                .map(|p| {
                    // `untyped` and a bare name leave the formal untyped.
                    let ty = p.data_type.as_ref().filter(|dt| {
                        !matches!(dt, DataType::Implicit { signing: None, dimensions, .. }
                            if dimensions.is_empty())
                    });
                    (&p.name, ty, &p.dimensions[..], p.default.as_deref())
                })
                .collect(),
        }
    }

    /// IEEE 1800-2023 §11.13: expand one let instance `name(args)`. The let
    /// body is the instance: each formal is replaced by its actual argument
    /// (positional or `.name(expr)`, a default when omitted), parenthesized
    /// so it binds as one operand. A typed formal casts its actual to the
    /// formal's type first. The whole body is parenthesized too, so it takes
    /// part in the context-determined width of the expression around the
    /// instance (a let instance is a primary). `span` is the instance's.
    pub fn expand(&self, args: &[Expression], span: Span) -> Result<Expression, String> {
        use super::expr::{ExprKind, SystemCallData};
        let formals = self.formals();
        let lname = &self.name.name;
        let mut bound: Vec<Option<Expression>> = vec![None; formals.len()];
        let mut pos = 0usize;
        for a in args {
            match &a.kind {
                ExprKind::NamedArg(bx_named_arg) => {let (name, expr) = (&bx_named_arg.name, &bx_named_arg.expr);
                    let Some(i) = formals.iter().position(|f| f.0.name == name.name) else {
                        return Err(format!(
                            "let '{}' has no formal argument '{}'",
                            lname, name.name
                        ));
                    };
                    bound[i] = expr.as_deref().cloned();
                }
                // `f(a, , c)`: an empty positional actual takes the default.
                ExprKind::Empty => pos += 1,
                _ => {
                    if pos >= formals.len() {
                        return Err(format!(
                            "too many arguments to let '{}' ({} formal{})",
                            lname,
                            formals.len(),
                            if formals.len() == 1 { "" } else { "s" }
                        ));
                    }
                    bound[pos] = Some(a.clone());
                    pos += 1;
                }
            }
        }
        let mut map: std::collections::HashMap<String, Expression> =
            std::collections::HashMap::new();
        for (i, (name, ty, dims, default)) in formals.iter().enumerate() {
            let Some(actual) = bound[i].take().or_else(|| default.cloned()) else {
                return Err(format!(
                    "missing argument for formal '{}' of let '{}'",
                    name.name, lname
                ));
            };
            let aspan = actual.span;
            let mut actual = Expression::new(ExprKind::Paren(Box::new(actual)), aspan);
            if let Some(dt) = ty {
                // A typed formal casts its actual to the formal's type so the
                // body sees the actual in the formal's type. For a formal with
                // an UNPACKED ARRAY dimension (`int v [3]`) the whole-array
                // shape is what the body indexes (`v[1]` selects element 1, §11.13
                // / §6.24.3), not a packed element-width cast: a `$__xz_type_cast`
                // to the bare element type would pack the array into a scalar
                // and wrong-select a bit. Pass such an actual through as-is.
                if dims.is_empty() {
                    actual = Expression::new(
                        ExprKind::SystemCall(Box::new(SystemCallData {
                            name: "$__xz_type_cast".to_string(),
                            args: vec![
                                Expression::new(ExprKind::TypeLiteral(Box::new((*dt).clone())), aspan),
                                actual,
                            ],
                        })),
                        aspan,
                    );
                }
            }
            map.insert(name.name.clone(), actual);
        }
        let mut body = self.expr.clone();
        if !map.is_empty() {
            let_subst(&mut body, &map);
        }
        // §16.9.3 / §11.12: a one-line let body whose sampled-value call
        // (`$rose/$fell/$stable/$changed/$past`) has no clocking argument
        // infers its clock where the let is USED, not at its declaration —
        // the simulator keys sampled-value history by the call's site span
        // plus scope, so the same let used in procedures clocked by two
        // different always blocks must get a distinct site per usage. Give
        // each expanded instance the usage site's span (the outer `span`
        // passed here) by re-pointing the sampled-value call inside. The
        // outer Paren already carries it; without this the inner call kept
        // the declaration's span and every usage shared one clock.
        retarget_sampled_spans(&mut body, span);
        Ok(Expression::new(ExprKind::Paren(Box::new(body)), span))
    }
}

/// Replace every reference to a let formal in `e` with its actual (§11.13).
/// A formal used with selects or member names (`a[3]`, `a.f`) keeps them,
/// applied to the actual.
fn let_subst(e: &mut Expression, map: &std::collections::HashMap<String, Expression>) {
    use super::expr::{AssignmentPatternItem, ExprKind, MemberAccessData, RangeSelectData};
    let span = e.span;
    match &mut e.kind {
        ExprKind::Ident(h) => {
            // A free identifier already marked as bound in the let's declaring
            // design scope (§11.13) is not a formal reference — never substitute
            // it with a caller actual (e.g. `let inner(a) = a + x; let outer(x)
            // = inner(x);` inside another design-scope let body).
            let hit = h.root.is_none()
                && !h.module_scoped
                && h.path
                    .first()
                    .is_some_and(|s| map.contains_key(&s.name.name));
            if hit {
                let path = std::mem::take(&mut h.path);
                let mut out: Option<Expression> = None;
                for seg in path {
                    let mut cur = match out {
                        None => map[&seg.name.name].clone(),
                        Some(base) => Expression::new(
                            ExprKind::MemberAccess(Box::new(MemberAccessData {
                                expr: Box::new(base),
                                member: seg.name,
                                scoped: seg.scoped,
                            })),
                            span,
                        ),
                    };
                    for mut sel in seg.selects {
                        let_subst(&mut sel, map);
                        cur = match sel.kind {
                            ExprKind::Range(l, r) => Expression::new(
                                ExprKind::RangeSelect(Box::new(RangeSelectData {
                                    expr: Box::new(cur),
                                    kind: super::expr::RangeKind::Constant,
                                    left: l,
                                    right: r,
                                })),
                                span,
                            ),
                            _ => Expression::new(
                                ExprKind::Index {
                                    expr: Box::new(cur),
                                    index: Box::new(sel),
                                },
                                span,
                            ),
                        };
                    }
                    out = Some(cur);
                }
                if let Some(o) = out {
                    *e = o;
                }
                return;
            }
            for seg in &mut h.path {
                for sel in &mut seg.selects {
                    let_subst(sel, map);
                }
            }
        }
        ExprKind::Unary { operand, .. } => let_subst(operand, map),
        ExprKind::Binary { left, right, .. } => {
            let_subst(left, map);
            let_subst(right, map);
        }
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => {
            let_subst(condition, map);
            let_subst(then_expr, map);
            let_subst(else_expr, map);
        }
        ExprKind::Concatenation(parts) => parts.iter_mut().for_each(|p| let_subst(p, map)),
        ExprKind::Replication(bx_replication) => {let (count, exprs) = (&mut bx_replication.count, &mut bx_replication.exprs);
            let_subst(count, map);
            exprs.iter_mut().for_each(|p| let_subst(p, map));
        }
        ExprKind::AssignmentPattern(items) => {
            for it in items {
                match it {
                    AssignmentPatternItem::Ordered(x)
                    | AssignmentPatternItem::Named(_, x)
                    | AssignmentPatternItem::Typed(_, x)
                    | AssignmentPatternItem::Default(x) => let_subst(x, map),
                    AssignmentPatternItem::Keyed(k, x) => {
                        let_subst(k, map);
                        let_subst(x, map);
                    }
                }
            }
        }
        ExprKind::Call(bx_call) => {let (func, args) = (&mut bx_call.func, &mut bx_call.args);
            // A plain callee name is a subroutine, not a formal.
            if !matches!(&func.kind, ExprKind::Ident(h) if h.path.len() == 1) {
                let_subst(func, map);
            }
            args.iter_mut().for_each(|a| let_subst(a, map));
        }
        ExprKind::SystemCall(bx_system_call) => { let args = &mut bx_system_call.args; args.iter_mut().for_each(|a| let_subst(a, map)) },
        ExprKind::NamedArg(bx_named_arg1) => {let expr = &mut bx_named_arg1.expr;
            if let Some(x) = expr {
                let_subst(x, map);
            }
        }
        ExprKind::Inside(bx_inside) => {let (expr, ranges) = (&mut bx_inside.expr, &mut bx_inside.ranges);
            let_subst(expr, map);
            ranges.iter_mut().for_each(|r| let_subst(r, map));
        }
        ExprKind::Matches { expr, .. } => let_subst(expr, map),
        ExprKind::MemberAccess(bx_member_access) => { let expr = &mut bx_member_access.expr; let_subst(expr, map) },
        ExprKind::Specialization(bx_specialization) => { let base = &mut bx_specialization.base; let_subst(base, map) },
        ExprKind::Index { expr, index } => {
            let_subst(expr, map);
            let_subst(index, map);
        }
        ExprKind::RangeSelect(bx_range_select) => {let (expr, left, right) = (&mut bx_range_select.expr, &mut bx_range_select.left, &mut bx_range_select.right);
            let_subst(expr, map);
            let_subst(left, map);
            let_subst(right, map);
        }
        ExprKind::Range(l, r) => {
            let_subst(l, map);
            let_subst(r, map);
        }
        ExprKind::Paren(inner) => let_subst(inner, map),
        ExprKind::WithClause { expr, filter } => {
            let_subst(expr, map);
            let_subst(filter, map);
        }
        ExprKind::RandomizeWith(bx_randomize_with) => { let call = &mut bx_randomize_with.call; let_subst(call, map) },
        ExprKind::AssignExpr { lvalue, rvalue } => {
            let_subst(lvalue, map);
            let_subst(rvalue, map);
        }
        ExprKind::StreamOp(bx_stream_op) => {let (slice_size, exprs) = (&mut bx_stream_op.slice_size, &mut bx_stream_op.exprs);
            if let Some(s) = slice_size {
                let_subst(s, map);
            }
            exprs.iter_mut().for_each(|x| let_subst(x, map));
        }
        ExprKind::Tagged(bx_tagged) => {let inner = &mut bx_tagged.inner;
            if let Some(x) = inner {
                let_subst(x, map);
            }
        }
        ExprKind::SvaClocked(bx_sva_clocked) => {let (events, body) = (&mut bx_sva_clocked.events, &mut bx_sva_clocked.body);
            for event in events {
                let_subst(&mut event.expr, map);
                if let Some(guard) = &mut event.iff {
                    let_subst(guard, map);
                }
            }
            let_subst(body, map);
        }
        ExprKind::ShallowCopy { source } => let_subst(source, map),
        ExprKind::TypedPattern { pattern, .. } => let_subst(pattern, map),
        ExprKind::Number(_)
        | ExprKind::StringLiteral(_)
        | ExprKind::TypeLiteral(_)
        | ExprKind::Dollar
        | ExprKind::Null
        | ExprKind::This
        | ExprKind::Empty => {}
    }
}

/// §11.12 / §16.9.3: a let body inlined at a usage site re-points the
/// span of every `$rose/$fell/$stable/$changed/$past` call in it to the
/// usage site's span, so the simulator's per-site sampled-value history
/// (keyed by span + activation scope) is distinct per usage and the clock
/// is inferred at the OFFICE where the let is used, not the declaration.
fn retarget_sampled_spans(e: &mut Expression, span: Span) {
    use crate::ast::expr::{AssignmentPatternItem, ExprKind};
    let sampled = |sc: &crate::ast::expr::SystemCallData| -> bool {
        matches!(
            sc.name.as_str(),
            "$rose" | "$fell" | "$stable" | "$changed" | "$past"
        )
    };
    match &mut e.kind {
        ExprKind::SystemCall(sc) => {
            if sampled(sc) {
                e.span = span;
            }
            for a in sc.args.iter_mut() {
                retarget_sampled_spans(a, span);
            }
        }
        ExprKind::Call(bx) => {
            retarget_sampled_spans(&mut bx.func, span);
            for a in bx.args.iter_mut() {
                retarget_sampled_spans(a, span);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            retarget_sampled_spans(left, span);
            retarget_sampled_spans(right, span);
        }
        ExprKind::Range(l, r) => {
            retarget_sampled_spans(l, span);
            retarget_sampled_spans(r, span);
        }
        ExprKind::Unary { operand, .. } | ExprKind::Paren(operand) => {
            retarget_sampled_spans(operand, span)
        }
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => {
            retarget_sampled_spans(condition, span);
            retarget_sampled_spans(then_expr, span);
            retarget_sampled_spans(else_expr, span);
        }
        ExprKind::Concatenation(parts) => {
            for p in parts {
                retarget_sampled_spans(p, span);
            }
        }
        ExprKind::Replication(bx) => {
            retarget_sampled_spans(&mut bx.count, span);
            for p in bx.exprs.iter_mut() {
                retarget_sampled_spans(p, span);
            }
        }
        ExprKind::AssignmentPattern(items) => {
            for it in items {
                match it {
                    AssignmentPatternItem::Ordered(x)
                    | AssignmentPatternItem::Named(_, x)
                    | AssignmentPatternItem::Typed(_, x)
                    | AssignmentPatternItem::Default(x) => retarget_sampled_spans(x, span),
                    AssignmentPatternItem::Keyed(k, x) => {
                        retarget_sampled_spans(k, span);
                        retarget_sampled_spans(x, span);
                    }
                }
            }
        }
        ExprKind::NamedArg(bx) => {
            if let Some(x) = bx.expr.as_mut() {
                retarget_sampled_spans(x, span);
            }
        }
        ExprKind::Inside(bx) => {
            retarget_sampled_spans(&mut bx.expr, span);
            for r in &mut bx.ranges {
                retarget_sampled_spans(r, span);
            }
        }
        ExprKind::Matches { expr, .. } => retarget_sampled_spans(expr, span),
        ExprKind::MemberAccess(bx) => retarget_sampled_spans(&mut bx.expr, span),
        ExprKind::Specialization(bx) => retarget_sampled_spans(&mut bx.base, span),
        ExprKind::Index { expr, index } => {
            retarget_sampled_spans(expr, span);
            retarget_sampled_spans(index, span);
        }
        ExprKind::RangeSelect(bx) => {
            retarget_sampled_spans(&mut bx.expr, span);
            retarget_sampled_spans(&mut bx.left, span);
            retarget_sampled_spans(&mut bx.right, span);
        }
        ExprKind::WithClause { expr, filter } => {
            retarget_sampled_spans(expr, span);
            retarget_sampled_spans(filter, span);
        }
        ExprKind::RandomizeWith(bx) => retarget_sampled_spans(&mut bx.call, span),
        ExprKind::AssignExpr { lvalue, rvalue } => {
            retarget_sampled_spans(lvalue, span);
            retarget_sampled_spans(rvalue, span);
        }
        ExprKind::StreamOp(bx) => {
            if let Some(s) = &mut bx.slice_size {
                retarget_sampled_spans(s, span);
            }
            for x in &mut bx.exprs {
                retarget_sampled_spans(x, span);
            }
        }
        ExprKind::Tagged(bx) => {
            if let Some(x) = &mut bx.inner {
                retarget_sampled_spans(x, span);
            }
        }
        ExprKind::SvaClocked(bx) => {
            for ev in &mut bx.events {
                retarget_sampled_spans(&mut ev.expr, span);
                if let Some(guard) = &mut ev.iff {
                    retarget_sampled_spans(guard, span);
                }
            }
            retarget_sampled_spans(&mut bx.body, span);
        }
        ExprKind::ShallowCopy { source } => retarget_sampled_spans(source, span),
        ExprKind::TypedPattern { pattern, .. } => retarget_sampled_spans(pattern, span),
        _ => {}
    }
}

/// Collect the `(start, end)` spans of all sampled-value system calls
/// (`$rose/$fell/$stable/$changed/$past`) inside an expanded `let` expression.
pub(crate) fn collect_sampled_spans(e: &Expression, out: &mut Vec<(u32, u32)>) {
    use crate::ast::expr::{AssignmentPatternItem, ExprKind};
    let sampled = |sc: &crate::ast::expr::SystemCallData| -> bool {
        matches!(
            sc.name.as_str(),
            "$rose" | "$fell" | "$stable" | "$changed" | "$past"
        )
    };
    match &e.kind {
        ExprKind::SystemCall(sc) => {
            if sampled(sc) {
                out.push((e.span.start, e.span.end));
            }
            for a in sc.args.iter() {
                collect_sampled_spans(a, out);
            }
        }
        ExprKind::Call(bx) => {
            collect_sampled_spans(&bx.func, out);
            for a in bx.args.iter() {
                collect_sampled_spans(a, out);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_sampled_spans(left, out);
            collect_sampled_spans(right, out);
        }
        ExprKind::Range(l, r) => {
            collect_sampled_spans(l, out);
            collect_sampled_spans(r, out);
        }
        ExprKind::Unary { operand, .. } | ExprKind::Paren(operand) => {
            collect_sampled_spans(operand, out)
        }
        ExprKind::Conditional {
            condition,
            then_expr,
            else_expr,
        } => {
            collect_sampled_spans(condition, out);
            collect_sampled_spans(then_expr, out);
            collect_sampled_spans(else_expr, out);
        }
        ExprKind::Concatenation(parts) => {
            for p in parts {
                collect_sampled_spans(p, out);
            }
        }
        ExprKind::Replication(bx) => {
            collect_sampled_spans(&bx.count, out);
            for p in bx.exprs.iter() {
                collect_sampled_spans(p, out);
            }
        }
        ExprKind::AssignmentPattern(items) => {
            for it in items {
                match it {
                    AssignmentPatternItem::Ordered(x)
                    | AssignmentPatternItem::Named(_, x)
                    | AssignmentPatternItem::Typed(_, x)
                    | AssignmentPatternItem::Default(x) => collect_sampled_spans(x, out),
                    AssignmentPatternItem::Keyed(k, x) => {
                        collect_sampled_spans(k, out);
                        collect_sampled_spans(x, out);
                    }
                }
            }
        }
        ExprKind::NamedArg(bx) => {
            if let Some(x) = bx.expr.as_ref() {
                collect_sampled_spans(x, out);
            }
        }
        ExprKind::Inside(bx) => {
            collect_sampled_spans(&bx.expr, out);
            for r in &bx.ranges {
                collect_sampled_spans(r, out);
            }
        }
        ExprKind::Matches { expr, .. } => collect_sampled_spans(expr, out),
        ExprKind::MemberAccess(bx) => collect_sampled_spans(&bx.expr, out),
        ExprKind::Specialization(bx) => collect_sampled_spans(&bx.base, out),
        ExprKind::Index { expr, index } => {
            collect_sampled_spans(expr, out);
            collect_sampled_spans(index, out);
        }
        ExprKind::RangeSelect(bx) => {
            collect_sampled_spans(&bx.expr, out);
            collect_sampled_spans(&bx.left, out);
            collect_sampled_spans(&bx.right, out);
        }
        ExprKind::WithClause { expr, filter } => {
            collect_sampled_spans(expr, out);
            collect_sampled_spans(filter, out);
        }
        ExprKind::RandomizeWith(bx) => collect_sampled_spans(&bx.call, out),
        ExprKind::AssignExpr { lvalue, rvalue } => {
            collect_sampled_spans(lvalue, out);
            collect_sampled_spans(rvalue, out);
        }
        ExprKind::StreamOp(bx) => {
            if let Some(s) = &bx.slice_size {
                collect_sampled_spans(s, out);
            }
            for x in &bx.exprs {
                collect_sampled_spans(x, out);
            }
        }
        ExprKind::Tagged(bx) => {
            if let Some(x) = &bx.inner {
                collect_sampled_spans(x, out);
            }
        }
        ExprKind::SvaClocked(bx) => {
            for ev in &bx.events {
                collect_sampled_spans(&ev.expr, out);
                if let Some(guard) = &ev.iff {
                    collect_sampled_spans(guard, out);
                }
            }
            collect_sampled_spans(&bx.body, out);
        }
        ExprKind::ShallowCopy { source } => collect_sampled_spans(source, out),
        ExprKind::TypedPattern { pattern, .. } => collect_sampled_spans(pattern, out),
        _ => {}
    }
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct NettypeDeclaration {
    pub data_type: DataType,
    pub name: Identifier,
    #[cfg_attr(feature = "serde", serde(default))]
    pub resolver_scopes: Vec<super::types::TypeScope>,
    pub resolver: Option<Identifier>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct SpecifyBlock {
    pub paths: Vec<SpecifyPath>,
    /// IEEE 1364 §15.6 negative-timing-check DELAYED nets: the trailing
    /// `delayed_reference`/`delayed_data` arguments of `$setuphold`/`$recrem`
    /// (etc.). Each entry is (delayed_net, source_signal). Vendor cells route
    /// their functional clock/data path through these nets, so a functional
    /// simulator that does not model the check must still drive them —
    /// zero-delay, i.e. `assign delayed_net = source_signal`. Without this the
    /// cell's clock is undriven (x) and its flops never evaluate.
    pub delayed_nets: Vec<(String, String)>,
    /// §31 timing checks (`$setup`, `$hold`, `$width`, ...), in source order.
    #[cfg_attr(feature = "serde", serde(default))]
    pub timing_checks: Vec<TimingCheck>,
    pub span: Span,
}

/// IEEE 1800-2017 §31 timing check: the system task name (`$setuphold`) and
/// its arguments in source order. An omitted argument (`, ,`) is `None`.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct TimingCheck {
    pub name: String,
    pub args: Vec<Option<TimingCheckArg>>,
    pub span: Span,
}

/// One timing check argument. Event arguments may carry an edge control and
/// a `&&&` condition; limits, notifiers and flags are plain expressions.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct TimingCheckArg {
    /// §31.5 edge control as a transition mask (see [`timing_edge_bit`]);
    /// `None` when the argument has no edge control (any value change).
    pub edges: Option<u16>,
    pub expr: Expression,
    pub cond: Option<Expression>,
    /// Source spelling (`posedge clk &&& en`), for diagnostics.
    pub text: String,
}

/// Bit of a [`TimingCheckArg::edges`] mask for the `from -> to` transition,
/// levels encoded 0, 1, 2. §31.5 treats z like x, so 2 stands for both.
pub const fn timing_edge_bit(from: u8, to: u8) -> u16 {
    1u16 << ((from as u16) * 3 + to as u16)
}

/// `posedge`: 0->1, 0->x, x->1 (§31.5, same set as §9.4.2).
pub const TIMING_POSEDGE: u16 =
    timing_edge_bit(0, 1) | timing_edge_bit(0, 2) | timing_edge_bit(2, 1);

/// `negedge`: 1->0, 1->x, x->0.
pub const TIMING_NEGEDGE: u16 =
    timing_edge_bit(1, 0) | timing_edge_bit(1, 2) | timing_edge_bit(2, 0);

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct SpecifyPath {
    /// First terminal descriptors including selects, for §30.7.1 matching.
    #[cfg_attr(feature = "serde", serde(skip))]
    pub pulse_terminals: Option<(String, String)>,
    /// Input terminal base names.
    pub srcs: Vec<Identifier>,
    /// Output terminals (base names).
    pub dsts: Vec<Identifier>,
    /// §30.4.4 `if (cond)` of a state-dependent path.
    pub cond: Option<Expression>,
    /// The condition's unqualified source text, for SDF path matching.
    pub cond_text: Option<String>,
    /// Edge of an edge-sensitive path, for SDF path matching.
    pub edge: Option<String>,
    /// §30.4.4.3 `ifnone`.
    pub ifnone: bool,
    /// §30.5.1 delay list: 1, 2, 3, 6 or 12 values, each already the
    /// min/typ/max selection.
    pub delays: Vec<Expression>,
    /// §30.7.1 `PATHPULSE$` limits of this path, reject then error; empty
    /// when no `PATHPULSE$` names it.
    #[cfg_attr(feature = "serde", serde(default))]
    pub pulse_limits: Vec<Expression>,
    /// §30.7.4 pulse style of each of `dsts` (`PULSE_ONDETECT`,
    /// `PULSE_SHOWCANCELLED`); empty when none is declared.
    #[cfg_attr(feature = "serde", serde(default))]
    pub pulse_styles: Vec<u8>,
    pub span: Span,
}

/// §30.7.4.1 `pulsestyle_ondetect`: a pulse filtered to x turns the output
/// to x when it is detected, not at the time of its leading edge.
pub const PULSE_ONDETECT: u8 = 1;
/// §30.7.4.2 `showcancelled`: a pulse whose trailing edge is scheduled
/// before its leading edge shows as x.
pub const PULSE_SHOWCANCELLED: u8 = 2;

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct DPIImport {
    pub property: Option<DPIProperty>,
    pub c_name: Option<String>,
    pub proto: DPIProto,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct DPIExport {
    pub c_name: Option<String>,
    pub proto: DPIProto,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum DPIProto {
    Function(FunctionDeclaration),
    Task(TaskDeclaration),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum DPIProperty {
    Context,
    Pure,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ClockingDeclaration {
    pub name: Identifier,
    /// §14.3, §23.9: the block's declaration in its definition's tree, from
    /// the binder; a generate block's copies rename the block by it.
    #[cfg_attr(feature = "serde", serde(skip))]
    pub decl: super::binding::Bound,
    /// LRM §14.3: clock event (e.g. `@(posedge clk)`). The signal
    /// expression is captured so the simulator can snapshot input
    /// signals before each clock edge. None when the clocking block
    /// was declared without an event — implementation-defined behavior.
    #[cfg_attr(feature = "serde", serde(default))]
    pub clock_signal: Option<Identifier>,
    /// §23.9: the binding of `clock_signal`.
    #[cfg_attr(feature = "serde", serde(skip))]
    pub clock_bound: super::binding::Bound,
    /// LRM §14.3: the clock event's EDGE (`posedge`/`negedge`/`edge`). `None`
    /// when any change of `clock_signal` is the event. Without this the
    /// block would always sync on posedge even for `@(negedge clk)`.
    #[cfg_attr(feature = "serde", serde(default))]
    pub clock_edge: Option<super::stmt::Edge>,
    /// §14.4: the signal whose edges an output skew such as `output negedge`
    /// names, when `clock_signal` is the hidden variable that a clocking event
    /// of another form changes (`CLOCKING_EVENT_PREFIX`).
    #[cfg_attr(feature = "serde", serde(default))]
    pub skew_clock: Option<Identifier>,
    /// §23.9: the binding of `skew_clock`.
    #[cfg_attr(feature = "serde", serde(skip))]
    pub skew_clock_bound: super::binding::Bound,
    /// §14.4 `default input #d` skew expression, if declared.
    #[cfg_attr(feature = "serde", serde(default))]
    pub default_input_skew: Option<Box<super::expr::Expression>>,
    /// §14.4 `default output #d` skew expression, if declared.
    #[cfg_attr(feature = "serde", serde(default))]
    pub default_output_skew: Option<Box<super::expr::Expression>>,
    /// §14.3 edge of a `default output negedge` skew, if declared.
    #[cfg_attr(feature = "serde", serde(default))]
    pub default_output_edge: Option<super::stmt::Edge>,
    /// LRM §14.11: true when declared `default clocking ...` — the block
    /// that procedural cycle delays (`##N`) synchronize to.
    #[cfg_attr(feature = "serde", serde(default))]
    pub is_default: bool,
    pub signals: Vec<ClockingSignal>,
    pub items: Vec<super::stmt::Statement>, // Approximate clocking body as statements
    pub endlabel: Option<Identifier>,
    pub span: Span,
}

/// §14.3: the hidden variables of a clocking block whose event is no edge of a
/// named signal: `<prefix><block>` changes at each event, and
/// `<prefix><block>$clock` holds the clock for an edge skew.
pub const CLOCKING_EVENT_PREFIX: &str = "__xz_clocking_event_";

/// IEEE 1800-2023 §14.4: a `#1step` clocking skew is carried as an
/// identifier expression with this name (no real identifier starts with a
/// digit), so it stays distinct from an absent skew and from `#1`.
pub const CLOCKING_ONE_STEP: &str = "1step";

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ClockingSignal {
    pub direction: PortDirection,
    pub name: Identifier,
    /// §14.4 per-signal skew (`output #0 sig;`). None = use the block default.
    #[cfg_attr(feature = "serde", serde(default))]
    pub skew: Option<super::expr::Expression>,
    /// §14.3 edge of a per-signal skew (`output negedge sig;`).
    #[cfg_attr(feature = "serde", serde(default))]
    pub skew_edge: Option<super::stmt::Edge>,
    /// §14.3 signal RENAMING: `input alias = actual_expr;` binds the clocking
    /// name to a different signal. None = the clocking name IS the signal.
    #[cfg_attr(feature = "serde", serde(default))]
    pub bound_to: Option<super::expr::Expression>,
    /// §23.9: the binding of `name` when the clockvar has no `= expression`
    /// (the signal of that name), from the binder.
    #[cfg_attr(feature = "serde", serde(skip))]
    pub bound: super::binding::Bound,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct CovergroupDeclaration {
    pub name: Identifier,
    /// §19.3 constructor formals: `covergroup cg (int lo, int hi);` — bound
    /// at `new(...)` and visible to coverpoint bins and options.
    #[cfg_attr(feature = "serde", serde(default))]
    pub ports: Vec<FunctionPort>,
    /// §19.8.1 `with function sample(tf_port_list)` formals: bound at each
    /// `cg.sample(args)` call and visible to the coverpoint expressions.
    #[cfg_attr(feature = "serde", serde(default))]
    pub sample_ports: Vec<FunctionPort>,
    pub event: Option<super::stmt::EventControl>,
    pub items: Vec<CovergroupItem>,
    pub endlabel: Option<Identifier>,
    pub span: Span,
}

impl CovergroupDeclaration {
    /// Every expression of the body and sampling event that names a design
    /// object (not the constructor or sample formals' defaults): coverpoint
    /// expressions and guards, bin values, options and cross guards.
    pub fn for_each_expr_mut(&mut self, f: &mut dyn FnMut(&mut Expression)) {
        if let Some(ev) = &mut self.event {
            match ev {
                super::stmt::EventControl::HierIdentifier(e) => f(e),
                super::stmt::EventControl::EventExpr(list) => {
                    for ee in list {
                        f(&mut ee.expr);
                        if let Some(g) = &mut ee.iff {
                            f(g);
                        }
                    }
                }
                _ => {}
            }
        }
        for it in &mut self.items {
            match it {
                CovergroupItem::Coverpoint(cp) => {
                    f(&mut cp.expr);
                    if let Some(g) = &mut cp.iff_guard {
                        f(g);
                    }
                    for b in &mut cp.bins {
                        if let Some(set) = &mut b.set_expr {
                            f(set);
                        }
                        for r in &mut b.values {
                            r.for_each_expr_mut(f);
                        }
                        if let Some(n) = &mut b.array_size {
                            f(n);
                        }
                        for step in b.transitions.iter_mut().flatten() {
                            for r in &mut step.values {
                                r.for_each_expr_mut(f);
                            }
                            if let Some(rep) = &mut step.repeat {
                                f(&mut rep.lo);
                                if let Some(h) = &mut rep.hi {
                                    f(h);
                                }
                            }
                        }
                    }
                    for (_, v) in &mut cp.options {
                        f(v);
                    }
                }
                CovergroupItem::Cross(cr) => {
                    if let Some(g) = &mut cr.iff_guard {
                        f(g);
                    }
                    for b in &mut cr.bins {
                        b.select.for_each_expr_mut(f);
                        if let Some(g) = &mut b.iff_guard {
                            f(g);
                        }
                    }
                    for (_, v) in &mut cr.options {
                        f(v);
                    }
                }
                CovergroupItem::Option { val, .. } | CovergroupItem::TypeOption { val, .. } => {
                    f(val)
                }
            }
        }
    }
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum CovergroupItem {
    Coverpoint(Coverpoint),
    Cross(Cross),
    Option { name: String, val: Expression },
    TypeOption { name: String, val: Expression },
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Coverpoint {
    pub name: Option<Identifier>,
    pub expr: Expression,
    /// IEEE 1800-2023 §19.5 `coverpoint real <expr>` — the sampled expression
    /// is real-valued, so bins are ranges over reals rather than over integral
    /// values. False for an ordinary integral coverpoint.
    #[cfg_attr(feature = "serde", serde(default))]
    pub is_real: bool,
    /// LRM §19.5 `coverpoint x iff (guard)` — sample is skipped when the
    /// guard evaluates false. `None` means "always sample".
    #[cfg_attr(feature = "serde", serde(default))]
    pub iff_guard: Option<Expression>,
    /// LRM §19.5 explicit bins. Empty when the coverpoint uses the implicit
    /// "every distinct sampled value is its own bin" model.
    #[cfg_attr(feature = "serde", serde(default))]
    pub bins: Vec<CoverBin>,
    /// LRM §19.7 coverpoint-level options — `option.at_least = N`,
    /// `option.weight = W` declared inside the coverpoint body. Stored as
    /// (option_name, value_expr) pairs; empty when none.
    #[cfg_attr(feature = "serde", serde(default))]
    pub options: Vec<(String, Expression)>,
    pub span: Span,
}

/// LRM §19.5 bin declaration: `bins`, `ignore_bins`, `illegal_bins` or a
/// `default` bin, over a value list, a wildcard pattern list or a list of
/// transitions.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct CoverBin {
    pub name: Identifier,
    pub kind: CoverBinKind,
    pub values: Vec<ConstraintRange>,
    /// LRM §19.5.1 `bins name[]` (one bin per value) or `bins name[N]`.
    #[cfg_attr(feature = "serde", serde(default))]
    pub array_form: bool,
    /// The `N` of `bins name[N]`: the values are spread over N bins.
    #[cfg_attr(feature = "serde", serde(default))]
    pub array_size: Option<Expression>,
    /// LRM §19.5 `wildcard bins name = { pattern };` — bit-wise match
    /// where `x`/`z`/`?` bits in `pattern` are don't-cares. Sampler
    /// switches to per-bit compare honoring the value's xz_bits mask.
    #[cfg_attr(feature = "serde", serde(default))]
    pub is_wildcard: bool,
    /// LRM §19.5.2 transition bins, one entry per parenthesized
    /// `trans_set` of the list (`(1 => 2), (5 => 6)`); each is the chain
    /// of its `=>` steps.
    #[cfg_attr(feature = "serde", serde(default))]
    pub transitions: Vec<Vec<TransStep>>,
    pub span: Span,
    /// LRM §19.5 `bins b = {..} iff (expr);` — the bin is not incremented
    /// while the guard is false.
    #[cfg_attr(feature = "serde", serde(default))]
    pub iff_guard: Option<Expression>,
    /// LRM §19.5.1.1 `bins b[] = {..} with (expr);` — only the values for
    /// which `expr` holds, with `item` bound to the value, are in the bin.
    #[cfg_attr(feature = "serde", serde(default))]
    pub with_filter: Option<Expression>,
    /// LRM §19.5.1.2 `bins b = set_covergroup_expression;` (also the
    /// §19.5.1.1 own-coverpoint form `bins b[] = cp with (expr);`): the
    /// expression whose array value, evaluated when the covergroup
    /// instance is constructed, defines the bin's values. `values` is
    /// empty when this is set.
    #[cfg_attr(feature = "serde", serde(default))]
    pub set_expr: Option<Expression>,
}

/// One step of a §19.5.2 transition: a value set (`1, [3:4]`) with an
/// optional repetition (`[* n]`, `[-> n]`, `[= n]`, or an `n:m` range).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct TransStep {
    pub values: Vec<ConstraintRange>,
    pub repeat: Option<TransRepeat>,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct TransRepeat {
    pub kind: TransRepeatKind,
    pub lo: Expression,
    /// The upper bound of `n:m` (`$` is unbounded); `None` repeats exactly `lo`.
    pub hi: Option<Expression>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum TransRepeatKind {
    /// `[* n]`: n consecutive matching samples.
    Consecutive,
    /// `[-> n]`: n matching samples, not necessarily consecutive, the last
    /// one ending the step.
    Goto,
    /// `[= n]`: like goto, but any non-matching samples may follow.
    NonConsecutive,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum CoverBinKind {
    Bins,
    Ignore,
    Illegal,
    Default,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Cross {
    pub name: Option<Identifier>,
    pub items: Vec<Identifier>,
    /// LRM §19.6 `cross x, y iff (guard)` — skip the cross sample when
    /// guard is false. Mirrors `Coverpoint.iff_guard`.
    #[cfg_attr(feature = "serde", serde(default))]
    pub iff_guard: Option<Expression>,
    /// LRM §19.6.1 bins, ignore_bins and illegal_bins of the cross body.
    #[cfg_attr(feature = "serde", serde(default))]
    pub bins: Vec<CrossBin>,
    /// §19.7 cross-level `option.NAME = expr;` items.
    #[cfg_attr(feature = "serde", serde(default))]
    pub options: Vec<(String, Expression)>,
    /// §19.6.1 / A.2.11 `cross_body_item`: function declarations in the
    /// cross body, callable from its bins selections (typically returning
    /// the cross's implicit `CrossQueueType`, §19.6.1.3/§19.6.1.4). Their
    /// scope is the cross itself.
    #[cfg_attr(feature = "serde", serde(default))]
    pub functions: Vec<FunctionDeclaration>,
    pub span: Span,
}

/// LRM §19.6.1 `bins NAME = select_expression [iff (expr)];` in a cross body.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct CrossBin {
    pub name: Identifier,
    pub kind: CoverBinKind,
    pub select: CrossSelect,
    pub iff_guard: Option<Expression>,
}

/// LRM §19.6.1 select_expression: a set of the cross's product bins.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum CrossSelect {
    /// `binsof(cp)` or `binsof(cp.bin)`, optionally `intersect {ranges}`:
    /// the product bins whose `cp` bin is that bin, or has a value in the
    /// ranges.
    Binsof {
        cp: Identifier,
        bin: Option<Identifier>,
        intersect: Option<Vec<ConstraintRange>>,
    },
    Not(Box<CrossSelect>),
    And(Box<CrossSelect>, Box<CrossSelect>),
    Or(Box<CrossSelect>, Box<CrossSelect>),
    /// `select with (expr) [matches policy]` (§19.6.1.2): the product bins
    /// holding enough value tuples for which `expr`, over the cross item
    /// names, is true.
    With(Box<CrossSelect>, Expression, Option<CrossMatches>),
    /// §19.6.1.4 `cross_set_expression [matches policy]`: an expression
    /// evaluating to the cross's `CrossQueueType` (a queue of value
    /// tuples), e.g. a cross-body function call, a queue variable, a
    /// `CrossQueueType'(q)` cast, or an assignment-pattern tuple list
    /// `'{'{1,2}, '{3,4}}`. Evaluated when the covergroup instance is
    /// constructed, like a coverpoint set expression (§19.5.1.2).
    Set {
        expr: Expression,
        matches: Option<CrossMatches>,
    },
    /// A §19.6.1.4 set expression after construction-time evaluation: the
    /// value tuples it yielded, one value per cross item in order.
    Tuples {
        tuples: Vec<Vec<Expression>>,
        matches: Option<CrossMatches>,
    },
    /// The cross's own name: every product bin.
    All,
}

/// §19.6.1.2/§19.6.1.4 `matches` selection policy: a candidate bin tuple
/// is selected when at least this many of its value tuples satisfy the
/// `with` expression / are present in the set expression. The default
/// (no clause) is one; `matches $` requires every value tuple.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum CrossMatches {
    Count(Expression),
    All,
}

impl CrossMatches {
    pub fn for_each_expr_mut(&mut self, f: &mut dyn FnMut(&mut Expression)) {
        if let CrossMatches::Count(e) = self {
            f(e);
        }
    }
}

impl CrossSelect {
    pub fn for_each_expr_mut(&mut self, f: &mut dyn FnMut(&mut Expression)) {
        match self {
            CrossSelect::Binsof { intersect, .. } => {
                for r in intersect.iter_mut().flatten() {
                    r.for_each_expr_mut(f);
                }
            }
            CrossSelect::Not(a) => a.for_each_expr_mut(f),
            CrossSelect::And(a, b) | CrossSelect::Or(a, b) => {
                a.for_each_expr_mut(f);
                b.for_each_expr_mut(f);
            }
            // A `with` expression names the cross's coverpoints, not design
            // objects: left out. Its `matches` count names design objects.
            CrossSelect::With(a, _, m) => {
                a.for_each_expr_mut(f);
                if let Some(m) = m {
                    m.for_each_expr_mut(f);
                }
            }
            CrossSelect::Set { expr, matches } => {
                f(expr);
                if let Some(m) = matches {
                    m.for_each_expr_mut(f);
                }
            }
            CrossSelect::Tuples { tuples, matches } => {
                for t in tuples {
                    for v in t {
                        f(v);
                    }
                }
                if let Some(m) = matches {
                    m.for_each_expr_mut(f);
                }
            }
            CrossSelect::All => {}
        }
    }
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct PropertyDeclaration {
    pub name: Identifier,
    /// §16.6 formal port names, in declaration order. Captured so
    /// `assert property (p(actuals))` can substitute formals→actuals.
    #[cfg_attr(feature = "serde", serde(default))]
    pub ports: Vec<Identifier>,
    /// §16.8, §16.12: the default actual argument of each formal, parallel
    /// to `ports`; `None` for a formal without one.
    #[cfg_attr(feature = "serde", serde(default))]
    pub port_defaults: Vec<Option<super::expr::Expression>>,
    /// §16.8.1, §16.12.19: the declared type of each formal, parallel
    /// to `ports`; `None` for an untyped, `sequence` or `event` formal.
    /// A formal after a typed one inherits its type unless declared
    /// `untyped`, which the parser has already resolved.
    #[cfg_attr(feature = "serde", serde(default))]
    pub port_types: Vec<Option<super::types::DataType>>,
    pub items: Vec<super::stmt::Statement>, // Approximate property body as statements for parsing
    /// LRM §16.6 property body, captured when it matches the common
    /// `@(clk_event) <expr>` shape. Used by `assert property (p_name)`
    /// to inline the body without re-parsing. `None` for property
    /// bodies the parser couldn't structure as a single expression
    /// (those still parse — the items list is exhausted token-by-
    /// token — but the inline-substitution path is skipped).
    #[cfg_attr(feature = "serde", serde(default))]
    pub body: Option<super::expr::Expression>,
    pub endlabel: Option<Identifier>,
    pub span: Span,
    /// The declaration's id in its definition's tree, from the binder (§23.9).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub decl: super::binding::Bound,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct SequenceDeclaration {
    pub name: Identifier,
    /// §16.5 formal port names, in declaration order (see
    /// PropertyDeclaration::ports).
    #[cfg_attr(feature = "serde", serde(default))]
    pub ports: Vec<Identifier>,
    /// §16.8: the default actual argument of each formal, parallel to
    /// `ports`; `None` for a formal without one.
    #[cfg_attr(feature = "serde", serde(default))]
    pub port_defaults: Vec<Option<super::expr::Expression>>,
    /// §16.8.1: the declared type of each formal, parallel to `ports`;
    /// `None` for an untyped, `sequence` or `event` formal (inheritance
    /// from a preceding typed formal already resolved by the parser).
    #[cfg_attr(feature = "serde", serde(default))]
    pub port_types: Vec<Option<super::types::DataType>>,
    pub items: Vec<super::stmt::Statement>, // Approximate sequence body as statements
    /// LRM §16.5 — sequence body when it matches the common
    /// `@(clk) <expr>` shape (an `SvaClocked` wrapper). Used for
    /// `assert property (s)` style references.
    #[cfg_attr(feature = "serde", serde(default))]
    pub body: Option<super::expr::Expression>,
    pub endlabel: Option<Identifier>,
    pub span: Span,
    /// The declaration's id in its definition's tree, from the binder (§23.9).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub decl: super::binding::Bound,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ModportDeclaration {
    pub items: Vec<ModportItem>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ModportItem {
    pub name: Identifier,
    pub ports: Vec<ModportPort>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ModportPort {
    pub direction: PortDirection,
    pub name: Identifier,
    pub span: Span,
    /// §25.5.4 modport EXPRESSION: `.name(expr)` binds the modport member
    /// to an expression over the interface's signals instead of a signal.
    #[cfg_attr(feature = "serde", serde(default))]
    pub expr: Option<super::expr::Expression>,
}

/// IEEE 1800 §28.12: output drive strengths for zero and one.
#[derive(Debug, Clone, Copy)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct PrimitiveStrength(std::num::NonZeroU8);

impl PrimitiveStrength {
    pub(crate) fn from_text(spec: &str) -> Self {
        let mut levels = [6, 6];
        for token in spec.split(',') {
            let Some((level, polarity)) = token.split_at_checked(token.len().saturating_sub(1))
            else {
                continue;
            };
            let polarity = match polarity {
                "0" => 0,
                "1" => 1,
                _ => continue,
            };
            levels[polarity] = match level {
                "highz" => 0,
                "weak" => 3,
                "pull" => 5,
                "supply" => 7,
                _ => 6,
            };
        }
        Self(std::num::NonZeroU8::new(levels[0] * 8 + levels[1] + 1).expect("strength pair"))
    }

    /// One octal digit per polarity, zero first.
    pub fn code(self) -> u8 {
        self.0.get() - 1
    }
}

/// Verilog gate-level primitive instantiation (IEEE 1800-2017 §28)
/// e.g., `and and0 (out, in1, in2);`  `not not0 (out, in);`
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct GateInstantiation {
    pub gate_type: GateType,
    /// Explicit drive or pull strength, in source order.
    #[cfg_attr(feature = "serde", serde(default))]
    pub strength: Option<PrimitiveStrength>,
    /// `buf #(d) g(y, a);` — the gate's RISE delay (the first expression of
    /// the delay spec). Counts the enclosing module's timeunit until the
    /// elaborator pre-scales it to ticks.
    #[cfg_attr(feature = "serde", serde(default))]
    pub delay: Option<Box<Expression>>,
    /// §28.11 `#(rise, fall)` — the FALL delay (second expression), applied to
    /// 1→0 output transitions. `None` when the spec gave a single delay, in
    /// which case the rise value governs both edges. A third (turn-off) value
    /// is carried separately for primitives that allow delay3.
    #[cfg_attr(feature = "serde", serde(default))]
    pub delay_fall: Option<Box<Expression>>,
    /// §28.11: optional turn-off delay of a delay3 primitive.
    #[cfg_attr(feature = "serde", serde(default))]
    pub delay_off: Option<Box<Expression>>,
    pub instances: Vec<GateInstance>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct GateInstance {
    pub name: Option<Identifier>,
    /// §28.3.5 array-of-instances range (`nand g[3:0] (...)`); empty for a
    /// single instance. The elaborator expands it into one instance per
    /// element, slicing or broadcasting each terminal per §28.3.6.
    #[cfg_attr(feature = "serde", serde(default))]
    pub dimensions: Vec<UnpackedDimension>,
    /// First element is output, rest are inputs (for most gates).
    /// For buf/not: first is output, last is input.
    pub terminals: Vec<Expression>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum GateType {
    And,
    Nand,
    Or,
    Nor,
    Xor,
    Xnor,
    Buf,
    Not,
    Bufif0,
    Bufif1,
    Notif0,
    Notif1,
    // §28 switch (MOS/bidirectional/pull) primitives
    Nmos,
    Pmos,
    Cmos,
    Rnmos,
    Rpmos,
    Rcmos,
    Tran,
    Rtran,
    Tranif0,
    Tranif1,
    Rtranif0,
    Rtranif1,
    Pullup,
    Pulldown,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct PortDeclaration {
    pub direction: PortDirection,
    pub net_type: Option<NetType>,
    pub data_type: DataType,
    pub declarators: Vec<VarDeclarator>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct NetDeclaration {
    pub net_type: NetType,
    pub data_type: DataType,
    /// Rare drive-strength and net-delay specs, boxed so plain `wire` items
    /// pay 8 B instead of 48 B inline (#721).
    #[cfg_attr(feature = "serde", serde(default))]
    pub extras: Option<Box<NetDeclExtras>>,
    pub declarators: Vec<NetDeclarator>,
    pub span: Span,
}

#[derive(Debug, Clone, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct NetDeclExtras {
    pub strength: Option<String>,
    /// §6.7.1 net delay: `#d` / first of `#(rise, fall[, turnoff])`.
    pub delay: Option<Box<Expression>>,
    /// Second delay of the pair/triple form: applied to a transition to 0.
    #[cfg_attr(feature = "serde", serde(default))]
    pub delay_fall: Option<Box<Expression>>,
    /// Third delay: applied to a transition to z.
    #[cfg_attr(feature = "serde", serde(default))]
    pub delay_off: Option<Box<Expression>>,
}

impl NetDeclaration {
    pub fn strength(&self) -> Option<&str> {
        self.extras.as_deref().and_then(|e| e.strength.as_deref())
    }
    pub fn delay(&self) -> Option<&Expression> {
        self.extras.as_deref().and_then(|e| e.delay.as_deref())
    }
    pub fn delay_fall(&self) -> Option<&Expression> {
        self.extras.as_deref().and_then(|e| e.delay_fall.as_deref())
    }
    pub fn delay_off(&self) -> Option<&Expression> {
        self.extras.as_deref().and_then(|e| e.delay_off.as_deref())
    }
    pub fn delay_mut(&mut self) -> Option<&mut Expression> {
        self.extras.as_deref_mut().and_then(|e| e.delay.as_deref_mut())
    }
    pub fn delay_fall_mut(&mut self) -> Option<&mut Expression> {
        self.extras.as_deref_mut().and_then(|e| e.delay_fall.as_deref_mut())
    }
    pub fn delay_off_mut(&mut self) -> Option<&mut Expression> {
        self.extras.as_deref_mut().and_then(|e| e.delay_off.as_deref_mut())
    }
    pub fn make_extras(
        strength: Option<String>,
        delay: Option<Box<Expression>>,
        delay_fall: Option<Box<Expression>>,
        delay_off: Option<Box<Expression>>,
    ) -> Option<Box<NetDeclExtras>> {
        if strength.is_none() && delay.is_none() && delay_fall.is_none() && delay_off.is_none() {
            None
        } else {
            Some(Box::new(NetDeclExtras {
                strength,
                delay,
                delay_fall,
                delay_off,
            }))
        }
    }
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct NetDeclarator {
    pub name: Identifier,
    pub dimensions: Vec<UnpackedDimension>,
    pub init: Option<Box<Expression>>,
    /// The declaration's own id in its definition's tree (`Bound::decl`);
    /// `UNSET` when not bound. Written by the lexical binder (§23.9).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub decl: super::binding::Bound,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct DataDeclaration {
    pub const_kw: bool,
    pub var_kw: bool,
    pub lifetime: Option<Lifetime>,
    pub data_type: DataType,
    pub declarators: Vec<VarDeclarator>,
    pub span: Span,
    /// §26.2: a net declared in a package (`wire`, `supply1`, `wand`, ...),
    /// kept as package data with its net kind so elaboration registers it
    /// as a net (supply value, wired resolution).
    #[cfg_attr(feature = "serde", serde(default))]
    pub net_type: Option<NetType>,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ParameterDeclaration {
    pub local: bool,
    /// §6.20.5: true when this item is a `specparam` (parsed through the
    /// same declaration form as a localparam so it lands in the constant table). Kept
    /// so a later `parameter`/`localparam` initializer that reads it can be
    /// diagnosed as illegal. Defaults to false when omitted from JSON input.
    #[cfg_attr(feature = "serde", serde(default))]
    pub specparam: bool,
    pub kind: ParameterKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ParameterKind {
    Data {
        data_type: DataType,
        assignments: Vec<ParamAssignment>,
    },
    Type {
        assignments: Vec<TypeParamAssignment>,
    },
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ParamAssignment {
    pub name: Identifier,
    pub dimensions: Vec<UnpackedDimension>,
    pub init: Option<Expression>,
    /// The declaration's own id in its definition's tree (`Bound::decl`);
    /// `UNSET` when not bound. Written by the lexical binder (§23.9).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub decl: super::binding::Bound,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct TypeParamAssignment {
    pub name: Identifier,
    /// IEEE 1800-2023 §6.20.2.1: optional `extends <Base>` constraint
    /// that restricts the type argument to a class derived from `Base`.
    pub extends: Option<Identifier>,
    pub init: Option<DataType>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ForwardTypedefKind {
    #[default]
    None,
    Bare,
    Enum,
    Struct,
    Union,
    Class,
    InterfaceClass,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct TypedefDeclaration {
    pub data_type: DataType,
    pub name: Identifier,
    pub dimensions: Vec<UnpackedDimension>,
    pub span: Span,
    /// IEEE 1800-2017 §6.18: true for a bare forward type declaration
    /// `typedef name;` (no type body). Such a name must be resolved by a later
    /// full typedef in the same scope; elaboration errors otherwise.
    #[cfg_attr(feature = "serde", serde(default))]
    pub forward: bool,
    /// IEEE 1800-2023 §6.18: syntactic forward-type category when declared as
    /// a forward typedef (`bare`, `enum`, `struct`, `union`, `class`, `interface class`).
    #[cfg_attr(feature = "serde", serde(default))]
    pub forward_kind: ForwardTypedefKind,
    /// IEEE 1800-2023 §6.18: optional constant bit-selects on an indexed
    /// interface-based typedef (`typedef p[0].data_t my_t;`).
    #[cfg_attr(feature = "serde", serde(default))]
    pub iface_selects: Vec<super::expr::Expression>,
    /// §8.18: `local` or `protected` on a typedef of a class. Only the checks
    /// of the source read it.
    #[cfg_attr(feature = "serde", serde(skip))]
    pub visibility: Option<ClassQualifier>,
    /// The declaration's id in its definition's tree, from the binder (§23.9).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub decl: super::binding::Bound,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum AlwaysKind {
    Always,
    AlwaysComb,
    AlwaysFf,
    AlwaysLatch,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct AlwaysConstruct {
    pub kind: AlwaysKind,
    pub stmt: Statement,
    pub span: Span,
    /// §21.2.1.7: generate block scope prefix for %m hierarchy.
    #[cfg_attr(feature = "serde", serde(default))]
    pub gen_scope: String,
    /// §9.3.4, §27.6: the declarations of the block labels the procedure
    /// declares in its enclosing scope (`for_each_block_label`), from the
    /// binder.
    #[cfg_attr(feature = "serde", serde(skip))]
    pub label_decls: Vec<super::binding::Bound>,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct InitialConstruct {
    pub stmt: Statement,
    pub span: Span,
    /// §21.2.1.7: generate block scope prefix for %m hierarchy.
    #[cfg_attr(feature = "serde", serde(default))]
    pub gen_scope: String,
    /// §9.3.4, §27.6: the declarations of the block labels the procedure
    /// declares in its enclosing scope (`for_each_block_label`), from the
    /// binder.
    #[cfg_attr(feature = "serde", serde(skip))]
    pub label_decls: Vec<super::binding::Bound>,
    /// §24.3: true when this `initial` comes from a `program` nested inside a
    /// `module` (lowered to a `GenerateRegion` so its names share the module
    /// scope, while its `initial` procedures still belong to the Reactive
    /// region).
    #[cfg_attr(feature = "serde", serde(default))]
    pub is_program: bool,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct FinalConstruct {
    pub stmt: Statement,
    pub span: Span,
    /// §21.2.1.7, §27.6: generate block scope prefix, as for an initial
    /// procedure.
    #[cfg_attr(feature = "serde", serde(default))]
    pub gen_scope: String,
    /// §9.3.4, §27.6: the declarations of the block labels the procedure
    /// declares in its enclosing scope (`for_each_block_label`), from the
    /// binder.
    #[cfg_attr(feature = "serde", serde(skip))]
    pub label_decls: Vec<super::binding::Bound>,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ContinuousAssign {
    pub strength: Option<String>,
    /// `#d` / first of `#(rise, fall[, turnoff])` (§10.3.3).
    pub delay: Option<Box<Expression>>,
    /// Second delay of the pair/triple form: applied to a transition to 0.
    #[cfg_attr(feature = "serde", serde(default))]
    pub delay_fall: Option<Box<Expression>>,
    /// Third delay: applied to a transition to z.
    #[cfg_attr(feature = "serde", serde(default))]
    pub delay_off: Option<Box<Expression>>,
    pub assignments: Vec<(Expression, Expression)>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ModuleInstantiation {
    pub module_name: Identifier,
    /// Explicit output drive strength for UDP instantiations.
    #[cfg_attr(feature = "serde", serde(default))]
    pub strength: Option<PrimitiveStrength>,
    pub params: Option<Vec<ParamConnection>>,
    pub instances: Vec<HierarchicalInstance>,
    /// The scope of its definition's tree that holds it; `None` when not
    /// bound. Written by the lexical binder (§23.8.1).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub scope: Option<super::binding::ScopeId>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ParamValue {
    Expr(Expression),
    Type(DataType),
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ParamConnection {
    Ordered(Option<ParamValue>),
    Named {
        name: Identifier,
        value: Option<ParamValue>,
    },
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct HierarchicalInstance {
    pub name: Identifier,
    pub dimensions: Vec<UnpackedDimension>,
    pub connections: Vec<PortConnection>,
    /// §27.4: the loop index of each generate-for block around it in its
    /// definition, outermost first. Written by generate expansion.
    #[cfg_attr(feature = "serde", serde(skip))]
    pub gen_indices: Vec<i64>,
    /// The declaration's own id in its definition's tree (`Bound::decl`);
    /// `UNSET` when not bound. Written by the lexical binder (§23.9).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub decl: super::binding::Bound,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum PortConnection {
    Ordered(Option<Box<Expression>>),
    /// `.name(expr)`, `.name()` (explicitly unconnected) or `.name` (implicit
    /// connection to a same-named net). `implicit` is true only for the last,
    /// parenthesis-free form (§23.3.2.2), which requires a matching net; the
    /// `.name()` form is an explicit no-connect and imposes no such requirement.
    Named {
        name: Identifier,
        expr: Option<Box<Expression>>,
        implicit: bool,
    },
    /// Compact specialization of explicit `.name(ident)` where the actual is a
    /// bare single-segment unindexed identifier with no scope root. Eliminates
    /// both the boxed `Expression` and the `Vec<HierPathSegment>` heap
    /// allocation on the overwhelming majority of netlist port connections.
    NamedIdent {
        name: Identifier,
        actual: Identifier,
        #[cfg_attr(feature = "serde", serde(skip))]
        bound: super::binding::Bound,
    },
    Wildcard,
}

impl PortConnection {
    /// Construct a named port connection, automatically packing a bare
    /// single-segment unindexed identifier actual into `NamedIdent`.
    pub fn make_named(name: Identifier, expr: Option<Expression>, implicit: bool) -> Self {
        if !implicit {
            if let Some(expr) = expr {
                let is_bare_ident = matches!(
                    &expr.kind,
                    super::expr::ExprKind::Ident(h)
                        if h.root.is_none()
                            && h.path.len() == 1
                            && h.path[0].selects.is_empty()
                );
                if is_bare_ident {
                    if let super::expr::ExprKind::Ident(mut h) = expr.kind {
                        let actual = h.path.pop().unwrap().name;
                        return Self::NamedIdent {
                            name,
                            actual,
                            bound: h.bound,
                        };
                    }
                }
                return Self::Named {
                    name,
                    expr: Some(Box::new(expr)),
                    implicit: false,
                };
            }
        }
        Self::Named {
            name,
            expr: expr.map(Box::new),
            implicit,
        }
    }

    /// Materialize a `NamedIdent`'s bare actual identifier as an `Expression`.
    pub fn ident_expr(actual: &Identifier, bound: super::binding::Bound) -> Expression {
        Expression::new(
            super::expr::ExprKind::Ident(Box::new(super::expr::HierarchicalIdentifier {
                root: None,
                module_scoped: false,
                path: vec![super::expr::HierPathSegment {
                    name: actual.clone(),
                    selects: Vec::new(),
                    scoped: false,
                }],
                span: actual.span,
                cached_signal_id: Default::default(),
                cached_resolved_name: Default::default(),
                bound,
            })),
            actual.span,
        )
    }

    #[inline]
    pub fn named_port(&self) -> Option<&Identifier> {
        match self {
            Self::Named { name, .. } | Self::NamedIdent { name, .. } => Some(name),
            Self::Ordered(_) | Self::Wildcard => None,
        }
    }

    #[inline]
    pub fn is_named(&self) -> bool {
        matches!(self, Self::Named { .. } | Self::NamedIdent { .. })
    }

    /// Clone the actual expression if present (`NamedIdent` materializes an
    /// `ExprKind::Ident`). Returns `None` for `.name`, `.name()`, empty
    /// positional slots, and `.*`.
    pub fn actual_expr_cloned(&self) -> Option<Expression> {
        match self {
            Self::Ordered(e) | Self::Named { expr: e, .. } => e.as_deref().cloned(),
            Self::NamedIdent { actual, bound, .. } => Some(Self::ident_expr(actual, *bound)),
            Self::Wildcard => None,
        }
    }
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct GenerateRegion {
    pub items: Vec<ModuleItem>,
    pub span: Span,
}

/// A generate-if construct: if (cond) items [else if (cond) items]* [else items]
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct GenerateIf {
    /// Chain of (condition, items). Last entry may have None condition for `else`.
    pub branches: Vec<(Option<super::expr::Expression>, Vec<ModuleItem>)>,
    /// §27.6 `begin : label` block name per branch (parallel to `branches`).
    /// Empty (older cached ASTs) means all branches are unnamed.
    #[cfg_attr(feature = "serde", serde(default))]
    pub branch_labels: Vec<Option<String>>,
    /// Each branch label's declaration in its definition's tree (parallel to
    /// `branch_labels`), from the binder (§23.9, §27.6); `UNSET` when unnamed
    /// or not bound.
    #[cfg_attr(feature = "serde", serde(skip))]
    pub branch_label_decls: Vec<super::binding::Bound>,
    /// §27.5 per branch (parallel to `branches`): no `begin`, and the one item
    /// is a conditional generate, so the branch is not a scope.
    #[cfg_attr(feature = "serde", serde(default))]
    pub branch_direct: Vec<bool>,
    /// §27.6 name of an unnamed block of this construct, from the scope tree.
    #[cfg_attr(feature = "serde", serde(default))]
    pub implicit_name: String,
    pub span: Span,
}

/// A single arm of a generate-case construct.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct GenerateCaseArm {
    /// Constant expressions matched against the selector. Empty for the
    /// `default` arm.
    pub values: Vec<super::expr::Expression>,
    /// Generate items elaborated when this arm is selected.
    pub items: Vec<ModuleItem>,
    /// §27.6 `begin : label` block name for this arm.
    #[cfg_attr(feature = "serde", serde(default))]
    pub label: Option<String>,
    /// The label's declaration in its definition's tree, from the binder
    /// (§23.9, §27.6).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub label_decl: super::binding::Bound,
    /// §27.5: no `begin`, and the one item is a conditional generate, so the
    /// arm is not a scope.
    #[cfg_attr(feature = "serde", serde(default))]
    pub direct: bool,
}

/// A generate-case construct: case (selector) <arm>* endcase
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct GenerateCase {
    pub selector: super::expr::Expression,
    pub arms: Vec<GenerateCaseArm>,
    /// §27.6 name of an unnamed block of this construct, from the scope tree.
    #[cfg_attr(feature = "serde", serde(default))]
    pub implicit_name: String,
    pub span: Span,
}

/// A generate-for loop: for (init; cond; incr) items
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct GenerateFor {
    /// Genvar name
    pub var: String,
    /// Initial value — the literal fold of `init` only (0 for any other
    /// initializer); elaboration folds `init` itself.
    pub init_val: i64,
    /// §27.4: the genvar initializer, a constant expression (`i = P`,
    /// `i = -2`, `i = $low(a)`).
    #[cfg_attr(feature = "serde", serde(default))]
    pub init: Option<super::expr::Expression>,
    /// Condition expression
    pub cond: super::expr::Expression,
    /// Increment expression (genvar update)
    pub incr: super::expr::Expression,
    /// Body items to replicate
    pub items: Vec<ModuleItem>,
    /// Optional `begin : <label>` block name. Used to namespace per-iteration
    /// declaration renames so two generate-for blocks that share a genvar name
    /// (e.g. black-parrot's many `for (genvar i …) begin : <label>` blocks)
    /// don't collide on `sig__gf_i_<n>_`.
    #[cfg_attr(feature = "serde", serde(default))]
    pub name: Option<String>,
    /// The label's declaration in its definition's tree, from the binder
    /// (§23.9, §27.6).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub name_decl: super::binding::Bound,
    /// §27.6 name of the block when unnamed, from the scope tree.
    #[cfg_attr(feature = "serde", serde(default))]
    pub implicit_name: String,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct GenvarDeclaration {
    pub names: Vec<Identifier>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct FunctionDeclaration {
    pub lifetime: Option<Lifetime>,
    /// IEEE 1800-2023 §8.20.5: `function :final/:extends/:initial`.
    #[cfg_attr(feature = "serde", serde(default))]
    pub specifier: Option<MethodSpecifier>,
    pub return_type: DataType,
    pub name: TypeName,
    pub ports: Vec<FunctionPort>,
    pub items: super::shared_vec::SharedVec<super::stmt::Statement>,
    pub endlabel: Option<Identifier>,
    /// Non-ANSI body port declarations (`function f; input int x; …`). The
    /// main parser otherwise discards these (they parse to a `Null` stmt);
    /// retained here only for the strict-check pass (duplicate-port detection).
    /// Not consumed by elaboration — behavior-neutral.
    #[cfg_attr(feature = "serde", serde(default))]
    pub strict_body_ports: Vec<Identifier>,
    /// IEEE 1800-2023 §8.17: 1-based position (`pos + 1`) in `ports` where
    /// `default` appeared in a constructor's formal list (`None` when omitted).
    #[cfg_attr(feature = "serde", serde(default))]
    pub default_args_pos: Option<std::num::NonZeroU16>,
    /// The declaration's own id in its definition's tree (`Bound::decl`);
    /// `UNSET` when not bound. Written by the lexical binder (§23.9).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub decl: super::binding::Bound,
    pub span: Span,
}

impl FunctionDeclaration {
    /// Zero-based index in `ports` where `default` appeared in a constructor
    /// formal list (`None` when omitted).
    #[inline]
    pub fn default_args_index(&self) -> Option<usize> {
        self.default_args_pos.map(|p| (p.get() - 1) as usize)
    }
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct TaskDeclaration {
    pub lifetime: Option<Lifetime>,
    /// IEEE 1800-2023 §8.20.5: `task :final/:extends/:initial`.
    #[cfg_attr(feature = "serde", serde(default))]
    pub specifier: Option<MethodSpecifier>,
    pub name: TypeName,
    pub ports: Vec<FunctionPort>,
    pub items: super::shared_vec::SharedVec<super::stmt::Statement>,
    pub endlabel: Option<Identifier>,
    /// Non-ANSI body port declarations (`task t; input int x; …`); retained
    /// only for the strict-check pass. Not consumed by elaboration.
    #[cfg_attr(feature = "serde", serde(default))]
    pub strict_body_ports: Vec<Identifier>,
    /// §25.7: `task port.name`, a task a module defines for the interface
    /// connected to its interface port `port`.
    #[cfg_attr(feature = "serde", serde(default))]
    pub interface_port: Option<Identifier>,
    /// §25.7: an `extern` prototype (`extern task t(...);`), which declares
    /// a task defined elsewhere and has no body of its own.
    #[cfg_attr(feature = "serde", serde(default))]
    pub prototype: bool,
    /// §25.7.4: an `extern forkjoin` prototype: every module connected to
    /// the interface may define the task, and a call runs them all.
    #[cfg_attr(feature = "serde", serde(default))]
    pub forkjoin: bool,
    /// The declaration's own id in its definition's tree (`Bound::decl`);
    /// `UNSET` when not bound. Written by the lexical binder (§23.9).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub decl: super::binding::Bound,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct FunctionPort {
    pub direction: PortDirection,
    pub var_kw: bool,
    pub data_type: DataType,
    pub name: Identifier,
    pub dimensions: Vec<UnpackedDimension>,
    pub default: Option<Box<Expression>>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ImportDeclaration {
    pub items: Vec<ImportItem>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ImportItem {
    pub package: Identifier,
    pub item: Option<Identifier>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct TimeunitsDeclaration {
    pub unit: Option<String>,
    pub precision: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ClassDeclaration {
    pub virtual_kw: bool,
    #[cfg_attr(feature = "serde", serde(default))]
    pub is_interface: bool,
    /// IEEE 1800-2023 §8.20.5: `class :final <name>` — class cannot
    /// be extended.
    #[cfg_attr(feature = "serde", serde(default))]
    pub is_final: bool,
    pub name: Identifier,
    #[cfg_attr(feature = "serde", serde(skip))]
    pub decl: super::binding::Bound,
    pub params: Vec<ParameterDeclaration>,
    pub extends: Option<ClassExtends>,
    pub implements: Vec<Identifier>,
    #[cfg_attr(feature = "serde", serde(default))]
    pub implements_args: Vec<(String, Vec<ParamValue>)>,
    pub items: Vec<ClassItem>,
    pub endlabel: Option<Identifier>,
    pub span: Span,
}

/// extends clause: `extends base_class [(args)]`
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ClassExtends {
    pub name: Identifier,
    pub args: Vec<ParamValue>,
    pub span: Span,
    /// §8.13: the `::` scope prefix of a scoped base (`extends pkg::Base`
    /// keeps [`pkg`]), outermost first; empty for an unqualified base.
    /// `name` stays the final segment. Kept so a base named in two
    /// packages resolves to the one the prefix names (§26.3).
    #[cfg_attr(feature = "serde", serde(default))]
    pub scopes: Vec<Identifier>,
    /// IEEE 1800-2023 §8.17: `extends Base(default)` — the subclass
    /// constructor's arguments are forwarded to the superclass constructor.
    #[cfg_attr(feature = "serde", serde(default))]
    pub default_args: bool,
    /// Explicit constructor arguments written in `extends Base(...)` (distinguished
    /// from `#(...)` class parameter specialization arguments).
    #[cfg_attr(feature = "serde", serde(default))]
    pub has_ctor_args: bool,
    /// Superclass constructor arguments when `#(...)` is also present
    /// (`extends Base #(8) (H)`).
    #[cfg_attr(feature = "serde", serde(default))]
    pub ctor_args: Option<Box<Vec<ParamValue>>>,
    /// §6.18, §8.13: the binding of an unscoped base's name (a typedef may
    /// name the class).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub bound: super::binding::Bound,
}

/// Items that can appear inside a class body.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ClassItem {
    /// Property: class member variable
    Property(ClassProperty),
    /// Method: function or task
    Method(Box<ClassMethod>),
    /// Constraint declaration. Shared: a copy of the class (one per instance
    /// of the module declaring it, §8.3; one per specialization, §8.25)
    /// holds the same block until a rewriter takes it with `Arc::make_mut`.
    Constraint(std::sync::Arc<ClassConstraint>),
    /// Typedef inside class
    Typedef(Box<TypedefDeclaration>),
    /// User-defined nettype inside class (§6.6.7)
    Nettype(Box<NettypeDeclaration>),
    /// Parameter/localparam inside class
    Parameter(ParameterDeclaration),
    /// Class inside class (nested)
    Class(Box<ClassDeclaration>),
    /// Covergroup inside class
    Covergroup(Box<CovergroupDeclaration>),
    /// Import statement
    Import(ImportDeclaration),
    /// Empty item (stray semicolons)
    Empty,
}

/// Class property (member variable).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ClassProperty {
    pub qualifiers: Vec<ClassQualifier>,
    pub data_type: super::types::DataType,
    pub declarators: Vec<VarDeclarator>,
    pub span: Span,
}

/// Class method (function/task).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ClassMethod {
    pub qualifiers: Vec<ClassQualifier>,
    pub kind: ClassMethodKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ClassMethodKind {
    Function(FunctionDeclaration),
    Task(TaskDeclaration),
    /// Pure virtual prototype: `pure virtual function ...;`
    PureVirtual(FunctionDeclaration),
    /// extern method (body defined outside class)
    Extern(FunctionDeclaration),
}

/// Class constraint.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ClassConstraint {
    pub is_static: bool,
    #[cfg_attr(feature = "serde", serde(default))]
    pub is_extern: bool,
    #[cfg_attr(feature = "serde", serde(default))]
    pub has_body: bool,
    pub name: Identifier,
    pub items: Vec<ConstraintItem>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ConstraintItem {
    Expr(Expression),
    Inside {
        expr: Expression,
        range: Vec<ConstraintRange>,
        #[cfg_attr(feature = "serde", serde(default))]
        is_dist: bool,
        /// Parallel to `range`. Only populated when `is_dist`; absent entries
        /// (or all-`None` entries) mean "uniform weight 1 per LRM default".
        #[cfg_attr(feature = "serde", serde(default))]
        dist_weights: Vec<Option<DistWeight>>,
        span: Span,
    },
    Implication {
        condition: Expression,
        constraint: Box<ConstraintItem>,
        span: Span,
    },
    IfElse {
        condition: Expression,
        then_item: Box<ConstraintItem>,
        else_item: Option<Box<ConstraintItem>>,
        span: Span,
    },
    Foreach {
        array: Expression,
        vars: Vec<Option<Identifier>>,
        item: Box<ConstraintItem>,
        span: Span,
    },
    Solve {
        before: Vec<Identifier>,
        after: Vec<Identifier>,
        /// §18.5.10: each operand of `before` / `after` as written, a
        /// member or element path (`a.b.c`, `arr[i].f`), parallel to
        /// `before` / `after` (which keep the root identifier).
        #[cfg_attr(feature = "serde", serde(default))]
        before_paths: Vec<Expression>,
        #[cfg_attr(feature = "serde", serde(default))]
        after_paths: Vec<Expression>,
        span: Span,
    },
    Soft(Box<ConstraintItem>),
    /// LRM §18.5.14.2 `disable soft <variable>;` — discards every
    /// lower-priority soft constraint that references the named random
    /// variable. `expr` is the variable as written (a hierarchical
    /// identifier, possibly with selects); it is never evaluated.
    DisableSoft {
        expr: Expression,
        span: Span,
    },
    Block(Vec<ConstraintItem>),
    /// LRM §18.5.5 `unique {expr_list}` where the list could not be fully
    /// desugared to pairwise `!=` at parse time — i.e. a single expression
    /// naming a whole array, whose element count is only known at solve
    /// time (`unique {gpr}` over `rand reg_t gpr[4]`). Multi-expression
    /// lists are still desugared by the parser and never reach this variant.
    Unique {
        exprs: Vec<Expression>,
        span: Span,
    },
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ConstraintRange {
    Value(Expression),
    Range { lo: Expression, hi: Expression },
}

impl ConstraintRange {
    pub fn for_each_expr_mut(&mut self, f: &mut dyn FnMut(&mut Expression)) {
        match self {
            ConstraintRange::Value(e) => f(e),
            ConstraintRange::Range { lo, hi } => {
                f(lo);
                f(hi);
            }
        }
    }
}

/// LRM §18.5.4 weight specifier in `dist { item := w, item :/ w }`.
/// `Each` (`:=`) — the weight applies independently to every value in the
/// range (so a range expands to N items each with weight w).
/// `Total` (`:/`) — the weight is split evenly across the values in the
/// range (so each individual value gets w/N).
/// Stored as a parallel `Vec<DistWeight>` on the `Inside { is_dist: true }`
/// variant, indexed parallel to `range: Vec<ConstraintRange>`. `None` means
/// "no explicit weight" (the LRM default of `:= 1`).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum DistWeight {
    Each(Expression),
    Total(Expression),
    /// §18.5.3: `default :/ w`, the weight of every value of the
    /// expression's self-determined type that no other item lists. Its
    /// `range` entry is `[$:$]`, the whole domain; the values of the other
    /// items are taken out of it where the weight is applied.
    Default(Expression),
}

/// Qualifiers for class properties and methods.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ClassQualifier {
    Static,
    Protected,
    Local,
    Rand,
    Randc,
    Virtual,
    Pure,
    Extern,
    Const,
}

/// IEEE 1800-2023 §8.20.5: colon-prefixed method specifier on
/// `function` / `task`. Five valid variants (up to one `:final` plus one of
/// `:extends` / `:initial`):
/// - `:final`            — locks the method against further override.
/// - `:extends`          — explicit override marker (must be overriding).
/// - `:initial`          — explicit non-override marker (must not be overriding).
/// - `:final :extends`   — overrides a virtual method and locks against further override.
/// - `:final :initial`   — initial virtual method locked against any override.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum MethodSpecifier {
    Final,
    Extends,
    Initial,
    FinalExtends,
    FinalInitial,
}

impl MethodSpecifier {
    pub fn is_final(self) -> bool {
        matches!(self, Self::Final | Self::FinalExtends | Self::FinalInitial)
    }

    pub fn is_extends(self) -> bool {
        matches!(self, Self::Extends | Self::FinalExtends)
    }

    pub fn is_initial(self) -> bool {
        matches!(self, Self::Initial | Self::FinalInitial)
    }
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum PackageItem {
    Parameter(ParameterDeclaration),
    Typedef(Box<TypedefDeclaration>),
    Function(Box<FunctionDeclaration>),
    Task(Box<TaskDeclaration>),
    Import(ImportDeclaration),
    DPIImport(Box<DPIImport>),
    DPIExport(Box<DPIExport>),
    Data(DataDeclaration),
    Class(Box<ClassDeclaration>),
    Checker(Box<CheckerDeclaration>),
    Let(Box<LetDeclaration>),
    Nettype(Box<NettypeDeclaration>),
    /// §26.2: package_item includes concurrent_assertion_item_declaration,
    /// so a package may declare named properties/sequences (hoisted into
    /// importing modules like package subroutines are).
    Property(Box<PropertyDeclaration>),
    Sequence(Box<SequenceDeclaration>),
    /// Placeholder for package items that the parser consumed but does not
    /// model (e.g. non-DPI `export pkg::*;` re-exports). Lets
    /// `parse_package_declaration`'s item loop consume them without falling
    /// through to its `else { self.bump(); }` recovery, which would otherwise
    /// eat the `endpackage` keyword and corrupt parsing.
    Null,
    /// §26.6 `export P::*;` / `export P::sym;` / `export *::*;` — reuses the
    /// import-declaration shape (package `*` spells the export-everything
    /// form). Appended last for bincode index stability.
    Export(ImportDeclaration),
    /// `timeunit`/`timeprecision` inside a package (LRM §3.14.2.2): the
    /// package's own time unit, overriding the file's `timescale for the
    /// delays in its classes, tasks and functions. Appended last for bincode
    /// index stability.
    TimeunitsDecl(crate::ast::decl::TimeunitsDeclaration),
    /// §19.3 a covergroup declared in a package, or at file scope (then
    /// carried as `Description::PackageItem`). Appended last for bincode
    /// index stability.
    Covergroup(Box<CovergroupDeclaration>),
    /// IEEE 1800 §6.7: a net declaration at compilation-unit ($unit) / file
    /// scope, e.g. `wire x2[2];`. Distinct from `Data` (a variable): a net's
    /// name must enter the same hoisted symbol table so in-module references
    /// resolve, but it is a net, not a variable. Appended last for bincode
    /// index stability.
    Net(NetDeclaration),
}
