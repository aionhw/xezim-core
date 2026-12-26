//! SystemVerilog statements (IEEE 1800-2017 §A.6)

use super::expr::{
    ExprKind, Expression, HierPathSegment, HierarchicalIdentifier, NumberBase, NumberLiteral,
};
use super::shared_vec::SharedVec;
use super::types::{DataType, Lifetime, UnpackedDimension};
use super::{Identifier, Span};

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Statement {
    pub kind: StatementKind,
    pub span: Span,
}

impl Statement {
    pub fn new(kind: StatementKind, span: Span) -> Self {
        Self { kind, span }
    }
}

/// §9.6.2: the name a `disable` target is matched by at run time: the key
/// elaboration wrote for a task, else the last segment (a block's label or a
/// task's name).
pub fn disable_name(target: &HierarchicalIdentifier) -> &str {
    target.path.last().map_or("", |s| s.name.name.as_str())
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum StatementKind {
    Null,
    /// INTERNAL (not parsed): marks the end of an inlined blocking task/method
    /// body in a process statement stream. When the simulator inlines a
    /// blocking call so its waits can suspend the process, it appends this
    /// sentinel; executing it pops + replays the call's deferred cleanup
    /// (frame/context unwind, output copy-back). See `task_cleanup`.
    ScopePop,
    /// INTERNAL (not parsed): for-loop step barrier. IEEE 1800-2017 §12.7.2 —
    /// `continue` skips the rest of the loop body but the `for` STEP still
    /// runs. The suspend-aware path lowers `for` to `while (cond) { body;
    /// step; }`, so a `continue` in a body that also suspends skipped the step
    /// too and the index never advanced — the loop spun forever. This sentinel
    /// sits between body and step: executing it consumes a pending `continue`
    /// so the step runs, while leaving `break`/`return` set so they still exit.
    LoopStep,
    /// IEEE 1800-2017 §9.6.3: `disable fork` aborts all currently
    /// active child processes of the enclosing scope's most-recent
    /// fork that haven't yet completed.
    DisableFork,
    Expr(Expression),
    BlockingAssign {
        lvalue: Expression,
        rvalue: Expression,
    },
    NonblockingAssign {
        lvalue: Expression,
        // Keep absent timing from reserving an expression in every statement.
        delay: Option<Box<Expression>>,
        rvalue: Expression,
    },
    If {
        unique_priority: Option<UniquePriority>,
        condition: Expression,
        then_stmt: Box<Statement>,
        else_stmt: Option<Box<Statement>>,
    },
    Case {
        unique_priority: Option<UniquePriority>,
        kind: CaseKind,
        expr: Expression,
        items: Vec<CaseItem>,
    },
    For {
        init: Vec<ForInit>,
        condition: Option<Expression>,
        step: Vec<Expression>,
        body: Box<Statement>,
    },
    Foreach {
        array: Expression,
        vars: Vec<Option<Identifier>>,
        body: Box<Statement>,
    },
    /// INTERNAL (not parsed): continuation sentinel for a `foreach` whose
    /// body can block (suspend). Boxed so this runtime-only continuation never
    /// inflates parsed or elaborated `Statement` nodes (aionhw/xezim#721).
    ForeachTail(Box<ForeachTailData>),
    While {
        condition: Expression,
        body: Box<Statement>,
    },
    DoWhile {
        body: Box<Statement>,
        condition: Expression,
    },
    Repeat {
        count: Expression,
        body: Box<Statement>,
    },
    Forever {
        body: Box<Statement>,
    },
    /// INTERNAL (not parsed): continuation sentinel for a `forever` whose
    /// body can block (suspend). Like `ForeachTail`, it distinguishes
    /// FIRST entry (the `Forever` arm, which runs the body's first
    /// iteration without gating) from RE-ENTRY after a suspension, so a
    /// `break`/`continue`/`return` raised inside the body is honored on
    /// resume (IEEE 1800-2023 §9.3.3) instead of being silently dropped
    /// while the loop re-arms. Carries only the body; the statements after
    /// the loop live in the surrounding flattened stream.
    ForeverTail {
        body: Box<Statement>,
    },
    SeqBlock {
        name: Option<Identifier>,
        stmts: SharedVec<Statement>,
    },
    ParBlock {
        name: Option<Identifier>,
        join_type: JoinType,
        stmts: SharedVec<Statement>,
    },
    TimingControl {
        control: TimingControl,
        stmt: Box<Statement>,
    },
    /// `-> target` / `->> target`. `name` is the legacy flattened dotted
    /// string (kept for the simple module-scope paths); `target` carries the
    /// full parsed expression so receivers with runtime selects
    /// (`-> m_events[obj].all_dropped`, §15.5) can be evaluated at fire time
    /// — the string form cannot express them.
    EventTrigger {
        nonblocking: bool,
        name: Identifier,
        target: Option<Box<Expression>>,
        span: Span,
    },
    Wait {
        condition: Expression,
        stmt: Box<Statement>,
    },
    WaitFork,
    /// §9.6.2: the task or block, as written.
    Disable(HierarchicalIdentifier),
    Return(Option<Expression>),
    Break,
    Continue,
    Assertion(AssertionStatement),
    ProceduralContinuous(ProceduralContinuous),
    VarDecl {
        data_type: DataType,
        lifetime: Option<Lifetime>,
        declarators: Vec<VarDeclarator>,
    },
    /// §18.16 `randcase` (and the alternatives of a §18.17 `randsequence`
    /// production): ONE branch is chosen at RUNTIME with probability
    /// weight_i / sum(weights). Both used to be lowered at parse time to the
    /// first non-zero-weight branch — i.e. not random at all.
    RandCase {
        items: Vec<(Expression, Statement)>,
    },
    /// Block-local `typedef ...;` (§6.18). Registered when the enclosing
    /// process first executes it, so later VarDecls in the block resolve
    /// the name. Was parsed and DISCARDED before, which broke member access
    /// on locals of block-local packed-struct typedefs.
    Typedef(Box<crate::ast::decl::TypedefDeclaration>),
    Coverpoint {
        name: Option<Identifier>,
        expr: Expression,
        span: Span,
    },
    Cross {
        name: Option<Identifier>,
        items: Vec<Expression>,
        span: Span,
    },
    /// Randsequence action-block boundary. Catches an `RsReturn` raised
    /// inside `body` so it exits only this production, not the whole
    /// sequence or the enclosing subroutine.
    RsAction {
        body: Box<Statement>,
    },
    /// Randsequence `return` — terminates the current production's action
    /// block. Caught by the enclosing `RsAction`.
    RsReturn,
    /// §15.5.3 `wait_order (a, b, c) pass_stmt else fail_stmt`. Appended LAST
    /// so older cached ASTs (which never contain it) keep their bincode
    /// variant indices. `armed`/`idx` are runtime continuation state: the
    /// executor re-pushes the statement with `armed = true` after parking on
    /// the remaining events, and `idx` is the next event expected to fire.
    WaitOrder {
        /// Each a hierarchical identifier, spelled by `wait_order_name`.
        events: Vec<Identifier>,
        pass: Option<Box<Statement>>,
        fail: Option<Box<Statement>>,
        #[cfg_attr(feature = "serde", serde(default))]
        armed: bool,
        #[cfg_attr(feature = "serde", serde(default))]
        idx: u32,
        span: Span,
    },
    /// §6.20: block-scope `parameter` / `localparam` declaration. Appended
    /// LAST so existing bincode variant discriminants stay stable.
    ParamDecl {
        is_local: bool,
        data_type: DataType,
        declarators: Vec<VarDeclarator>,
    },
    /// §26.3: a block-level `import pkg::item;` / `import pkg::*;` (a block
    /// item declaration, §9.3.4). It only makes names visible in the block,
    /// for the binder and the package-scope pass; it does nothing when run.
    /// Appended LAST so existing bincode variant discriminants stay stable.
    Import(Box<crate::ast::decl::ImportDeclaration>),
}

/// §15.5.4: the hierarchical identifier `expr` as one event name of a
/// `StatementKind::WaitOrder`: `ev` as itself, `u[1].ev` with its parts
/// marked, so that an escaped name is not split. None when `expr` is no
/// hierarchical identifier with literal selects.
pub fn wait_order_name(expr: &Expression) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(h) => {
            let mut name = String::new();
            for (i, seg) in h.path.iter().enumerate() {
                if i > 0 {
                    name.push(if seg.scoped { '\u{2}' } else { '\u{1}' });
                }
                name.push_str(&seg.name.name);
                for select in &seg.selects {
                    name.push_str(&format!("\u{3}{}", literal_index(select)?));
                }
            }
            h.root.is_none().then_some(name)
        }
        ExprKind::MemberAccess(access) => {
            let sep = if access.scoped { '\u{2}' } else { '\u{1}' };
            Some(format!("{}{sep}{}", wait_order_name(&access.expr)?, access.member.name))
        }
        ExprKind::Index { expr, index } => {
            Some(format!("{}\u{3}{}", wait_order_name(expr)?, literal_index(index)?))
        }
        _ => None,
    }
}

fn literal_index(expr: &Expression) -> Option<i64> {
    match &expr.kind {
        ExprKind::Paren(inner) => literal_index(inner),
        ExprKind::Number(n) => match &**n {
            NumberLiteral::Integer { base: NumberBase::Decimal, value, .. } => {
                value.replace('_', "").parse().ok()
            }
            _ => None,
        },
        _ => None,
    }
}

/// The hierarchical identifier an event name of a `StatementKind::WaitOrder`
/// spells (`wait_order_name`).
pub fn wait_order_event(event: &Identifier) -> Expression {
    let span = event.span;
    let mut path = Vec::new();
    let mut scoped = false;
    for part in event.name.split_inclusive(['\u{1}', '\u{2}']) {
        let mut words = part.trim_end_matches(['\u{1}', '\u{2}']).split('\u{3}');
        let name = Identifier { name: words.next().unwrap_or_default().to_string(), span };
        let index = |value: &str| {
            let literal = NumberLiteral::Integer {
                size: None,
                signed: true,
                base: NumberBase::Decimal,
                value: value.to_string(),
                cached_val: super::cache::LiteralCache::new(None),
            };
            Expression::new(ExprKind::Number(Box::new(literal)), span)
        };
        path.push(HierPathSegment { name, selects: words.map(index).collect(), scoped });
        scoped = part.ends_with('\u{2}');
    }
    let path = HierarchicalIdentifier {
        root: None,
        path,
        span,
        module_scoped: false,
        cached_signal_id: super::cache::SignalCache::new(None),
        cached_resolved_name: super::cache::NameCache::new(),
        bound: super::binding::Bound::UNSET,
    };
    Expression::new(ExprKind::Ident(Box::new(path)), span)
}

/// Runtime continuation payload for [`StatementKind::ForeachTail`].
/// Mirrors how `while`/`for` re-append themselves so a process blocked at a
/// timing control inside a `foreach` resumes at the next iteration (§9.4.3).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ForeachTailData {
    pub loop_var: Option<String>,
    pub var_scope: Option<String>,
    pub body: Box<Statement>,
    pub keys: Vec<String>,
    pub is_str: bool,
    pub idx: usize,
    pub fe_auto_len: usize,
    /// When set, `idx` is bounds-checked against the live queue/dynamic-array
    /// size on every iteration resume rather than the frozen `keys.len()`.
    pub live_size_name: Option<String>,
    /// `(key_width, key_signed)` for associative-array index types.
    #[cfg_attr(feature = "serde", serde(default))]
    pub key_type: (u32, bool),
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct VarDeclarator {
    pub name: Identifier,
    pub dimensions: Vec<UnpackedDimension>,
    pub init: Option<Box<Expression>>,
    /// The declaration's own id in its definition's tree (`Bound::decl`);
    /// `UNSET` when not bound. Written by the lexical binder (§23.9).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub decl: super::binding::Bound,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum UniquePriority {
    Unique,
    Unique0,
    Priority,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum CaseKind {
    Case,
    Casex,
    Casez,
    CaseInside,
}

/// IEEE 1800-2017 §12.6 pattern (for `case … matches` / `if … matches`).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum Pattern {
    /// `.*` — matches anything, binds nothing.
    Wildcard,
    /// `.name` — matches anything and binds the subject to `name`.
    Binding(crate::ast::Identifier),
    /// `tagged Tag [sub_pattern]` — matches a tagged-union member (§7.3.2).
    Tagged {
        tag: crate::ast::Identifier,
        inner: Option<Box<Pattern>>,
    },
    /// A constant expression the subject must equal.
    Expr(Expression),
    /// `'{ [name:] pat, … }` — structure pattern.
    Struct(Vec<(Option<crate::ast::Identifier>, Pattern)>),
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct CaseItem {
    pub patterns: Vec<Expression>,
    pub is_default: bool,
    pub stmt: Statement,
    pub span: Span,
    /// §12.6: the item's pattern in a `case (…) matches` statement. `None` for
    /// an ordinary case item (which uses `patterns` instead).
    #[cfg_attr(feature = "serde", serde(default))]
    pub pattern: Option<Box<Pattern>>,
    /// §12.6: the item's optional `&&& <guard>` expression.
    #[cfg_attr(feature = "serde", serde(default))]
    pub guard: Option<Box<Expression>>,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ForInit {
    VarDecl {
        data_type: DataType,
        name: Identifier,
        init: Expression,
    },
    Assign {
        lvalue: Expression,
        rvalue: Expression,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum JoinType {
    Join,
    JoinAny,
    JoinNone,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum TimingControl {
    Delay(Expression),
    Event(EventControl),
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum EventControl {
    Star,
    ParenStar,
    Identifier(Identifier),
    HierIdentifier(Expression),
    EventExpr(Vec<EventExpr>),
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct EventExpr {
    pub edge: Option<Edge>,
    pub expr: Expression,
    pub iff: Option<Expression>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum Edge {
    Posedge,
    Negedge,
    Edge,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct AssertionStatement {
    pub kind: AssertionKind,
    pub expr: Expression,
    pub action: Option<Box<Statement>>,
    pub else_action: Option<Box<Statement>>,
    /// `assert property (…)` / `assume property (…)` / `cover property (…)`.
    /// LRM §16.5: concurrent assertions evaluate in the observed region
    /// at the property's clocking event, not immediately at the statement
    /// site. Today's runtime distinguishes them by deferring evaluation —
    /// the inline predicate (`expr`) is queued into `pending_observed`
    /// instead of evaluated in place. Captured by the parser (the
    /// `property` keyword previously parsed via `is_property` was
    /// discarded; this field surfaces it for the executor).
    #[cfg_attr(feature = "serde", serde(default))]
    pub is_property: bool,
    /// §16.14.3 `cover sequence (...)`: every match of the sequence counts,
    /// not only the first of each attempt.
    #[cfg_attr(feature = "serde", serde(default))]
    pub is_sequence: bool,
    /// §16.4 deferred immediate assertion: `assert #0` / `assert final`.
    #[cfg_attr(feature = "serde", serde(default))]
    pub deferred: Option<DeferredAssertion>,
    /// Label of a module-level assertion item (`ap: assert property ...`):
    /// the assertion is a scope of that name (§16.2, §21.2.1.7 `%m`). A
    /// labelled procedural assertion is wrapped in a named block instead.
    #[cfg_attr(feature = "serde", serde(default))]
    pub label: Option<Identifier>,
    /// §16.14.6: a concurrent assertion written as a statement in procedural
    /// code (not a module item). Its attempts start only when the procedure
    /// reaches the statement, and an `always` procedure's event control can
    /// supply its clock.
    #[cfg_attr(feature = "serde", serde(default))]
    pub procedural: bool,
    /// §16.14.6: the clock a procedural concurrent assertion infers from
    /// its `always` procedure's event control, used when the property has
    /// no clock of its own. Box this rare payload so an absent clock does
    /// not enlarge every statement in a procedural body.
    #[cfg_attr(feature = "serde", serde(default))]
    pub inferred_clock: Option<Box<EventExpr>>,
    pub span: Span,
}

/// §16.4: when a deferred immediate assertion's report matures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum DeferredAssertion {
    /// `#0`: the Observed region.
    Observed,
    /// `final`: the Postponed region.
    Final,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum AssertionKind {
    Assert,
    Assume,
    Cover,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ProceduralContinuous {
    Assign {
        lvalue: Expression,
        rvalue: Expression,
    },
    Deassign(Expression),
    Force {
        lvalue: Expression,
        rvalue: Expression,
    },
    Release(Expression),
}

#[cfg(test)]
mod shared_block_tests {
    use super::*;
    use std::sync::Arc;

    fn block(parallel: bool) -> Statement {
        let stmts = vec![Statement::new(StatementKind::Null, Span::dummy())].into();
        let kind = if parallel {
            StatementKind::ParBlock {
                name: None,
                join_type: JoinType::Join,
                stmts,
            }
        } else {
            StatementKind::SeqBlock { name: None, stmts }
        };
        Statement::new(kind, Span::dummy())
    }

    fn body(statement: &Statement) -> &SharedVec<Statement> {
        match &statement.kind {
            StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => stmts,
            _ => panic!("block expected"),
        }
    }

    fn body_mut(statement: &mut Statement) -> &mut SharedVec<Statement> {
        match &mut statement.kind {
            StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => stmts,
            _ => panic!("block expected"),
        }
    }

    /// §9.3: a process snapshot shares unchanged syntax; rewriting one
    /// sequential or parallel sibling cannot mutate another process.
    #[test]
    fn block_clones_share_until_a_sibling_is_rewritten() {
        for parallel in [false, true] {
            let original = block(parallel);
            let mut sibling = original.clone();
            assert!(Arc::ptr_eq(
                body(&original).as_arc(),
                body(&sibling).as_arc()
            ));
            body_mut(&mut sibling)[0].kind = StatementKind::Break;
            assert!(!Arc::ptr_eq(
                body(&original).as_arc(),
                body(&sibling).as_arc()
            ));
            assert!(matches!(body(&original)[0].kind, StatementKind::Null));
            assert!(matches!(body(&sibling)[0].kind, StatementKind::Break));
        }
    }

    /// A mutation inside a nested shared block detaches both affected
    /// levels and leaves every source/sibling body unchanged (§9.3).
    #[test]
    fn nested_block_mutation_keeps_source_snapshots_isolated() {
        let mut original = block(false);
        body_mut(&mut original)[0] = block(true);
        let mut changed = original.clone();
        let untouched = original.clone();
        body_mut(&mut body_mut(&mut changed)[0])[0].kind = StatementKind::Continue;
        assert!(matches!(
            body(&body(&original)[0])[0].kind,
            StatementKind::Null
        ));
        assert!(matches!(
            body(&body(&untouched)[0])[0].kind,
            StatementKind::Null
        ));
        assert!(matches!(
            body(&body(&changed)[0])[0].kind,
            StatementKind::Continue
        ));
    }

    #[cfg(feature = "json-cli")]
    #[test]
    fn restored_block_bodies_remain_sequence_shaped_and_isolated() {
        for parallel in [false, true] {
            let original = block(parallel);
            let encoded = serde_json::to_value(&original).unwrap();
            let variant = if parallel { "ParBlock" } else { "SeqBlock" };
            assert!(encoded["kind"][variant]["stmts"].is_array());
            let restored: Statement = serde_json::from_value(encoded).unwrap();
            let mut changed = restored.clone();
            assert!(Arc::ptr_eq(
                body(&restored).as_arc(),
                body(&changed).as_arc()
            ));
            body_mut(&mut changed).push(Statement::new(StatementKind::Break, Span::dummy()));
            assert_eq!(body(&original).len(), 1);
            assert_eq!(body(&restored).len(), 1);
            assert_eq!(body(&changed).len(), 2);
        }
    }
    fn nested_assignment() -> Statement {
        let parsed =
            crate::parse("module top; initial begin fork begin x=1; end join end endmodule");
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let crate::ast::Description::Module(module) = &parsed.source.descriptions[0] else {
            panic!("module expected")
        };
        let crate::ast::decl::ModuleItem::InitialConstruct(initial) = &module.items[0] else {
            panic!("initial expected")
        };
        initial.stmt.clone()
    }

    fn assigned_name(statement: &Statement) -> &Expression {
        match &statement.kind {
            StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
                assigned_name(&stmts[0])
            }
            StatementKind::BlockingAssign { lvalue, .. } => lvalue,
            _ => panic!("assignment expected"),
        }
    }

    fn seed_context_caches(statement: &Statement) {
        let expr = assigned_name(statement);
        expr.cached_width.set(Some(8));
        let super::super::expr::ExprKind::Ident(name) = &expr.kind else {
            panic!("name expected")
        };
        name.cached_signal_id.set(Some(7));
        name.cached_resolved_name.set("original.x".into()).unwrap();
    }

    /// §23.6: private runtime cloning refreshes caches below nested shared
    /// sequential and parallel blocks, rather than aliasing another scope.
    #[test]
    fn fresh_clone_resets_nested_context_caches_without_aliasing_source() {
        let source = nested_assignment();
        seed_context_caches(&source);
        let private = super::super::cache::with_fresh_scope_caches(|| source.clone());
        assert!(!Arc::ptr_eq(
            body(&source).as_arc(),
            body(&private).as_arc()
        ));
        let old = assigned_name(&source);
        let expr = assigned_name(&private);
        assert_eq!(expr.cached_width.get(), None);
        expr.cached_width.set(Some(16));
        assert_eq!(expr.cached_width.get(), Some(16));
        assert_eq!(old.cached_width.get(), Some(8));
        let super::super::expr::ExprKind::Ident(name) = &expr.kind else {
            panic!("name expected")
        };
        let super::super::expr::ExprKind::Ident(old_name) = &old.kind else {
            panic!("name expected")
        };
        assert_eq!(name.cached_signal_id.get(), None);
        assert!(name.cached_resolved_name.get().is_none());
        name.cached_signal_id.set(Some(9));
        name.cached_resolved_name.set("private.x".into()).unwrap();
        assert_eq!(old_name.cached_signal_id.get(), Some(7));
        assert_eq!(
            old_name.cached_resolved_name.get().map(String::as_str),
            Some("original.x")
        );
    }

    #[test]
    fn disabled_clone_disables_nested_context_caches_without_touching_source() {
        let source = nested_assignment();
        seed_context_caches(&source);
        let shared = super::super::cache::without_scope_caches(|| source.clone());
        let expr = assigned_name(&shared);
        expr.cached_width.set(Some(16));
        assert_eq!(expr.cached_width.get(), None);
        assert_eq!(assigned_name(&source).cached_width.get(), Some(8));
        let super::super::expr::ExprKind::Ident(name) = &expr.kind else {
            panic!("name expected")
        };
        name.cached_signal_id.set(Some(9));
        let _ = name.cached_resolved_name.set("ignored.x".into());
        assert_eq!(name.cached_signal_id.get(), None);
        assert!(name.cached_resolved_name.get().is_none());
    }
}
