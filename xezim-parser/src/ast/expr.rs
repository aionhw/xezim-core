//! SystemVerilog expressions (IEEE 1800-2017 §A.8)

use super::{Identifier, Span};
use super::cache::{LiteralCache, NameCache, SignalCache, WidthCache};

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Expression {
    pub kind: ExprKind,
    pub span: Span,
    /// The self-determined width the simulator inferred for this node, when
    /// that width is a static property of the node (signal widths, packed
    /// layouts, literals, compositions of those). Filled lazily by
    /// `infer_width`; never filled for shapes whose width depends on runtime
    /// state (a local's current value, an evaluated fallback).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub cached_width: WidthCache,
}

impl Expression {
    pub fn new(kind: ExprKind, span: Span) -> Self {
        Self {
            kind,
            span,
            cached_width: crate::ast::cache::WidthCache::new(None),
        }
    }

    /// The pattern of a typed assignment pattern `T'{...}`, else `self`. Only
    /// where the context type is unpacked: `T` is then equivalent to it
    /// (§6.22.2) and the items place by the context type.
    pub fn peel_typed_pattern(&self) -> &Expression {
        match &self.kind {
            ExprKind::TypedPattern { pattern, .. } => pattern,
            _ => self,
        }
    }
}

/// IEEE 1800-2023 §11.4.13: `$__xz_tolerance(A, B, mode)` is one bound of the
/// tolerance range `[A +/- B]` (mode 0 low, 1 high) or `[A +%- B]` (mode 2
/// low, 3 high). The bound depends on the type of `A`, which the parser does
/// not know, so evaluation computes it (`Value::tolerance_bound`).
pub const TOLERANCE_BOUND_FN: &str = "$__xz_tolerance";

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ExprKind {
    Number(Box<NumberLiteral>),
    StringLiteral(String),
    /// A DATA TYPE used as an expression operand — `$bits(logic [7:0])`,
    /// `$size(byte)` (§20.6). Previously parsed and discarded (as `Empty`),
    /// so any ranged type collapsed to width 1.
    TypeLiteral(Box<crate::ast::types::DataType>),
    Ident(Box<HierarchicalIdentifier>),
    Unary {
        op: UnaryOp,
        operand: Box<Expression>,
    },
    Binary {
        op: BinaryOp,
        left: Box<Expression>,
        right: Box<Expression>,
    },
    Conditional {
        condition: Box<Expression>,
        then_expr: Box<Expression>,
        else_expr: Box<Expression>,
    },
    Concatenation(Vec<Expression>),
    /// `{n{expr}}=**` shaped replication payload.
    Replication(Box<ReplicationData>),
    AssignmentPattern(Vec<AssignmentPatternItem>),
    /// `func(args)` call payload.
    Call(Box<CallData>),
    /// `$sys(...)` system call payload.
    SystemCall(Box<SystemCallData>),
    /// `name: expr` named assignment-pattern item payload.
    NamedArg(Box<NamedArgData>),
    /// `expr inside { ranges }` payload.
    Inside(Box<InsideData>),
    /// §12.6 `expr matches pattern` — a boolean conditional-pattern match.
    /// Any `.name` bindings in the pattern are visible in the enclosing `if`'s
    /// then-branch.
    Matches {
        expr: Box<Expression>,
        pattern: Box<crate::ast::stmt::Pattern>,
    },
    /// `expr.member` payload (identifier stored here so the struct nodes stay
    /// small).
    MemberAccess(Box<MemberAccessData>),
    /// §8.25 parameterized-class specialization in a scoped reference, e.g. the
    /// `C#(int,"a")` in `C#(int,"a")::member`. `base` is the (unparameterized)
    /// class reference; `type_args_text` is the canonical raw text of the
    /// `#(...)` parameter list (used to key per-specialization statics under
    /// PURE_SV_LRM). Default mode treats this transparently as `base` — the
    /// simulator's `eval_expr` unwraps it — so behavior is unchanged there.
    Specialization(Box<SpecializationData>),
    Index {
        expr: Box<Expression>,
        index: Box<Expression>,
    },
    RangeSelect(Box<RangeSelectData>),
    Range(Box<Expression>, Box<Expression>),
    Paren(Box<Expression>),
    Dollar,
    Null,
    This,
    Empty,
    /// Array method with `with` clause: `expr.method with (filter)`
    WithClause {
        expr: Box<Expression>,
        filter: Box<Expression>,
    },
    /// `<call> with { constraints }` — randomize (incl. `std::randomize`) with
    /// an inline constraint block. `call` is the underlying randomize call.
    RandomizeWith(Box<RandomizeWithData>),
    /// Assignment as an expression: `(a = b)` or `(a += 1)`. Returns the
    /// assigned value (after any compound-op evaluation).
    AssignExpr {
        lvalue: Box<Expression>,
        rvalue: Box<Expression>,
    },
    /// Streaming concat: `{<<slice {exprs}}` (left_to_right=true) or `{>>slice {...}}`.
    /// slice_size is None when no slice expression was given (defaults to 1).
    StreamOp(Box<StreamOpData>),
    /// Tagged union constructor: `tagged Name` or `tagged Name (expr)`.
    Tagged(Box<TaggedData>),
    /// §16.5 / §9.4.2: a property sampled on the union of its clocking
    /// event terms. Each term keeps its own edge and optional iff guard.
    SvaClocked(Box<SvaClockedData>),
    /// LRM §8.8: the shallow-copy constructor `new <handle>` (parentheseless
    /// `new <expr>` where `<expr>` is an object handle, footnote 23) — a
    /// shallow copy, NOT a constructor call. `new(args)` stays an ordinary
    /// `Call`. APPENDED LAST so older cached ASTs keep their bincode
    /// variant indices (format version bumped regardless).
    ShallowCopy {
        source: Box<Expression>,
    },
    /// §10.9: a typed assignment pattern `T'{...}`, the value a variable of
    /// type `ty` initialized with `pattern` (an `AssignmentPattern`) holds.
    TypedPattern {
        ty: Box<crate::ast::types::DataType>,
        pattern: Box<Expression>,
    },
}

/// Payload of `ExprKind::Replication` (`{n{expr...}}`).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ReplicationData {
    pub count: Box<Expression>,
    pub exprs: Vec<Expression>,
}

/// Payload of `ExprKind::Call` (`func(args)`).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct CallData {
    pub func: Box<Expression>,
    pub args: Vec<Expression>,
}

/// Payload of `ExprKind::SystemCall` (`$sys(...)`).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct SystemCallData {
    pub name: String,
    pub args: Vec<Expression>,
}

/// Payload of `ExprKind::NamedArg` (`name: expr` named assignment item).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct NamedArgData {
    pub name: Identifier,
    pub expr: Option<Box<Expression>>,
}

/// Payload of `ExprKind::Inside` (`expr inside { ranges }`).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct InsideData {
    pub expr: Box<Expression>,
    pub ranges: Vec<Expression>,
}

/// Payload of `ExprKind::MemberAccess` (`expr.member`).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct MemberAccessData {
    /// §8.23: this access uses scope resolution instead of a dot.
    #[cfg_attr(feature = "serde", serde(default))]
    pub scoped: bool,
    pub expr: Box<Expression>,
    pub member: Identifier,
}

/// Payload of `ExprKind::Specialization` (`C#(..)::member`).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct SpecializationData {
    pub base: Box<Expression>,
    pub type_args_text: String,
}

/// Payload of `ExprKind::RangeSelect` (`base[left:right]`).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct RangeSelectData {
    pub expr: Box<Expression>,
    pub kind: RangeKind,
    pub left: Box<Expression>,
    pub right: Box<Expression>,
}

/// Payload of `ExprKind::RandomizeWith` (`<call> with {constraints}`).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct RandomizeWithData {
    pub call: Box<Expression>,
    pub constraints: Vec<super::decl::ConstraintItem>,
}

/// Payload of `ExprKind::StreamOp` (`{<<slice {...}}` / `{>>slice {...}}`).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct StreamOpData {
    pub left_to_right: bool,
    pub slice_size: Option<Box<Expression>>,
    pub exprs: Vec<Expression>,
}

/// Payload of `ExprKind::Tagged` (`tagged Name (expr)`).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct TaggedData {
    pub tag: Identifier,
    pub inner: Option<Box<Expression>>,
}

/// Payload of `ExprKind::SvaClocked` (clocking-event property union).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct SvaClockedData {
    pub events: Vec<super::stmt::EventExpr>,
    pub body: Box<Expression>,
}

/// The key of a bare `name: expr` assignment pattern item (§10.9.1, §10.9.2).
///
/// `ident` always preserves the original bare spelling for structure member
/// matching (which takes precedence over type keys in §10.9.2). `type_key`
/// records a lexically resolved typedef name (such as `"p::PT"` from package
/// scoping or `"g[1].gw_t"` from generate-block renaming) when the key is used
/// as a type key instead.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct PatternNamedKey {
    pub ident: Identifier,
    #[cfg_attr(feature = "serde", serde(default))]
    pub type_key: Option<Box<str>>,
    #[cfg_attr(feature = "serde", serde(skip))]
    pub bound: super::binding::Bound,
}

impl PatternNamedKey {
    pub fn new(ident: Identifier) -> Self {
        Self {
            ident,
            type_key: None,
            bound: Default::default(),
        }
    }

    pub fn type_key_name(&self) -> &str {
        self.type_key.as_deref().unwrap_or(&self.ident.name)
    }
}

impl From<Identifier> for PatternNamedKey {
    fn from(ident: Identifier) -> Self {
        Self::new(ident)
    }
}

impl std::ops::Deref for PatternNamedKey {
    type Target = Identifier;
    fn deref(&self) -> &Self::Target {
        &self.ident
    }
}

impl std::ops::DerefMut for PatternNamedKey {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.ident
    }
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum AssignmentPatternItem {
    /// Ordered: `'{expr, expr}`
    Ordered(Expression),
    /// Named: `'{name: expr, name: expr}`
    Named(PatternNamedKey, Expression),
    /// Typed: `'{type: expr}`
    Typed(super::types::DataType, Expression),
    /// Default: `'{default: expr}`
    Default(Expression),
    /// Indexed/keyed: `'{<expr>: <expr>, ...}` — used for associative
    /// arrays and dictionary-style aggregates (IEEE 1800-2023 §10.10).
    Keyed(Expression, Expression),
}

impl AssignmentPatternItem {
    pub fn expr(&self) -> &Expression {
        match self {
            Self::Ordered(e) => e,
            Self::Named(_, e) => e,
            Self::Typed(_, e) => e,
            Self::Default(e) => e,
            Self::Keyed(_, e) => e,
        }
    }
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum NumberLiteral {
    Integer {
        size: Option<u32>,
        signed: bool,
        base: NumberBase,
        value: String,
        #[cfg_attr(feature = "serde", serde(skip))]
        cached_val: LiteralCache,
    },
    Real(f64),
    UnbasedUnsized(char),
    /// Time literal `<number><unit>` (`10ns`, `5ps`, …), value stored in
    /// ABSOLUTE SECONDS (LRM §22.7). Kept distinct from `Real` so the simulator
    /// can convert it against the global tick precision, while a *bare* delay
    /// `#5` (no unit) is scaled by its module's timeunit instead. Conflating the
    /// two (the old `Real(ns)` form) broke relative timing in sub-ns timescales.
    Time(f64),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum NumberBase {
    Decimal,
    Binary,
    Octal,
    Hex,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum RangeKind {
    Constant,
    IndexedUp,
    IndexedDown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum UnaryOp {
    Plus,
    Minus,
    LogNot,
    BitNot,
    BitAnd,
    BitNand,
    BitOr,
    BitNor,
    BitXor,
    BitXnor,
    PreIncr,
    PreDecr,
    PostIncr,
    PostDecr,
    HashHash,
    /// LRM §16.12.6 — `s_eventually <expr>` (strong eventually).
    /// `s_always <expr>` and friends use the same Unary encoding.
    SEventually,
    SAlways,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Power,
    Eq,
    Neq,
    CaseEq,
    CaseNeq,
    WildcardEq,
    WildcardNeq,
    LogAnd,
    LogOr,
    LogImplies,
    LogEquiv,
    Lt,
    Leq,
    Gt,
    Geq,
    BitAnd,
    BitOr,
    BitXor,
    BitXnor,
    ShiftLeft,
    ShiftRight,
    ArithShiftLeft,
    ArithShiftRight,
    Assign,
    OrMinusArrow,
    OrFatArrow,
    HashHash,
    Iff,
    /// LRM §16.9 sequence operators. `Throughout` (`expr throughout seq`),
    /// `Within` (`seq1 within seq2`), `Intersect`, `SeqAnd`/`SeqOr`
    /// (sequence `and`/`or`), `Until`/`SUntil` (`until`/`s_until`).
    Throughout,
    Within,
    Intersect,
    SeqAnd,
    SeqOr,
    Until,
    SUntil,
    /// Property/sequence keyword `and` (§16.9.5 / §16.12.3). Distinct from
    /// `SeqAnd`, which the parser uses for cycle-delay CONCATENATION
    /// (`a ##1 b`).
    SvaAnd,
    /// `disable iff (guard) property`: `left` is the guard, `right` the
    /// property (§16.12).
    SvaDisableIff,
    /// §12.6.2 / §12.6.3: `cond_predicate` sequential-conjunction operator
    /// `&&&` joining pattern-matching / Boolean filter clauses in `if` and
    /// conditional (`?:`) predicates.
    CondAnd,
}

/// `HierarchicalIdentifier::root` of a §18.7.1 `local::name` reference.
pub const LOCAL_SCOPE_ROOT: &str = "local";

/// Root qualifier of a hierarchical identifier (`$root`, `$unit`, `local::`).
///
/// Stored as a 1-byte enum so `Option<HierRoot>` packs beside `Bound` inside
/// `HierarchicalIdentifier` instead of adding a 24-byte `Option<String>` to
/// every `Expression` in the AST (aionhw/xezim#721).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HierRoot {
    Root,
    Unit,
    Local,
}

impl HierRoot {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Root => "$root",
            Self::Unit => "$unit",
            Self::Local => LOCAL_SCOPE_ROOT,
        }
    }
}

impl std::ops::Deref for HierRoot {
    type Target = str;

    fn deref(&self) -> &Self::Target {
        self.as_str()
    }
}

impl AsRef<str> for HierRoot {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl std::fmt::Display for HierRoot {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

#[cfg(feature = "serde")]
impl serde::Serialize for HierRoot {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}

#[cfg(feature = "serde")]
impl<'de> serde::Deserialize<'de> for HierRoot {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct HierRootVisitor;

        impl serde::de::Visitor<'_> for HierRootVisitor {
            type Value = HierRoot;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("\"$root\", \"$unit\", or \"local\"")
            }

            fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Self::Value, E> {
                match v {
                    "$root" => Ok(HierRoot::Root),
                    "$unit" => Ok(HierRoot::Unit),
                    LOCAL_SCOPE_ROOT => Ok(HierRoot::Local),
                    other => Err(E::invalid_value(serde::de::Unexpected::Str(other), &self)),
                }
            }
        }

        deserializer.deserialize_str(HierRootVisitor)
    }
}

#[derive(Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct HierarchicalIdentifier {
    pub root: Option<HierRoot>,
    pub path: Vec<HierPathSegment>,
    pub span: Span,
    /// §11.13: this identifier is a FREE reference in a design-element (module
    /// / interface / program / package) `let` body: it must bind in the let's
    /// declaring scope (the containing design scope), not at a call site.
    /// Internal marker set while parsing a design-scope let declaration;
    /// the binder and both runtimes (interpreter + bytecode JIT) route such a
    /// bare read to the module/package scope, ignoring caller-block locals.
    #[cfg_attr(feature = "serde", serde(default))]
    pub module_scoped: bool,
    /// Cached signal ID for fast lookup during simulation (set on first access).
    #[cfg_attr(feature = "serde", serde(skip))]
    pub cached_signal_id: SignalCache,
    /// Cached resolved hierarchical name (set on first call to
    /// `resolve_hier_name`). Bypasses all path-joining, prefix-stripping and
    /// suffix-scanning on repeat calls — the dominant cost for tight
    /// memory-init loops and `arr[i]` accesses in hot paths.
    #[cfg_attr(feature = "serde", serde(skip))]
    pub cached_resolved_name: NameCache,
    /// §23.9: the binding of the head segment, decided per definition before
    /// expansion.
    #[cfg_attr(feature = "serde", serde(skip))]
    pub bound: super::binding::Bound,
}

impl std::fmt::Debug for HierarchicalIdentifier {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("HierarchicalIdentifier")
            .field("root", &self.root)
            .field("path", &self.path)
            .field("span", &self.span)
            .finish()
    }
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct HierPathSegment {
    pub name: Identifier,
    pub selects: Vec<Expression>,
    /// §8.23/§26.3: this segment was joined to the previous one by the
    /// scope-resolution operator (`C::seqs`), not `.` (`C.seqs`); see
    /// `ExprKind::MemberAccess::scoped`.
    #[cfg_attr(feature = "serde", serde(default))]
    pub scoped: bool,
}
