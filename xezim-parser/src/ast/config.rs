//! IEEE 1800-2023 §33.4 configurations (`config … endconfig`).

use super::decl::{ParamConnection, ParameterDeclaration};
use super::{Identifier, Span};

/// `[library.]cell`.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct CellRef {
    pub library: Option<Identifier>,
    pub cell: Identifier,
}

/// What a rule selects (§33.4.1.2 - §33.4.1.4).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ConfigSelector {
    Default,
    /// `instance top.a.b`: the path starts at a design cell.
    Instance(Vec<Identifier>),
    Cell(CellRef),
}

/// `use [lib.]cell [#(...)] [:config]` (§33.4.1.6, §33.4.3).
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct UseClause {
    pub cell: Option<CellRef>,
    pub params: Vec<ParamConnection>,
    /// The `:config` suffix: `cell` names a configuration (§33.4.2).
    pub config: bool,
}

/// What a rule does once it selects an instance.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ConfigExpansion {
    /// §33.4.1.5 `liblist lib1 lib2 …`.
    Liblist(Vec<Identifier>),
    Use(UseClause),
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ConfigRule {
    pub selector: ConfigSelector,
    pub expansion: ConfigExpansion,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ConfigDeclaration {
    pub name: Identifier,
    /// §33.4.3: `localparam` declarations, set to literal values.
    pub localparams: Vec<ParameterDeclaration>,
    /// §33.4.1.1: the design statement's cells.
    pub design: Vec<CellRef>,
    pub rules: Vec<ConfigRule>,
    pub span: Span,
}
