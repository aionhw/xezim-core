//! Module, interface, program, and package declarations.

use super::decl::*;
use super::expr::Expression;
use super::types::*;
use super::{AttributeInstance, Identifier, Span};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ModuleKind {
    Module,
    Macromodule,
    /// An `interface ... endinterface` declared inside a module (A.1.4
    /// `non_port_module_item ::= interface_declaration`). It is carried as a
    /// `ModuleItem::NestedModule` until the nested-definition pass hoists it
    /// into the definitions map as an interface.
    Interface,
    /// A checker declared at $unit or package scope (§17.2), lowered to a
    /// module definition for instantiation; its variables are checker
    /// variables (§17.7), not module variables.
    Checker,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ModuleDeclaration {
    /// The active `default_nettype (§22.8). `None` forbids implicit nets.
    pub default_net_type: Option<NetType>,
    /// Enclosing module when a nested definition is hoisted (§23.4).
    #[cfg_attr(feature = "serde", serde(default))]
    pub lexical_parent: Option<String>,
    pub attrs: Vec<AttributeInstance>,
    pub kind: ModuleKind,
    pub lifetime: Option<Lifetime>,
    pub name: Identifier,
    pub params: Vec<ParameterDeclaration>,
    pub ports: PortList,
    pub items: Vec<ModuleItem>,
    /// Retargeted `(start, end)` spans of sampled-value calls inside expanded
    /// `let` instances in this design element.
    #[cfg_attr(feature = "serde", serde(default))]
    pub let_sampled_usage_spans: Vec<(u32, u32)>,
    pub endlabel: Option<Identifier>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct InterfaceDeclaration {
    /// The active `default_nettype (§22.8). `None` forbids implicit nets.
    pub default_net_type: Option<NetType>,
    /// Enclosing module when a nested interface declaration is hoisted
    /// (§23.4, A.1.4).
    #[cfg_attr(feature = "serde", serde(default))]
    pub lexical_parent: Option<String>,
    pub attrs: Vec<AttributeInstance>,
    pub lifetime: Option<Lifetime>,
    pub name: Identifier,
    pub params: Vec<ParameterDeclaration>,
    pub ports: PortList,
    pub items: Vec<ModuleItem>,
    /// Retargeted `(start, end)` spans of sampled-value calls inside expanded
    /// `let` instances in this design element.
    #[cfg_attr(feature = "serde", serde(default))]
    pub let_sampled_usage_spans: Vec<(u32, u32)>,
    pub endlabel: Option<Identifier>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ProgramDeclaration {
    /// The active `default_nettype (§22.8). `None` forbids implicit nets.
    pub default_net_type: Option<NetType>,
    pub attrs: Vec<AttributeInstance>,
    pub lifetime: Option<Lifetime>,
    pub name: Identifier,
    pub params: Vec<ParameterDeclaration>,
    pub ports: PortList,
    pub items: Vec<ModuleItem>,
    /// Retargeted `(start, end)` spans of sampled-value calls inside expanded
    /// `let` instances in this design element.
    #[cfg_attr(feature = "serde", serde(default))]
    pub let_sampled_usage_spans: Vec<(u32, u32)>,
    pub endlabel: Option<Identifier>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct PackageDeclaration {
    pub attrs: Vec<AttributeInstance>,
    pub lifetime: Option<Lifetime>,
    pub name: Identifier,
    pub items: Vec<PackageItem>,
    pub endlabel: Option<Identifier>,
    pub span: Span,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum PortList {
    Empty,
    Ansi(Vec<AnsiPort>),
    NonAnsi(Vec<Identifier>),
}

impl PortList {
    pub fn get(&self, i: usize) -> Option<GenericPort<'_>> {
        match self {
            PortList::Ansi(ports) => ports.get(i).map(|p| GenericPort::Ansi(p)),
            PortList::NonAnsi(names) => names.get(i).map(|n| GenericPort::NonAnsi(n)),
            PortList::Empty => None,
        }
    }
}

pub enum GenericPort<'a> {
    Ansi(&'a AnsiPort),
    NonAnsi(&'a Identifier),
}

impl<'a> GenericPort<'a> {
    pub fn name(&self) -> &str {
        match self {
            GenericPort::Ansi(p) => &p.name.name,
            GenericPort::NonAnsi(n) => &n.name,
        }
    }
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct AnsiPort {
    pub attrs: Vec<AttributeInstance>,
    pub direction: Option<PortDirection>,
    pub net_type: Option<NetType>,
    pub var_kw: bool,
    pub data_type: Option<DataType>,
    pub name: Identifier,
    pub dimensions: Vec<UnpackedDimension>,
    pub default: Option<Box<Expression>>,
    pub span: Span,
}
