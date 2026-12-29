//! §3.13: a scope holds one declaration of a name.
//!
//! Every declaration of a module, an interface, a generate block, a package, a
//! class, a subroutine, a block or a structure shares the name space of its
//! scope, whatever it declares: a function `f` and a variable `f` cannot both
//! be there, nor can two properties `p`. Without this check the name-keyed
//! tables kept one of the two and dropped the other without a word.
//!
//! Two classes or typedefs are left to `duplicate_definitions`, which compares
//! them across files. Never an error: a forward typedef and its definition, two
//! imports of a name (§26.3 allows it when they are the same declaration), an
//! enumeration label with a range, a statement label, the port of a module that
//! is declared in two steps (§23.2.2.1), and a name of the compilation unit
//! that two files declare.

use crate::ast::decl::{
    ClassDeclaration, ClassItem, ClassMethodKind, DPIProto, DataDeclaration,
    FunctionDeclaration, FunctionPort, GenerateIf, ImportDeclaration, ModuleItem, PackageItem,
    ParameterDeclaration, ParameterKind, TaskDeclaration, TypedefDeclaration,
};
use crate::ast::module::PortList;
use crate::ast::stmt::{Statement, StatementKind};
use crate::ast::types::{DataType, EnumMember};
use crate::ast::{Description, Identifier, Span};
use crate::diagnostics::Diagnostic;
use std::collections::HashMap;

/// What a name is declared as.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Data(&'static str),
    /// A port of a module, by a declaration in the body or in the header.
    Port { ansi: bool },
    /// A port and the net or variable declaration that completes it.
    CompletePort,
    Type(&'static str),
    Forward,
    Label,
    /// A label of a typedef's enumeration.
    TypeLabel,
    Import,
    DpiImport,
    /// Of a subroutine. The parser knows whether a variable of the body
    /// (`input x; reg x;`) or another argument declares its name again.
    Argument,
    Instance,
    /// A generate block of the construct with this number (§27.6): the
    /// alternatives of one construct may share a name.
    Generate(usize),
    Block,
    /// The variable that a function's name declares in it (§13.4.1).
    Result,
    Other(&'static str),
}

impl Kind {
    fn text(self) -> &'static str {
        match self {
            Kind::Data(t) | Kind::Type(t) | Kind::Other(t) => t,
            Kind::Port { .. } | Kind::CompletePort => "a port",
            Kind::Forward => "a type",
            Kind::Label | Kind::TypeLabel => "an enumeration label",
            Kind::Import => "an imported name",
            Kind::DpiImport => "an imported C function",
            Kind::Argument => "an argument",
            Kind::Instance => "an instance",
            Kind::Generate(_) => "a generate block",
            Kind::Block => "a named block",
            Kind::Result => "the function's own result",
        }
    }
}

struct Scope<'a> {
    names: HashMap<&'a str, Kind>,
    /// The scope as a message names it: `module 'top'`.
    text: String,
    /// Whether `duplicate_definitions` compares the types of the scope.
    types_checked: bool,
    /// Whether the parser compares the variables and parameters of the scope.
    data_checked: bool,
    /// Whether the elaborator compares them, as it does in a module. It names
    /// both places.
    elaborated: bool,
}

impl<'a> Scope<'a> {
    fn new(text: impl Into<String>) -> Self {
        Scope {
            names: HashMap::new(),
            text: text.into(),
            types_checked: false,
            data_checked: false,
            elaborated: false,
        }
    }

    /// The scope of a definition, a package or the compilation unit.
    fn outer(text: impl Into<String>) -> Self {
        Scope { types_checked: true, ..Scope::new(text) }
    }

    fn add(&mut self, name: &'a str, kind: Kind, span: Span, out: &mut Vec<Diagnostic>) {
        use Kind::*;
        if name.is_empty() || name.starts_with(['$', '<']) {
            return;
        }
        let Some(&first) = self.names.get(name) else {
            self.names.insert(name, kind);
            return;
        };
        let allowed = match (first, kind) {
            (Import, Import | Forward) | (Forward, Import) => true,
            (Forward, Type(_)) => {
                self.names.insert(name, kind);
                true
            }
            (Forward | Type(_), Forward) => true,
            // §23.2.2.1: `output q; reg q;`, in either order.
            (Port { ansi: false }, Data("a variable" | "a net"))
            | (Data("a variable" | "a net"), Port { ansi: false }) => {
                self.names.insert(name, CompletePort);
                true
            }
            // `duplicate_definitions` compares classes in every scope.
            (Type("a class"), Type("a class")) => true,
            (Type("a class" | "a type"), Type("a class" | "a type")) => self.types_checked,
            // The elaborator compares what the two declarations import.
            (DpiImport, DpiImport) => true,
            (Data(_), Data(_)) => self.data_checked || self.elaborated,
            (TypeLabel, Data("a parameter")) | (Data("a parameter"), TypeLabel) => self.elaborated,
            (Argument, Argument | Data(_)) => true,
            (Generate(a), Generate(b)) => a == b,
            _ => false,
        };
        if !allowed {
            let (scope, first, kind) = (&self.text, first.text(), kind.text());
            let message = if kind == Block.text() {
                format!(
                    "'{name}' already exists; must not be redefined as a named block; it is \
                     declared in {scope} as {first}"
                )
            } else if first == kind {
                format!("already declared in {scope} as {first}")
            } else {
                format!("already declared in {scope} as {first}, so it cannot be {kind}")
            };
            out.push(Diagnostic::error(
                format!("duplicate declaration of '{name}': {message} (IEEE 1800-2023 §3.13)"),
                span,
            ));
        }
    }
}

/// The declarations of each scope of `descriptions`, one source file.
pub(super) fn check(descriptions: &[Description], out: &mut Vec<Diagnostic>) {
    let mut unit = Scope::outer("this file");
    let mut c = Checker { out, constructs: 0 };
    for d in descriptions {
        match d {
            Description::Module(m) => {
                c.definition(format!("module '{}'", m.name.name), &m.params, &m.ports, &m.items)
            }
            Description::Interface(m) => {
                c.definition(format!("interface '{}'", m.name.name), &m.params, &m.ports, &m.items)
            }
            Description::Program(m) => {
                c.definition(format!("program '{}'", m.name.name), &m.params, &m.ports, &m.items)
            }
            Description::Package(p) => {
                let mut scope = Scope::outer(format!("package '{}'", p.name.name));
                for it in &p.items {
                    c.package_item(it, &mut scope);
                }
            }
            Description::Class(cl) => c.class_name(cl, &mut unit),
            Description::TypedefDecl(t) => c.typedef(t, &mut unit),
            Description::ImportDecl(i) => c.import(i, &mut unit),
            Description::PackageItem(it) => c.package_item(it, &mut unit),
            Description::DPIImport(i) => c.dpi(&i.proto, &mut unit),
            _ => {}
        }
    }
}

struct Checker<'o> {
    out: &'o mut Vec<Diagnostic>,
    /// Generate constructs met so far.
    constructs: usize,
}

impl Checker<'_> {
    fn add<'a>(&mut self, scope: &mut Scope<'a>, name: &'a Identifier, kind: Kind) {
        scope.add(&name.name, kind, name.span, self.out);
    }

    /// The names that data type `dt` of a declaration in `scope` declares
    /// there (§6.19), and the members of its structures (§7.2).
    fn data_type<'a>(&mut self, dt: &'a DataType, scope: &mut Scope<'a>) {
        self.labels_and_members(dt, scope, Kind::Label);
    }

    fn labels_and_members<'a>(&mut self, dt: &'a DataType, scope: &mut Scope<'a>, label: Kind) {
        match dt {
            DataType::Enum(e) => {
                for EnumMember { name, range, .. } in &e.members {
                    if range.is_none() {
                        self.add(scope, name, label);
                    }
                }
            }
            DataType::Struct(su) => {
                let mut members = Scope::new("this structure");
                for m in &su.members {
                    self.members(&m.data_type);
                    for d in &m.declarators {
                        self.add(&mut members, &d.name, Kind::Other("a member"));
                    }
                }
            }
            _ => {}
        }
    }

    /// The members of a structure in a member's type.
    fn members(&mut self, dt: &DataType) {
        if let DataType::Struct(_) = dt {
            self.data_type(dt, &mut Scope::new(""));
        }
    }

    fn parameter<'a>(&mut self, p: &'a ParameterDeclaration, scope: &mut Scope<'a>) {
        match &p.kind {
            ParameterKind::Data { assignments, .. } => {
                for a in assignments {
                    self.add(scope, &a.name, Kind::Data("a parameter"));
                }
            }
            ParameterKind::Type { assignments } => {
                for a in assignments {
                    self.add(scope, &a.name, Kind::Type("a type parameter"));
                }
            }
        }
    }

    fn typedef<'a>(&mut self, t: &'a TypedefDeclaration, scope: &mut Scope<'a>) {
        if t.forward || matches!(t.data_type, DataType::Void(_)) {
            self.add(scope, &t.name, Kind::Forward);
            return;
        }
        self.labels_and_members(&t.data_type, scope, Kind::TypeLabel);
        self.add(scope, &t.name, Kind::Type("a type"));
    }

    fn import<'a>(&mut self, i: &'a ImportDeclaration, scope: &mut Scope<'a>) {
        for name in i.items.iter().filter_map(|it| it.item.as_ref()) {
            self.add(scope, name, Kind::Import);
        }
    }

    fn data<'a>(&mut self, d: &'a DataDeclaration, scope: &mut Scope<'a>) {
        self.data_type(&d.data_type, scope);
        for v in &d.declarators {
            self.add(scope, &v.name, Kind::Data("a variable"));
        }
    }

    fn dpi<'a>(&mut self, proto: &'a DPIProto, scope: &mut Scope<'a>) {
        let name = match proto {
            DPIProto::Function(f) => &f.name.name,
            DPIProto::Task(t) => &t.name.name,
        };
        self.add(scope, name, Kind::DpiImport);
    }

    fn function<'a>(&mut self, f: &'a FunctionDeclaration, scope: &mut Scope<'a>) {
        // `C::f` and `port.f` declare nothing in this scope.
        if !f.name.has_scope() {
            self.add(scope, &f.name.name, Kind::Other("a function"));
        }
        let name = &f.name.name;
        let result = !matches!(f.return_type, DataType::Void(_)) && name.name != "new";
        let mut body = Scope::new(format!("function '{}'", name.name));
        if result {
            self.add(&mut body, name, Kind::Result);
        }
        self.subroutine(body, &f.ports, &f.items);
    }

    fn task<'a>(&mut self, t: &'a TaskDeclaration, scope: &mut Scope<'a>) {
        if !t.name.has_scope() && t.interface_port.is_none() && !t.prototype {
            self.add(scope, &t.name.name, Kind::Other("a task"));
        }
        let body = Scope::new(format!("task '{}'", t.name.name.name));
        self.subroutine(body, &t.ports, &t.items);
    }

    /// A subroutine's formals and the declarations of its body are one scope
    /// (§13.3, §13.4).
    fn subroutine<'a>(
        &mut self,
        mut scope: Scope<'a>,
        ports: &'a [FunctionPort],
        items: &'a [Statement],
    ) {
        for p in ports {
            self.data_type(&p.data_type, &mut scope);
            self.add(&mut scope, &p.name, Kind::Argument);
        }
        self.statements(items, scope);
    }

    /// The declarations at the head of a block and the blocks in it, whose
    /// names are the scope's too (§9.3.4), then the scopes inside.
    fn statements<'a>(&mut self, items: &'a [Statement], mut scope: Scope<'a>) {
        scope.data_checked = true;
        for st in items {
            match &st.kind {
                StatementKind::VarDecl { data_type, declarators, .. } => {
                    self.data_type(data_type, &mut scope);
                    for d in declarators {
                        self.add(&mut scope, &d.name, Kind::Data("a variable"));
                    }
                }
                StatementKind::ParamDecl { declarators, .. } => {
                    for d in declarators {
                        self.add(&mut scope, &d.name, Kind::Data("a parameter"));
                    }
                }
                StatementKind::Typedef(t) => self.typedef(t, &mut scope),
                StatementKind::Import(i) => self.import(i, &mut scope),
                _ => self.statement(st, &mut scope),
            }
        }
    }

    /// The blocks that statement `st` of `scope` names there, and the scopes
    /// in it.
    fn statement<'a>(&mut self, st: &'a Statement, scope: &mut Scope<'a>) {
        match &st.kind {
            StatementKind::SeqBlock { name, stmts } | StatementKind::ParBlock { name, stmts, .. } => {
                let text = match name {
                    Some(n) => {
                        self.add(scope, n, Kind::Block);
                        format!("block '{}'", n.name)
                    }
                    None => "this block".to_string(),
                };
                self.statements(stmts, Scope::new(text));
            }
            StatementKind::If { then_stmt, else_stmt, .. } => {
                self.statement(then_stmt, scope);
                if let Some(e) = else_stmt {
                    self.statement(e, scope);
                }
            }
            StatementKind::Case { items, .. } => {
                for it in items {
                    self.statement(&it.stmt, scope);
                }
            }
            StatementKind::RandCase { items } => {
                for (_, s) in items {
                    self.statement(s, scope);
                }
            }
            // §12.7.1, §12.7.3: a loop may declare its variables, in a block
            // of its own around the body.
            StatementKind::For { body, .. } | StatementKind::Foreach { body, .. } => {
                self.statement(body, &mut Scope::new("this loop"));
            }
            StatementKind::While { body, .. }
            | StatementKind::DoWhile { body, .. }
            | StatementKind::Repeat { body, .. }
            | StatementKind::Forever { body }
            | StatementKind::RsAction { body } => self.statement(body, scope),
            StatementKind::TimingControl { stmt, .. } | StatementKind::Wait { stmt, .. } => {
                self.statement(stmt, scope);
            }
            StatementKind::Assertion(a) => {
                for s in [&a.action, &a.else_action].into_iter().flatten() {
                    self.statement(s, scope);
                }
            }
            _ => {}
        }
    }

    fn class_name<'a>(&mut self, c: &'a ClassDeclaration, scope: &mut Scope<'a>) {
        self.add(scope, &c.name, Kind::Type("a class"));
        let mut own = Scope::new(format!("class '{}'", c.name.name));
        for p in &c.params {
            self.parameter(p, &mut own);
        }
        for it in &c.items {
            match it {
                ClassItem::Property(p) => {
                    self.data_type(&p.data_type, &mut own);
                    for d in &p.declarators {
                        self.add(&mut own, &d.name, Kind::Data("a property"));
                    }
                }
                ClassItem::Method(m) => match &m.kind {
                    ClassMethodKind::Function(f)
                    | ClassMethodKind::PureVirtual(f)
                    | ClassMethodKind::Extern(f) => self.function(f, &mut own),
                    ClassMethodKind::Task(t) => self.task(t, &mut own),
                },
                ClassItem::Constraint(k) => {
                    self.add(&mut own, &k.name, Kind::Other("a constraint"));
                }
                ClassItem::Typedef(t) => self.typedef(t, &mut own),
                ClassItem::Nettype(n) => self.add(&mut own, &n.name, Kind::Other("a nettype")),
                ClassItem::Parameter(p) => self.parameter(p, &mut own),
                ClassItem::Class(inner) => self.class_name(inner, &mut own),
                ClassItem::Covergroup(g) => {
                    self.add(&mut own, &g.name, Kind::Other("a covergroup"));
                }
                ClassItem::Import(i) => self.import(i, &mut own),
                ClassItem::Empty => {}
            }
        }
    }

    fn package_item<'a>(&mut self, it: &'a PackageItem, scope: &mut Scope<'a>) {
        match it {
            PackageItem::Parameter(p) => self.parameter(p, scope),
            PackageItem::Typedef(t) => self.typedef(t, scope),
            PackageItem::Function(f) => self.function(f, scope),
            PackageItem::Task(t) => self.task(t, scope),
            PackageItem::Import(i) => self.import(i, scope),
            PackageItem::DPIImport(i) => self.dpi(&i.proto, scope),
            PackageItem::Data(d) => self.data(d, scope),
            PackageItem::Net(n) => {
                for d in &n.declarators {
                    self.add(scope, &d.name, Kind::Data("a net"));
                }
            }
            PackageItem::Class(c) => self.class_name(c, scope),
            PackageItem::Checker(c) => {
                self.add(scope, &c.name, Kind::Other("a checker"));
                self.definition(format!("checker '{}'", c.name.name), &[], &c.ports, &c.items);
            }
            PackageItem::Let(l) => self.add(scope, &l.name, Kind::Other("a let expression")),
            PackageItem::Nettype(n) => self.add(scope, &n.name, Kind::Other("a nettype")),
            PackageItem::Property(p) => self.add(scope, &p.name, Kind::Other("a property")),
            PackageItem::Sequence(s) => self.add(scope, &s.name, Kind::Other("a sequence")),
            PackageItem::Covergroup(g) => self.add(scope, &g.name, Kind::Other("a covergroup")),
            PackageItem::Null
            | PackageItem::DPIExport(_)
            | PackageItem::Export(_)
            | PackageItem::TimeunitsDecl(_) => {}
        }
    }

    fn definition(
        &mut self,
        text: String,
        params: &[ParameterDeclaration],
        ports: &PortList,
        items: &[ModuleItem],
    ) {
        // The elaborator does not compare the items of an interface or a checker.
        let mut scope = Scope { elaborated: text.starts_with("module") || text.starts_with("program"), ..Scope::outer(text) };
        for p in params {
            self.parameter(p, &mut scope);
        }
        if let PortList::Ansi(ports) = ports {
            for p in ports {
                if let Some(dt) = &p.data_type {
                    self.data_type(dt, &mut scope);
                }
                self.add(&mut scope, &p.name, Kind::Port { ansi: true });
            }
        }
        self.items(items, &mut scope);
    }

    fn items<'a>(&mut self, items: &'a [ModuleItem], scope: &mut Scope<'a>) {
        for it in items {
            self.item(it, scope);
        }
    }

    fn item<'a>(&mut self, it: &'a ModuleItem, scope: &mut Scope<'a>) {
        match it {
            ModuleItem::PortDeclaration(p) => {
                self.data_type(&p.data_type, scope);
                for d in &p.declarators {
                    self.add(scope, &d.name, Kind::Port { ansi: false });
                }
            }
            ModuleItem::NetDeclaration(n) => {
                self.data_type(&n.data_type, scope);
                for d in &n.declarators {
                    self.add(scope, &d.name, Kind::Data("a net"));
                }
            }
            ModuleItem::DataDeclaration(d) => self.data(d, scope),
            ModuleItem::ParameterDeclaration(p) | ModuleItem::LocalparamDeclaration(p) => {
                self.parameter(p, scope);
            }
            ModuleItem::TypedefDeclaration(t) => self.typedef(t, scope),
            ModuleItem::ImportDeclaration(i) => self.import(i, scope),
            ModuleItem::GenvarDeclaration(g) => {
                for n in &g.names {
                    self.add(scope, n, Kind::Other("a genvar"));
                }
            }
            ModuleItem::FunctionDeclaration(f) => self.function(f, scope),
            ModuleItem::TaskDeclaration(t) => self.task(t, scope),
            ModuleItem::DPIImport(i) => self.dpi(&i.proto, scope),
            ModuleItem::ClassDeclaration(c) => self.class_name(c, scope),
            ModuleItem::ModuleInstantiation(m) => {
                for i in &m.instances {
                    self.add(scope, &i.name, Kind::Instance);
                }
            }
            ModuleItem::GateInstantiation(g) => {
                for n in g.instances.iter().filter_map(|i| i.name.as_ref()) {
                    self.add(scope, n, Kind::Other("a gate"));
                }
            }
            ModuleItem::AssertionItem(a) => {
                if let Some(l) = &a.label {
                    self.add(scope, l, Kind::Other("an assertion"));
                }
            }
            ModuleItem::ModportDeclaration(m) => {
                for i in &m.items {
                    self.add(scope, &i.name, Kind::Other("a modport"));
                }
            }
            ModuleItem::PropertyDeclaration(p) => {
                self.add(scope, &p.name, Kind::Other("a property"));
            }
            ModuleItem::SequenceDeclaration(s) => {
                self.add(scope, &s.name, Kind::Other("a sequence"));
            }
            ModuleItem::CovergroupDeclaration(g) => {
                self.add(scope, &g.name, Kind::Other("a covergroup"));
            }
            ModuleItem::ClockingDeclaration(c) => {
                // `default clocking cb;` refers to the block (§14.12), and an
                // unnamed one is called `default`.
                let refers = c.is_default
                    && c.clock_signal.is_none()
                    && c.signals.is_empty()
                    && c.items.is_empty();
                if !refers && c.name.name != "default" {
                    self.add(scope, &c.name, Kind::Other("a clocking block"));
                }
            }
            ModuleItem::CheckerDeclaration(c) => {
                self.add(scope, &c.name, Kind::Other("a checker"));
                self.definition(format!("checker '{}'", c.name.name), &[], &c.ports, &c.items);
            }
            ModuleItem::LetDeclaration(l) => {
                self.add(scope, &l.name, Kind::Other("a let expression"));
            }
            ModuleItem::NettypeDeclaration(n) => {
                self.add(scope, &n.name, Kind::Other("a nettype"));
            }
            ModuleItem::InitialConstruct(p) => self.statement(&p.stmt, scope),
            ModuleItem::AlwaysConstruct(p) => self.statement(&p.stmt, scope),
            ModuleItem::FinalConstruct(p) => self.statement(&p.stmt, scope),
            // §27.3: `generate` opens no scope of its own.
            ModuleItem::GenerateRegion(g) => self.items(&g.items, scope),
            ModuleItem::GenerateIf(g) => {
                self.constructs += 1;
                self.generate_if(g, self.constructs, scope);
            }
            ModuleItem::GenerateFor(g) => {
                self.constructs += 1;
                self.generate_block(g.name.as_deref(), g.span, self.constructs, &g.items, scope);
            }
            ModuleItem::GenerateCase(g) => {
                self.constructs += 1;
                let construct = self.constructs;
                for arm in &g.arms {
                    self.generate_block(arm.label.as_deref(), g.span, construct, &arm.items, scope);
                }
            }
            ModuleItem::NestedModule(m) => {
                self.add(scope, &m.name, Kind::Other("a module"));
                self.definition(format!("module '{}'", m.name.name), &m.params, &m.ports, &m.items);
            }
            _ => {}
        }
    }

    fn generate_if<'a>(&mut self, g: &'a GenerateIf, construct: usize, scope: &mut Scope<'a>) {
        for (i, (_, items)) in g.branches.iter().enumerate() {
            // §27.5: a conditional generate directly in a branch belongs to
            // the construct around it.
            if g.branch_direct.get(i).copied().unwrap_or(false)
                && let [ModuleItem::GenerateIf(inner)] = items.as_slice()
            {
                self.generate_if(inner, construct, scope);
                continue;
            }
            let label = g.branch_labels.get(i).and_then(|l| l.as_deref());
            self.generate_block(label, g.span, construct, items, scope);
        }
    }

    fn generate_block<'a>(
        &mut self,
        label: Option<&'a str>,
        span: Span,
        construct: usize,
        items: &'a [ModuleItem],
        scope: &mut Scope<'a>,
    ) {
        let text = match label {
            Some(l) => {
                scope.add(l, Kind::Generate(construct), span, self.out);
                format!("generate block '{l}'")
            }
            None => "this generate block".to_string(),
        };
        self.items(items, &mut Scope::outer(text));
    }
}
