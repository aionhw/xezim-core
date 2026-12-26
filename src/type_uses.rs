//! §6.18, §8.18, §8.27: a type is declared before it is used, and a `local`
//! or `protected` one is used where it is visible.
//!
//! `X v;` ahead of `class X` or `typedef ... X` names no type, unless a
//! forward typedef or an outer declaration of the name comes first. Without
//! this check the later declaration was used in silence, and another tool
//! rejects the source.
//!
//! A use is reported only when the name is declared later in a scope around
//! it, and nothing earlier can have supplied it: not a scope further out, a
//! file before this one, an import, or a base class. When one of these is not
//! known (a wildcard import, a base class from elsewhere) nothing is reported.
//! The name of a base class (§8.13) is not checked, nor is the class of a
//! method call (`X::f()`), which other tools find later in the source.
//!
//! A `local` typedef of a class is a type of that class alone, a `protected`
//! one of its derived classes too. `C::t` elsewhere was taken.

use crate::ast::decl::{
    ClassDeclaration, ClassItem, ClassMethodKind, ClassQualifier, FunctionDeclaration, FunctionPort,
    ImportDeclaration, ModuleItem, PackageItem, ParameterDeclaration, ParameterKind, TaskDeclaration,
    TypedefDeclaration,
};
use crate::ast::expr::{ExprKind, Expression};
use crate::ast::module::PortList;
use crate::ast::stmt::{Statement, StatementKind};
use crate::ast::types::{DataType, UnpackedDimension};
use crate::ast::{Description, Identifier};
use crate::diagnostics::Diagnostic;
use crate::elaborate::{for_each_stmt_expr, for_each_sub_expr};
use crate::hasher::{HashMap, HashSet};
use std::rc::Rc;

/// The types that the compilation unit has from the files checked so far.
#[derive(Default)]
pub(crate) struct TypeUses {
    names: HashSet<String>,
    /// Whether a wildcard import of the unit can supply any name.
    open: bool,
    /// The classes of the unit (`C`) and of the packages (`p::C`); `None` for
    /// a package's typedef.
    classes: HashMap<String, Option<Rc<ClassTypes>>>,
    /// Whether a class has a `local` or `protected` typedef.
    hidden: bool,
    files: u32,
}

/// What a class says of the types it declares.
struct ClassTypes {
    /// The file and the place in it.
    id: (u32, u32),
    name: String,
    types: HashMap<String, Option<ClassQualifier>>,
    /// The base class as written: its scope, and its name.
    base: Option<(Option<String>, String)>,
    package: Option<String>,
}

impl ClassTypes {
    fn new(c: &ClassDeclaration, file: u32, package: Option<&str>) -> Rc<Self> {
        let mut own = Frame::of_class(c);
        let mut types: HashMap<String, Option<ClassQualifier>> =
            own.names.drain().map(|(n, _)| (n.to_string(), None)).collect();
        for it in &c.items {
            if let ClassItem::Typedef(t) = it {
                types.insert(t.name.name.clone(), t.visibility);
            }
        }
        Rc::new(ClassTypes {
            id: (file, c.name.span.start),
            name: c.name.name.clone(),
            types,
            base: c.extends.as_ref().map(|e| {
                (e.scopes.first().map(|s| s.name.clone()), e.name.name.clone())
            }),
            package: package.map(str::to_string),
        })
    }
}

fn hides_types(c: &ClassDeclaration) -> bool {
    c.items.iter().any(|it| match it {
        ClassItem::Typedef(t) => t.visibility.is_some(),
        ClassItem::Class(inner) => hides_types(inner),
        _ => false,
    })
}

/// The types of one scope.
#[derive(Default)]
struct Frame<'a> {
    /// Where each is first declared, forward typedefs included.
    names: HashMap<&'a str, u32>,
    classes: HashMap<&'a str, &'a ClassDeclaration>,
    /// From where on a wildcard import can supply any name.
    open: Option<u32>,
    /// The package of each name imported on its own, and the packages imported
    /// whole.
    imported: HashMap<&'a str, &'a str>,
    wildcards: Vec<&'a str>,
    /// The class whose scope this is.
    class: Option<&'a ClassDeclaration>,
}

impl<'a> Frame<'a> {
    fn name(&mut self, id: &'a Identifier) {
        let at = self.names.entry(id.name.as_str()).or_insert(id.span.start);
        *at = (*at).min(id.span.start);
    }

    fn import(&mut self, i: &'a ImportDeclaration) {
        for it in &i.items {
            match &it.item {
                Some(name) => {
                    self.name(name);
                    self.imported.insert(name.name.as_str(), it.package.name.as_str());
                }
                None => {
                    self.wildcards.push(it.package.name.as_str());
                    let at = self.open.unwrap_or(u32::MAX);
                    self.open = Some(at.min(it.span.start));
                }
            }
        }
    }

    fn parameter(&mut self, p: &'a ParameterDeclaration) {
        if let ParameterKind::Type { assignments } = &p.kind {
            for a in assignments {
                self.name(&a.name);
            }
        }
    }

    fn class(&mut self, c: &'a ClassDeclaration) {
        self.name(&c.name);
        self.classes.entry(c.name.name.as_str()).or_insert(c);
    }

    /// The types a class declares itself.
    fn of_class(c: &'a ClassDeclaration) -> Self {
        let mut f = Frame { class: Some(c), ..Frame::default() };
        for p in &c.params {
            f.parameter(p);
        }
        for it in &c.items {
            match it {
                ClassItem::Typedef(t) => f.name(&t.name),
                ClassItem::Nettype(n) => f.name(&n.name),
                ClassItem::Parameter(p) => f.parameter(p),
                ClassItem::Class(inner) => f.class(inner),
                ClassItem::Covergroup(g) => f.name(&g.name),
                ClassItem::Import(i) => f.import(i),
                _ => {}
            }
        }
        f
    }

    fn package_item(&mut self, it: &'a PackageItem) {
        match it {
            PackageItem::Parameter(p) => self.parameter(p),
            PackageItem::Typedef(t) => self.name(&t.name),
            PackageItem::Import(i) => self.import(i),
            PackageItem::Class(c) => self.class(c),
            PackageItem::Nettype(n) => self.name(&n.name),
            PackageItem::Covergroup(g) => self.name(&g.name),
            _ => {}
        }
    }

    fn items(&mut self, items: &'a [ModuleItem]) {
        for it in items {
            match it {
                ModuleItem::ParameterDeclaration(p) | ModuleItem::LocalparamDeclaration(p) => {
                    self.parameter(p);
                }
                ModuleItem::TypedefDeclaration(t) => self.name(&t.name),
                ModuleItem::ImportDeclaration(i) => self.import(i),
                ModuleItem::ClassDeclaration(c) => self.class(c),
                ModuleItem::NettypeDeclaration(n) => self.name(&n.name),
                ModuleItem::CovergroupDeclaration(g) => self.name(&g.name),
                ModuleItem::GenerateRegion(g) => self.items(&g.items),
                _ => {}
            }
        }
    }
}

impl TypeUses {
    /// The uses in `descriptions`, one source file, of a type that the file
    /// declares later.
    pub(crate) fn check_file(&mut self, descriptions: &[Description]) -> Vec<Diagnostic> {
        self.files += 1;
        let mut unit = Frame::default();
        for d in descriptions {
            match d {
                Description::Class(c) => unit.class(c),
                Description::TypedefDecl(t) => unit.name(&t.name),
                Description::ImportDecl(i) => unit.import(i),
                Description::PackageItem(it) => unit.package_item(it),
                _ => {}
            }
        }
        for (name, c) in &unit.classes {
            self.classes.insert(name.to_string(), Some(ClassTypes::new(c, self.files, None)));
        }
        for d in descriptions {
            if let Description::Package(p) = d {
                let package = p.name.name.as_str();
                for it in &p.items {
                    let (name, class) = match it {
                        PackageItem::Class(c) => {
                            (&c.name, Some(ClassTypes::new(c, self.files, Some(package))))
                        }
                        PackageItem::Typedef(t) if !t.forward => (&t.name, None),
                        _ => continue,
                    };
                    let known = self.classes.entry(format!("{package}::{}", name.name));
                    let known = known.or_insert(None);
                    if class.is_some() {
                        *known = class;
                    }
                }
            }
        }
        self.hidden |= descriptions.iter().any(|d| match d {
            Description::Class(c) => hides_types(c),
            Description::Module(m) => items_hide_types(&m.items),
            Description::Interface(m) => items_hide_types(&m.items),
            Description::Program(m) => items_hide_types(&m.items),
            Description::Package(p) => p
                .items
                .iter()
                .any(|it| matches!(it, PackageItem::Class(c) if hides_types(c))),
            Description::PackageItem(PackageItem::Class(c)) => hides_types(c),
            _ => false,
        });
        let later = (unit.names.keys().map(|n| n.to_string()).collect::<Vec<_>>(), unit.open);
        let mut w = Walk { before: self, frames: vec![unit], out: Vec::new() };
        for d in descriptions {
            match d {
                Description::Module(m) => w.definition(&m.params, &m.ports, &m.items),
                Description::Interface(m) => w.definition(&m.params, &m.ports, &m.items),
                Description::Program(m) => w.definition(&m.params, &m.ports, &m.items),
                Description::Package(p) => {
                    let mut f = Frame::default();
                    for it in &p.items {
                        f.package_item(it);
                    }
                    w.within(f, |w| {
                        for it in &p.items {
                            w.package_item(it);
                        }
                    });
                }
                Description::Class(c) => w.class(c),
                Description::TypedefDecl(t) => w.typedef(t),
                Description::PackageItem(it) => w.package_item(it),
                _ => {}
            }
        }
        let out = w.out;
        self.names.extend(later.0);
        self.open |= later.1.is_some();
        out
    }
}

struct Walk<'a, 'u> {
    before: &'u TypeUses,
    /// The scopes around the current place, the innermost last.
    frames: Vec<Frame<'a>>,
    out: Vec<Diagnostic>,
}

impl<'a> Walk<'a, '_> {
    fn within(&mut self, f: Frame<'a>, body: impl FnOnce(&mut Self)) {
        self.frames.push(f);
        body(self);
        self.frames.pop();
    }

    /// A use of the type `id`.
    fn name(&mut self, id: &Identifier) {
        let (name, at) = (id.name.as_str(), id.span.start);
        let mut later = false;
        for f in self.frames.iter().rev() {
            match f.names.get(name) {
                Some(&declared) if declared <= at => return,
                Some(_) => later = true,
                None => {}
            }
            if f.open.is_some_and(|from| from < at) {
                return;
            }
        }
        if !later || self.before.open || self.before.names.contains(name) {
            return;
        }
        // The switch that takes a variable used before its declaration (§6.5)
        // takes a type too.
        if crate::sv_parser::RELAX_USE_BEFORE_DECL.get() {
            crate::elab_diag(format!(
                "[xezim][warning] '{name}' is used as a type before its declaration (§6.18); \
                 accepted because --relax-use-before-decl is in effect"
            ));
            return;
        }
        self.out.push(Diagnostic::error(
            format!(
                "'{name}' is used as a type before it is declared; declare it first, or \
                 announce it with a forward typedef ('typedef class {name};' for a class, \
                 'typedef {name};' for another type), or accept it as-is: \
                 --relax-use-before-decl (IEEE 1800-2023 §6.18, §8.27)"
            ),
            id.span,
        ));
    }

    /// The class `name` as seen from the innermost of `frames`, and the
    /// frames around its declaration.
    fn class_named(&self, frames: usize, name: &str) -> Option<(Rc<ClassTypes>, usize)> {
        let unit = self.before;
        for i in (0..frames).rev() {
            let f = &self.frames[i];
            if let Some(c) = f.classes.get(name) {
                return Some((ClassTypes::new(c, unit.files, None), i + 1));
            }
            if let Some(package) = f.imported.get(name) {
                return Some((unit.classes.get(&format!("{package}::{name}"))?.clone()?, 0));
            }
            if f.names.contains_key(name) {
                return None;
            }
            if let Some(c) =
                f.wildcards.iter().find_map(|p| unit.classes.get(&format!("{p}::{name}")))
            {
                return Some((c.clone()?, 0));
            }
        }
        (!unit.open).then(|| unit.classes.get(name)).flatten().and_then(|c| Some((c.clone()?, 0)))
    }

    fn base_of(&self, (c, frames): &(Rc<ClassTypes>, usize)) -> Option<(Rc<ClassTypes>, usize)> {
        let (scope, name) = c.base.as_ref()?;
        match scope.as_ref().or(c.package.as_ref().filter(|_| *frames == 0)) {
            Some(p) => Some((self.before.classes.get(&format!("{p}::{name}"))?.clone()?, 0)),
            None => self.class_named(*frames, name),
        }
    }

    /// The class that declares the type `name` of `c`, itself or a base class
    /// (§8.13), and the visibility of the type there.
    fn declaring(
        &self,
        mut c: (Rc<ClassTypes>, usize),
        name: &str,
    ) -> Option<(Rc<ClassTypes>, Option<ClassQualifier>)> {
        for _ in 0..64 {
            if let Some(visibility) = c.0.types.get(name) {
                return Some((c.0.clone(), *visibility));
            }
            c = self.base_of(&c)?;
        }
        None
    }

    /// Whether a type that `owner` hides is visible here (§8.18); so it is
    /// when a base class is not known.
    fn sees(&self, owner: &ClassTypes, visibility: ClassQualifier) -> bool {
        for (i, f) in self.frames.iter().enumerate() {
            let Some(c) = f.class else { continue };
            let mut c = (ClassTypes::new(c, self.before.files, None), i);
            for _ in 0..64 {
                if c.0.id == owner.id {
                    return true;
                }
                if visibility == ClassQualifier::Local || c.0.base.is_none() {
                    break;
                }
                match self.base_of(&c) {
                    Some(base) => c = base,
                    None => return true,
                }
            }
        }
        false
    }

    /// §8.18: the type `t`, `C::t` or `p::C::t` when a class hides it.
    fn visible(&mut self, name: &crate::ast::types::TypeName) {
        if !self.before.hidden {
            return;
        }
        let member = &name.name;
        let scopes: Vec<&str> = name.scopes.iter().map(|s| s.name.name.as_str()).collect();
        let found = match scopes[..] {
            [] => self.inherited(&member.name),
            [class] => self
                .class_named(self.frames.len(), class)
                .and_then(|c| self.declaring(c, &member.name)),
            [package, class] => self
                .before
                .classes
                .get(&format!("{package}::{class}"))
                .and_then(|c| self.declaring((c.clone()?, 0), &member.name)),
            _ => None,
        };
        let Some((owner, Some(visibility))) = found else { return };
        if self.sees(&owner, visibility) {
            return;
        }
        let (word, place) = match visibility {
            ClassQualifier::Local => ("local", "in that class"),
            _ => ("protected", "in that class and in classes derived from it"),
        };
        self.out.push(Diagnostic::error(
            format!(
                "'{}' is a {word} type of class '{}', visible only {place} \
                 (IEEE 1800-2023 §8.18)",
                member.name, owner.name
            ),
            member.span,
        ));
    }

    /// The type that `name` alone means, when a class around has it from a
    /// base class.
    fn inherited(&self, name: &str) -> Option<(Rc<ClassTypes>, Option<ClassQualifier>)> {
        for (i, f) in self.frames.iter().enumerate().rev() {
            if let Some(c) = f.class {
                let c = ClassTypes::new(c, self.before.files, None);
                if let Some(found) = self.declaring((c, i), name) {
                    return Some(found);
                }
            } else if f.names.contains_key(name) {
                return None;
            }
        }
        None
    }

    fn data_type(&mut self, dt: &DataType) {
        match dt {
            DataType::TypeReference { name, type_args, .. } => {
                self.visible(name);
                // `X::t`: the prefix is the use.
                self.name(name.scopes.first().map_or(&name.name, |s| &s.name));
                for a in type_args {
                    self.type_argument(a);
                }
            }
            DataType::Struct(su) => {
                for m in &su.members {
                    self.data_type(&m.data_type);
                    for d in &m.declarators {
                        self.dimensions(&d.dimensions);
                    }
                }
            }
            DataType::Enum(e) => {
                if let Some(base) = &e.base_type {
                    self.data_type(base);
                }
            }
            _ => {}
        }
    }

    /// `#(X)`: a name on its own may be a type.
    fn type_argument(&mut self, a: &Expression) {
        match &a.kind {
            ExprKind::TypeLiteral(dt) => self.data_type(dt),
            ExprKind::NamedArg(n) => {
                if let Some(e) = &n.expr {
                    self.type_argument(e);
                }
            }
            ExprKind::Ident(h) if h.path.len() == 1 && h.path[0].selects.is_empty() => {
                self.name(&h.path[0].name);
            }
            _ => {}
        }
    }

    /// `int m[X]`: the index type of an associative array (§7.8). A name
    /// alone is parsed as the size of the array.
    fn dimensions(&mut self, dims: &[UnpackedDimension]) {
        for d in dims {
            match d {
                UnpackedDimension::Associative { data_type: Some(dt), .. } => self.data_type(dt),
                UnpackedDimension::Expression { expr, .. } => self.type_argument(expr),
                _ => {}
            }
        }
    }

    fn typedef(&mut self, t: &'a TypedefDeclaration) {
        if !t.forward && !matches!(t.data_type, DataType::Void(_)) {
            self.data_type(&t.data_type);
            self.dimensions(&t.dimensions);
        }
    }

    fn parameter(&mut self, p: &'a ParameterDeclaration) {
        match &p.kind {
            ParameterKind::Data { data_type, assignments } => {
                self.data_type(data_type);
                for init in assignments.iter().filter_map(|a| a.init.as_ref()) {
                    self.expression(init);
                }
            }
            ParameterKind::Type { assignments } => {
                for init in assignments.iter().filter_map(|a| a.init.as_ref()) {
                    self.data_type(init);
                }
            }
        }
    }

    /// `X::member` in an expression, but for the function of a call.
    fn expression(&mut self, e: &Expression) {
        let mut called: HashSet<*const Expression> = HashSet::default();
        let mut uses: Vec<Identifier> = Vec::new();
        for_each_sub_expr(e, &mut |e| match &e.kind {
            ExprKind::Call(c) => {
                let mut func = &*c.func;
                loop {
                    called.insert(func);
                    func = match &func.kind {
                        ExprKind::MemberAccess(m) => &m.expr,
                        ExprKind::Specialization(s) => &s.base,
                        _ => break,
                    };
                }
            }
            _ if called.contains(&std::ptr::from_ref(e)) => {}
            ExprKind::Ident(h)
                if h.path.len() > 1 && h.path[1].scoped && h.path[0].selects.is_empty() =>
            {
                uses.push(h.path[0].name.clone());
            }
            ExprKind::MemberAccess(m) if m.scoped => {
                let base = match &m.expr.kind {
                    ExprKind::Specialization(s) => &s.base,
                    _ => &m.expr,
                };
                if let ExprKind::Ident(h) = &base.kind
                    && let [class] = &h.path[..]
                    && h.root.is_none()
                    && class.selects.is_empty()
                {
                    uses.push(class.name.clone());
                }
            }
            _ => {}
        });
        for id in &uses {
            self.name(id);
        }
    }

    fn variables(&mut self, dt: &DataType, declarators: &[crate::ast::stmt::VarDeclarator]) {
        self.data_type(dt);
        for d in declarators {
            self.dimensions(&d.dimensions);
            if let Some(init) = &d.init {
                self.expression(init);
            }
        }
    }

    /// The declarations and expressions of a body. Its own typedefs and
    /// imports are taken to be visible in all of it.
    fn body(&mut self, statements: &'a [Statement]) {
        let mut own = Frame::default();
        for s in statements {
            local_types(s, &mut own);
        }
        for at in own.names.values_mut() {
            *at = 0;
        }
        own.open = own.open.map(|_| 0);
        self.within(own, |w| {
            for s in statements {
                w.statement(s);
                for_each_stmt_expr(s, &mut |e| w.expression(e));
            }
        });
    }

    fn statement(&mut self, s: &'a Statement) {
        if let StatementKind::VarDecl { data_type, declarators, .. } = &s.kind {
            self.data_type(data_type);
            for d in declarators {
                self.dimensions(&d.dimensions);
            }
        }
        if let StatementKind::Typedef(t) = &s.kind {
            self.typedef(t);
        }
        for_each_child(s, &mut |c| self.statement(c));
    }

    fn ports(&mut self, ports: &'a [FunctionPort]) {
        for p in ports {
            self.data_type(&p.data_type);
            self.dimensions(&p.dimensions);
        }
    }

    fn function(&mut self, f: &'a FunctionDeclaration) {
        self.of_scope(&f.name, |w| {
            w.data_type(&f.return_type);
            w.ports(&f.ports);
            w.body(&f.items);
        });
    }

    fn task(&mut self, t: &'a TaskDeclaration) {
        self.of_scope(&t.name, |w| {
            w.ports(&t.ports);
            w.body(&t.items);
        });
    }

    /// The subroutine `name`; one of a class (`C::f`, §8.24) sees the types of
    /// the class.
    fn of_scope(&mut self, name: &crate::ast::types::TypeName, body: impl FnOnce(&mut Self)) {
        let Some(scope) = name.scopes.first() else {
            return body(self);
        };
        let class = self.frames.iter().rev().find_map(|f| f.classes.get(scope.name.name.as_str()));
        if let Some(&c) = class
            && name.scopes.len() == 1
        {
            let frame = self.class_frame(c);
            self.within(frame, body);
        }
    }

    /// The types visible as members of `c`, its base classes' included
    /// (§8.13).
    fn class_frame(&self, c: &'a ClassDeclaration) -> Frame<'a> {
        let mut frame = Frame::of_class(c);
        let mut seen: HashSet<&str> = HashSet::default();
        let mut cur = c;
        while let Some(ext) = &cur.extends {
            let base = ext.name.name.as_str();
            let declared = self.frames.iter().rev().find_map(|f| f.classes.get(base));
            let own = Frame::of_class(cur);
            let (Some(&b), true) = (declared, ext.scopes.is_empty() && !own.names.contains_key(base))
            else {
                frame.open = Some(0);
                break;
            };
            if !seen.insert(base) {
                break;
            }
            let inherited = Frame::of_class(b);
            for name in inherited.names.into_keys() {
                frame.names.insert(name, 0);
            }
            cur = b;
        }
        frame
    }

    fn class(&mut self, c: &'a ClassDeclaration) {
        let frame = self.class_frame(c);
        self.within(frame, |w| {
            for it in &c.items {
                match it {
                    ClassItem::Property(p) => w.variables(&p.data_type, &p.declarators),
                    ClassItem::Method(m) => match &m.kind {
                        ClassMethodKind::Function(f)
                        | ClassMethodKind::PureVirtual(f)
                        | ClassMethodKind::Extern(f) => w.function(f),
                        ClassMethodKind::Task(t) => w.task(t),
                    },
                    ClassItem::Typedef(t) => w.typedef(t),
                    ClassItem::Parameter(p) => w.parameter(p),
                    ClassItem::Class(inner) => w.class(inner),
                    _ => {}
                }
            }
        });
    }

    fn package_item(&mut self, it: &'a PackageItem) {
        match it {
            PackageItem::Parameter(p) => self.parameter(p),
            PackageItem::Typedef(t) => self.typedef(t),
            PackageItem::Function(f) => self.function(f),
            PackageItem::Task(t) => self.task(t),
            PackageItem::Data(d) => self.variables(&d.data_type, &d.declarators),
            PackageItem::Class(c) => self.class(c),
            _ => {}
        }
    }

    fn definition(
        &mut self,
        params: &'a [ParameterDeclaration],
        ports: &'a PortList,
        items: &'a [ModuleItem],
    ) {
        let mut f = Frame::default();
        for p in params {
            f.parameter(p);
        }
        f.items(items);
        self.within(f, |w| {
            for p in params {
                w.parameter(p);
            }
            if let PortList::Ansi(ports) = ports {
                for p in ports {
                    if let Some(dt) = &p.data_type {
                        w.data_type(dt);
                    }
                    w.dimensions(&p.dimensions);
                }
            }
            w.items(items);
        });
    }

    fn block(&mut self, items: &'a [ModuleItem]) {
        let mut f = Frame::default();
        f.items(items);
        self.within(f, |w| w.items(items));
    }

    fn items(&mut self, items: &'a [ModuleItem]) {
        for it in items {
            match it {
                ModuleItem::PortDeclaration(p) => self.variables(&p.data_type, &p.declarators),
                ModuleItem::NetDeclaration(n) => {
                    self.data_type(&n.data_type);
                    for d in &n.declarators {
                        self.dimensions(&d.dimensions);
                    }
                }
                ModuleItem::DataDeclaration(d) => self.variables(&d.data_type, &d.declarators),
                ModuleItem::ParameterDeclaration(p) | ModuleItem::LocalparamDeclaration(p) => {
                    self.parameter(p);
                }
                ModuleItem::TypedefDeclaration(t) => self.typedef(t),
                ModuleItem::FunctionDeclaration(f) => self.function(f),
                ModuleItem::TaskDeclaration(t) => self.task(t),
                ModuleItem::ClassDeclaration(c) => self.class(c),
                ModuleItem::InitialConstruct(p) => self.body(std::slice::from_ref(&p.stmt)),
                ModuleItem::AlwaysConstruct(p) => self.body(std::slice::from_ref(&p.stmt)),
                ModuleItem::FinalConstruct(p) => self.body(std::slice::from_ref(&p.stmt)),
                ModuleItem::GenerateRegion(g) => self.items(&g.items),
                ModuleItem::GenerateIf(g) => {
                    for (_, items) in &g.branches {
                        self.block(items);
                    }
                }
                ModuleItem::GenerateFor(g) => self.block(&g.items),
                ModuleItem::GenerateCase(g) => {
                    for arm in &g.arms {
                        self.block(&arm.items);
                    }
                }
                ModuleItem::CheckerDeclaration(c) => self.definition(&[], &c.ports, &c.items),
                ModuleItem::NestedModule(m) => self.definition(&m.params, &m.ports, &m.items),
                _ => {}
            }
        }
    }
}

/// The types that the blocks of `s` declare or import.
fn local_types<'a>(s: &'a Statement, f: &mut Frame<'a>) {
    match &s.kind {
        StatementKind::Typedef(t) => f.name(&t.name),
        StatementKind::Import(i) => f.import(i),
        _ => {}
    }
    for_each_child(s, &mut |c| local_types(c, f));
}

/// The statements directly in `s`.
fn for_each_child<'a>(s: &'a Statement, f: &mut dyn FnMut(&'a Statement)) {
    match &s.kind {
        StatementKind::SeqBlock { stmts, .. } | StatementKind::ParBlock { stmts, .. } => {
            stmts.iter().for_each(f);
        }
        StatementKind::If { then_stmt, else_stmt, .. } => {
            f(then_stmt);
            if let Some(e) = else_stmt {
                f(e);
            }
        }
        StatementKind::Case { items, .. } => items.iter().for_each(|i| f(&i.stmt)),
        StatementKind::RandCase { items } => items.iter().for_each(|(_, s)| f(s)),
        StatementKind::For { body, .. }
        | StatementKind::Foreach { body, .. }
        | StatementKind::While { body, .. }
        | StatementKind::DoWhile { body, .. }
        | StatementKind::Repeat { body, .. }
        | StatementKind::Forever { body }
        | StatementKind::RsAction { body } => f(body),
        StatementKind::TimingControl { stmt, .. } | StatementKind::Wait { stmt, .. } => f(stmt),
        StatementKind::Assertion(a) => {
            [&a.action, &a.else_action].into_iter().flatten().for_each(|s| f(s));
        }
        _ => {}
    }
}

fn items_hide_types(items: &[ModuleItem]) -> bool {
    items.iter().any(|it| matches!(it, ModuleItem::ClassDeclaration(c) if hides_types(c)))
}
