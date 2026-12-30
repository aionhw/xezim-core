//! §8.23, §8.25: a class-scoped constant is read through the scope that names
//! it, without a copy of that scope's parameter table.

use super::*;
use std::cell::Cell;

/// A parameter table that counts how often all of its rows are read, which is
/// what a copy of an overlaid table does.
pub(super) struct CountedScope {
    table: HashMap<String, Value>,
    reads: Cell<u32>,
}

impl ParamLookup for CountedScope {
    fn get(&self, key: &str) -> Option<&Value> {
        self.table.get(key)
    }
    fn keys(&self) -> crate::hasher::HashSet<&str> {
        self.reads.set(self.reads.get() + 1);
        self.table.keys().map(String::as_str).collect()
    }
    fn rows(&self) -> Vec<(&str, &Value)> {
        self.reads.set(self.reads.get() + 1);
        self.table.iter().map(|(k, v)| (k.as_str(), v)).collect()
    }
}

impl CountedScope {
    /// How often all rows of the table were read.
    pub(super) fn reads(&self) -> u32 {
        self.reads.get()
    }
}

/// A scope with the parameters `rows`, of 32 bits each.
pub(super) fn scope(rows: &[(&str, u64)]) -> CountedScope {
    CountedScope {
        table: rows
            .iter()
            .map(|(name, value)| ((*name).to_string(), Value::from_u64(*value, 32)))
            .collect(),
        reads: Cell::new(0),
    }
}

/// Register the constants of every class of `source`, and return the
/// initializers of the localparams of its module `m`, by name.
fn register(source: &str) -> HashMap<String, Expression> {
    let parsed = crate::parse_str(source).expect("parse");
    let mut elab = ElaboratedModule::new("m".to_string());
    let mut inits = HashMap::default();
    for description in &parsed.source.descriptions {
        match description {
            crate::ast::Description::Class(class) => {
                register_class_consts(class, &[class.name.name.clone()], &mut elab);
            }
            crate::ast::Description::Module(module) => {
                for item in &module.items {
                    let ModuleItem::LocalparamDeclaration(param) = item else {
                        continue;
                    };
                    let ParameterKind::Data { assignments, .. } = &param.kind else {
                        continue;
                    };
                    for a in assignments {
                        inits.insert(a.name.name.clone(), a.init.clone().unwrap());
                    }
                }
            }
            _ => {}
        }
    }
    inits
}

/// The value of `expr`, a reference `base::member`, read in `scope`.
fn read(expr: &Expression, scope: &CountedScope) -> Option<u64> {
    let ExprKind::MemberAccess(access) = &expr.kind else {
        panic!("not a scoped name: {expr:?}");
    };
    class_scoped_const(&access.expr, &access.member.name, scope).and_then(|v| v.to_u64())
}

/// §7.2, §8.23: `Cfg.XLEN` of a structure parameter has the shape of a class
/// constant. `Cfg` names no class, and the scope's table isn't copied to find
/// that out.
#[test]
fn a_structure_parameter_is_no_class_and_copies_no_table() {
    let inits = register("module m; localparam A = Cfg.XLEN; endmodule");
    let outer = scope(&[("Cfg", 7), ("XLEN", 9)]);
    assert_eq!(read(&inits["A"], &outer), None);
    assert_eq!(outer.reads(), 0);
}

/// §8.25: each specialization has its own constants, whatever was read before
/// it. The arguments are read in the referencing scope, and a name of the
/// class hides the same name there.
#[test]
fn specializations_read_their_own_constants() {
    let inits = register(
        "class c #(parameter int W = 4, parameter int D = W * 2);
           localparam int N = W + D + OUT;
         endclass
         module m;
           localparam A = c#(5)::N;
           localparam B = c#(6)::N;
           localparam C = c#(.D(1))::N;
           localparam E = c#(X, X + 1)::N;
           localparam F = c#()::N;
           localparam G = c#(5)::N;
         endmodule",
    );
    // `W` and `D` here belong to the referencing scope, not to the class.
    let outer = scope(&[("OUT", 100), ("X", 20), ("W", 900), ("D", 800)]);
    for (name, value) in [
        ("A", 115),
        ("B", 118),
        ("C", 105),
        ("E", 141),
        ("F", 112),
        ("G", 115),
    ] {
        assert_eq!(read(&inits[name], &outer), Some(value), "{name}");
    }
    assert_eq!(outer.reads(), 0);
    // §23.10: the same reference in an instance with another value.
    let other = scope(&[("OUT", 200), ("X", 30), ("W", 900), ("D", 800)]);
    assert_eq!(read(&inits["E"], &other), Some(261));
    assert_eq!(other.reads(), 0);
}

/// §8.13, §8.25: a base's arguments read the derived class's parameters, and
/// the derived class's constants read the base's for this specialization.
#[test]
fn a_base_specialization_reads_the_derived_parameters() {
    let inits = register(
        "class a #(parameter int P = 1); localparam int LA = P * 10; endclass
         class b #(parameter int Q = 2) extends a#(Q + 1);
           localparam int LB = Q + LA + OUT;
         endclass
         class d #(parameter int R = 3) extends b#(R + 1);
           localparam int LD = LA + LB + R;
         endclass
         module m;
           localparam A = b#(4)::LB;
           localparam B = d#(4)::LD;
           localparam C = d#(4)::LA;
           localparam E = d#()::LD;
         endmodule",
    );
    let outer = scope(&[("OUT", 1000), ("P", 77), ("Q", 88), ("LA", 99)]);
    for (name, value) in [("A", 1054), ("B", 1129), ("C", 60), ("E", 1107)] {
        assert_eq!(read(&inits[name], &outer), Some(value), "{name}");
    }
    assert_eq!(outer.reads(), 0);
}
