//! §13.4.3: a constant function call reads its actuals in the scope of the
//! call, with no more copies of that scope's parameter table than it needs.

use super::class_const_scope_tests::scope;
use super::*;

/// Elaborate the one module `m` of `source` and call `run` with the result and
/// with the initializers of `m`'s localparams by name, while the evaluator has
/// the functions and the types of `m`.
fn with_module(source: &str, run: impl FnOnce(&ElaboratedModule, &HashMap<String, Expression>)) {
    let sources = [source.to_string()];
    let elab = crate::parse_and_elaborate_multi(&sources, Some("m"), &[], &["m.sv".into()], &[])
        .expect("elaborate")
        .1;
    let parsed = crate::parse(source);
    let crate::ast::Description::Module(module) = &parsed.source.descriptions[0] else {
        panic!("a module expected")
    };
    let mut inits = HashMap::default();
    for item in &module.items {
        if let ModuleItem::LocalparamDeclaration(p) = item
            && let ParameterKind::Data { assignments, .. } = &p.kind
        {
            for a in assignments {
                inits.insert(a.name.name.clone(), a.init.clone().unwrap());
            }
        }
    }
    let functions: HashMap<_, _> = elab
        .functions
        .iter()
        .map(|(name, f)| (name.clone(), f.clone()))
        .collect();
    let old = FUNCS_TLS.with(|c| c.replace(Some(Rc::new(functions))));
    let types = publish_typedefs(&elab);
    run(&elab, &inits);
    drop(types);
    FUNCS_TLS.with(|c| c.replace(old));
}

/// §10.7: an actual takes the width and the sign of its formal, whose range
/// is read in the scope that the actual is evaluated in.
#[test]
fn an_actual_is_converted_without_a_copy_of_the_scope() {
    with_module(
        "module m;
           parameter int W = 8, P = 0;
           function automatic int f(input logic signed [W-1:0] x, input real r); return x; endfunction
           localparam A = P + 1;
         endmodule",
        |elab, inits| {
            let outer = scope(&[("W", 4), ("P", 30)]);
            let ports = &elab.functions["f"].ports;
            let x = const_function_actual(ports.first(), &inits["A"], Some(&outer), elab);
            assert_eq!((x.width, x.is_signed, x.to_i64()), (4, true, Some(-1)));
            // §6.12: a real formal is no integral type.
            let r = const_function_actual(ports.get(1), &inits["A"], Some(&outer), elab);
            assert_eq!(r.to_u64(), Some(31));
            assert_eq!(outer.reads(), 0);
        },
    );
}

/// A call copies overlaid rows once, into the table of its shell.
#[test]
fn a_call_reads_overlaid_rows_once() {
    with_module(
        "module m;
           parameter int W = 1, P = 1;
           function automatic int f(input int n); return n * 2; endfunction
           localparam int A = f(P + W);
         endmodule",
        |_, inits| {
            let rows = [("W", 4), ("P", 30)];
            let outer = scope(&rows);
            let got = const_eval_user_call(&inits["A"], Some(&outer));
            assert_eq!(got.and_then(|v| v.to_u64()), Some(68));
            assert_eq!(outer.reads(), 1);
            let plain: HashMap<String, Value> = rows
                .iter()
                .map(|&(k, v)| (k.to_string(), Value::from_u64(v, 32)))
                .collect();
            let got = const_eval_user_call(&inits["A"], Some(&plain));
            assert_eq!(got.and_then(|v| v.to_u64()), Some(68), "plain");
        },
    );
}

/// §26.3: a name that the table of the call lacks is read through the imports
/// of the module that the table belongs to, which is known by the table's
/// address. So the parent's own table is read with its imports, for an
/// expression that the parent wrote, and any other table with the instance's.
#[test]
fn a_call_reads_the_imports_of_the_tables_module() {
    with_module(
        "module m;
           parameter int NA = 1;
           function automatic int f(input int n); return n * 2; endfunction
           localparam int A = f(NA);
         endmodule",
        |_, inits| {
            let int = |v| Value::from_u64(v, 32);
            set_param_fallback(&HashMap::from_iter([
                ("p::NA".to_string(), int(5)),
                ("q::NA".to_string(), int(50)),
            ]));
            // `parent` imports q and instantiates `kid`, which imports p.
            DEF_IMPORTS_TLS.with(|c| {
                *c.borrow_mut() = HashMap::from_iter([
                    ("parent".to_string(), Rc::from([("q".to_string(), None)])),
                    ("kid".to_string(), Rc::from([("p".to_string(), None)])),
                ]);
            });
            let top = HashMap::default();
            let of_parent = HashMap::from_iter([("K".to_string(), int(1))]);
            let of_kid = of_parent.clone();
            let _parent = ImportScope::enter("parent", &top);
            let _kid = ImportScope::enter("kid", &of_parent);
            let read = |table: &HashMap<String, Value>| {
                const_eval_user_call(&inits["A"], Some(table)).and_then(|v| v.to_u64())
            };
            assert_eq!(read(&of_parent), Some(100), "parent's");
            assert_eq!(read(&of_kid), Some(10), "instance's");
            let laid_over = const_eval_user_call(&inits["A"], Some(&scope(&[("K", 1)])));
            assert_eq!(laid_over.and_then(|v| v.to_u64()), Some(10), "laid over");
        },
    );
    reset_const_eval_snapshots();
}
