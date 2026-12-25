//! §30.4, §31: the instances of a cell share the module paths and timing
//! checks of its specify block. The expressions read as each instance's own,
//! and a design read back from the cache is the same as the one written.
use std::sync::Arc;
use xezim_core::elaborate::{ElaboratedModule, InstanceExpr, ModulePath};

const DESIGN: &str = "module c #(parameter D = 1)(input a, en, ck, output y);
  buf (y, a);
  specify
    if (en) (a => y) = D;
    $setup(a, posedge ck &&& en, D);
  endspecify
endmodule
module top; reg a, e1, e2, ck; wire y1, y2, y3;
  c u1(a, e1, ck, y1);
  c u2(a, e2, ck, y2);
  c #(3) u3(a, e1, ck, y3);
endmodule";

fn elaborate() -> ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(
        &[DESIGN.to_string()],
        Some("top"),
        &[],
        &["top.sv".to_string()],
        &[],
    )
    .expect("elaborate")
    .1
}

/// The path into net `y`.
fn path<'a>(d: &'a ElaboratedModule, y: &str) -> &'a ModulePath {
    let paths = d.module_paths.get(y).unwrap_or_else(|| {
        panic!("no path into {y}: {:?}", d.module_paths.keys().collect::<Vec<_>>())
    });
    assert_eq!(paths.len(), 1);
    &paths[0]
}

fn text(e: &InstanceExpr) -> String {
    format!("{:?}", e.flat().kind)
}

#[test]
fn instances_with_equal_parameters_share_their_values() {
    let d = elaborate();
    let (y1, y2, y3) = (path(&d, "u1.y"), path(&d, "u2.y"), path(&d, "u3.y"));
    assert!(Arc::ptr_eq(&y1.delays, &y2.delays));
    assert_eq!(y1.delays[0], 1);
    assert_eq!(y3.delays[0], 3);
    let checks = &d.timing_checks;
    assert_eq!(checks.len(), 3);
    assert!(Arc::ptr_eq(&checks[0].check, &checks[2].check));
    assert!(Arc::ptr_eq(&checks[0].consts, &checks[1].consts));
    assert_eq!(checks[2].consts[2], Some(3));
}

#[test]
fn an_expression_reads_in_the_scope_of_its_instance() {
    let d = elaborate();
    let cond = |y| text(path(&d, y).cond.as_ref().unwrap());
    assert!(cond("u1.y").contains("\"u1.en\""), "{}", cond("u1.y"));
    assert!(cond("u2.y").contains("\"u2.en\""), "{}", cond("u2.y"));
    let scopes: Vec<&str> = d.timing_checks.iter().map(|t| &*t.site.scope).collect();
    assert_eq!(scopes, ["u1", "u2", "u3"]);
    let check = text(&d.timing_checks[1].cond(1).unwrap());
    assert!(check.contains("\"u2.en\""), "{check}");
}

fn write<T: serde::Serialize>(value: &T) -> Vec<u8> {
    bincode::serde::encode_to_vec(value, bincode::config::standard()).unwrap()
}

fn read_back<T: serde::de::DeserializeOwned>(bytes: &[u8]) -> T {
    bincode::serde::decode_from_slice(bytes, bincode::config::standard())
        .unwrap()
        .0
}

#[test]
fn a_cached_design_keeps_its_paths_and_checks() {
    let d = elaborate();
    let paths = write(path(&d, "u2.y"));
    let read: ModulePath = read_back(&paths);
    assert_eq!(read.srcs, path(&d, "u2.y").srcs);
    assert_eq!(text(read.cond.as_ref().unwrap()), text(path(&d, "u2.y").cond.as_ref().unwrap()));
    // What is read back is written the same again.
    assert_eq!(write(&read), paths);
    let checks = write(&d.timing_checks);
    let read: Vec<xezim_core::elaborate::TimingCheckInstance> =
        read_back(&checks);
    assert_eq!(write(&read), checks);
    assert_eq!(&*read[1].site.scope, "u2");
}
