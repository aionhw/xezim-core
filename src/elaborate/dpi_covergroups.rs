use super::*;

pub(super) fn get_type_name(dt: &DataType) -> Option<String> {
    match dt {
        DataType::Real { kind: crate::ast::types::RealType::ShortReal, .. } => Some("shortreal".into()),
        DataType::TypeReference { name, .. } => Some(name.name.name.clone()),
        DataType::Interface { name, .. } => Some(name.name.clone()),
        _ => None,
    }
}

pub(super) fn dpi_proto_sv_name(proto: &DPIProto) -> String {
    match proto {
        DPIProto::Function(fd) => fd.name.name.name.clone(),
        DPIProto::Task(td) => td.name.name.name.clone(),
    }
}

/// §19.3: a covergroup declared inside a class body is a type of that
/// class. Register it under its bare name (the property's declared type,
/// what `cg = new` resolves) and under `Class::cg` (what disambiguates two
/// classes that both declare a `cg`). The bare key keeps the FIRST
/// definition; the qualified key is exact.
pub(super) fn register_class_covergroups(c: &ClassDeclaration, elab: &mut ElaboratedModule) {
    for item in &c.items {
        if let ClassItem::Covergroup(cg) = item {
            elab.covergroups
                .entry(cg.name.name.clone())
                .or_insert_with(|| cg.as_ref().clone());
            elab.covergroups.insert(
                format!("{}::{}", c.name.name, cg.name.name),
                cg.as_ref().clone(),
            );
        }
    }
}

/// §19.3: a covergroup declared in a package, under its bare name (what an
/// importing scope's `cg c = new;` resolves; the first package wins) and
/// under `pkg::cg`.
pub(super) fn register_package_covergroup(
    pkg: &str,
    cg: &CovergroupDeclaration,
    elab: &mut ElaboratedModule,
) {
    elab.covergroups
        .entry(cg.name.name.clone())
        .or_insert_with(|| cg.clone());
    elab.covergroups
        .insert(format!("{}::{}", pkg, cg.name.name), cg.clone());
}

/// §35.5.4 `export "DPI-C" [c_name =] task|function sv_name;` — record the
/// SV subroutine and the C linkage name the loaded library will call.
pub(super) fn register_dpi_export(e: &crate::ast::decl::DPIExport, elab: &mut ElaboratedModule) {
    let name = dpi_proto_sv_name(&e.proto);
    if elab.dpi_exports.contains(&name) {
        return;
    }
    let c_name = e.c_name.clone().unwrap_or_else(|| name.clone());
    elab.dpi_exports.push(name);
    elab.dpi_export_c_names.push(c_name);
}

/// `register_dpi_export` for an export inside an instantiated module: the SV
/// subroutine is the instance's (`u_a.sv_fn`, as the instance's subroutines
/// are registered), the C linkage name stays the declared one, so several
/// entries can share a C name — one per instance.
pub(super) fn register_instance_dpi_export(
    e: &crate::ast::decl::DPIExport,
    inst_prefix: &str,
    elab: &mut ElaboratedModule,
) {
    let sv = dpi_proto_sv_name(&e.proto);
    let name = cat2(inst_prefix, &sv);
    if elab.dpi_exports.contains(&name) {
        return;
    }
    let c_name = e.c_name.clone().unwrap_or(sv);
    elab.dpi_exports.push(name);
    elab.dpi_export_c_names.push(c_name);
}

/// Look up a typedef's underlying `DataType` and any unpacked dimensions in
/// the declaring scope (`pkg::name` first when declared inside a package,
/// otherwise scoped/bare lookup in `elab`).
fn lookup_dpi_typedef<'a>(
    name: &crate::ast::types::TypeName,
    pkg: Option<&str>,
    elab: &'a ElaboratedModule,
) -> (Option<&'a DataType>, Option<&'a [UnpackedDimension]>) {
    if !name.scopes.is_empty() {
        let q = name.qualified();
        if elab.typedef_types.contains_key(&q) || elab.typedef_unpacked_dims.contains_key(&q) {
            return (
                elab.typedef_types.get(&q),
                elab.typedef_unpacked_dims.get(&q).map(Vec::as_slice),
            );
        }
    } else if let Some(p) = pkg {
        let q = format!("{p}::{}", name.name.name);
        if elab.typedef_types.contains_key(&q) || elab.typedef_unpacked_dims.contains_key(&q) {
            return (
                elab.typedef_types.get(&q),
                elab.typedef_unpacked_dims.get(&q).map(Vec::as_slice),
            );
        }
    }
    let dt = lookup_scoped_type(name, &elab.typedef_types);
    let dims = lookup_scoped_type(name, &elab.typedef_unpacked_dims).map(Vec::as_slice);
    (dt, dims)
}

/// §6.18, §7.4.2, §35.5.6 (#1852): lower a DPI formal/member type and its
/// unpacked dimensions against the declaring scope's typedef tables so later
/// homonymous typedefs in other scopes cannot hijack the DPI ABI, and carry
/// typedef unpacked dimensions onto both formals and unpacked-struct members
/// (outermost formal/member dimensions first, typedef dimensions innermost).
pub(super) fn lower_dpi_type_and_dims(
    dt: &DataType,
    dims: &[UnpackedDimension],
    pkg: Option<&str>,
    elab: &ElaboratedModule,
) -> (DataType, Vec<UnpackedDimension>) {
    let mut cur = dt.clone();
    let mut all_dims: Vec<UnpackedDimension> = dims.to_vec();
    for _ in 0..32 {
        let DataType::TypeReference {
            ref name,
            dimensions: ref tr_dims,
            ..
        } = cur
        else {
            break;
        };
        if !tr_dims.is_empty() {
            break;
        }
        let (next_dt, next_dims) = lookup_dpi_typedef(name, pkg, elab);
        if let Some(nd) = next_dims {
            all_dims.extend(nd.iter().cloned());
        }
        match next_dt {
            Some(ndt) => cur = ndt.clone(),
            None => break,
        }
    }
    if let DataType::Struct(mut su) = cur {
        for m in &mut su.members {
            let (m_dt, m_td_dims) = lower_dpi_type_and_dims(&m.data_type, &[], pkg, elab);
            m.data_type = m_dt;
            if !m_td_dims.is_empty() {
                for d in &mut m.declarators {
                    d.dimensions.extend(m_td_dims.iter().cloned());
                }
            }
        }
        cur = DataType::Struct(su);
    }
    (cur, all_dims)
}

/// Lower a DPI-exported function's formal ports and return type against its
/// declaring scope's typedefs (#1852).
pub(super) fn lower_dpi_function_sig(
    fd: &FunctionDeclaration,
    pkg: Option<&str>,
    elab: &ElaboratedModule,
) -> FunctionDeclaration {
    let mut out = fd.clone();
    for p in &mut out.ports {
        let (dt, dims) = lower_dpi_type_and_dims(&p.data_type, &p.dimensions, pkg, elab);
        p.data_type = dt;
        p.dimensions = dims;
    }
    let (ret_dt, ret_dims) = lower_dpi_type_and_dims(&out.return_type, &[], pkg, elab);
    if ret_dims.is_empty() {
        out.return_type = ret_dt;
    } else if let DataType::TypeReference { name, .. } = &mut out.return_type {
        name.scopes.clear();
        name.name.name = "__xz_dpi_unpacked_array_return__".to_string();
    }
    out
}

/// Lower a DPI-exported task's formal ports against its declaring scope's
/// typedefs (#1852).
pub(super) fn lower_dpi_task_sig(
    td: &TaskDeclaration,
    pkg: Option<&str>,
    elab: &ElaboratedModule,
) -> TaskDeclaration {
    let mut out = td.clone();
    for p in &mut out.ports {
        let (dt, dims) = lower_dpi_type_and_dims(&p.data_type, &p.dimensions, pkg, elab);
        p.data_type = dt;
        p.dimensions = dims;
    }
    out
}

/// Lower every formal and return type of a DPI prototype in its declaring scope.
fn lower_dpi_proto(proto: &DPIProto, pkg: Option<&str>, elab: &ElaboratedModule) -> DPIProto {
    let mut out = proto.clone();
    let lower_ports = |ports: &mut [FunctionPort]| {
        for p in ports {
            let (dt, dims) = lower_dpi_type_and_dims(&p.data_type, &p.dimensions, pkg, elab);
            p.data_type = dt;
            p.dimensions = dims;
        }
    };
    match &mut out {
        DPIProto::Function(fd) => {
            lower_ports(&mut fd.ports);
            let (ret_dt, ret_dims) = lower_dpi_type_and_dims(&fd.return_type, &[], pkg, elab);
            if ret_dims.is_empty() {
                fd.return_type = ret_dt;
            } else if let DataType::TypeReference { name, .. } = &mut fd.return_type {
                // §35.5.5: unpacked-array return types are illegal on DPI
                // functions; mark with an unresolvable sentinel so a later
                // homonymous scalar typedef cannot make it bind.
                name.scopes.clear();
                name.name.name = "__xz_dpi_unpacked_array_return__".to_string();
            }
        }
        DPIProto::Task(td) => {
            lower_ports(&mut td.ports);
        }
    }
    out
}

/// `pkg`: the package the declaration is in, None for any other scope.
pub(super) fn register_dpi_import(
    di: &DPIImport,
    elab: &mut ElaboratedModule,
    pkg: Option<&str>,
) -> Result<(), String> {
    let sv_name = dpi_proto_sv_name(&di.proto);
    // §26.3 / §35.5.4: the SV declaration belongs to its package; the
    // optional C identifier is a separate linkage name.
    let key = pkg.map_or_else(|| sv_name.clone(), |p| format!("{p}::{sv_name}"));
    let c_name = di.c_name.clone().unwrap_or_else(|| sv_name.clone());
    // A design declaration shadows the compatibility alias of a package
    // declaration. The package's qualified entry remains available.
    if pkg.is_none()
        && !elab.dpi_import_in_design.contains(&sv_name)
        && elab.dpi_import_pkg.remove(&sv_name).is_some()
    {
        elab.dpi_imports.remove(&sv_name);
    }
    if let Some(existing) = elab.dpi_imports.get(&key) {
        if existing.c_name == c_name && existing.property == di.property {
            return Ok(());
        }
        return Err(format!(
            "Conflicting DPI import declaration '{}': already imported as \
             (c=\"{}\", {:?}), redeclared as (c=\"{}\", {:?})",
            key, existing.c_name, existing.property, c_name, di.property
        ));
    }
    let lowered_proto = lower_dpi_proto(&di.proto, pkg, elab);
    let spec = DpiImportSpec {
        c_name,
        property: di.property,
        proto: lowered_proto,
    };
    elab.dpi_imports.insert(key.clone(), spec.clone());
    match pkg {
        Some(p) => {
            elab.dpi_import_pkg.insert(key, p.to_string());
            if !elab.dpi_imports.contains_key(&sv_name) {
                elab.dpi_imports.insert(sv_name.clone(), spec);
                elab.dpi_import_pkg.insert(sv_name, p.to_string());
            }
        }
        None => {
            elab.dpi_import_in_design.insert(sv_name);
        }
    }
    Ok(())
}
