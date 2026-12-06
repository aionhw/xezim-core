use super::*;

use crate::ast::types::TypeName;
pub(super) fn get_type_name(dt: &DataType) -> Option<String> {
    match dt {
        DataType::Real { kind: crate::ast::types::RealType::ShortReal, .. } => Some("shortreal".into()),
        DataType::TypeReference { name, .. } => Some(name.name.name.clone()),
        DataType::Interface { name, .. } => Some(name.name.clone()),
        _ => None,
    }
}

pub(crate) fn dpi_proto_sv_name(proto: &DPIProto) -> String {
    match proto {
        DPIProto::Function(fd) => fd.name.name.name.clone(),
        DPIProto::Task(td) => td.name.name.name.clone(),
    }
}

pub(crate) fn dpi_type_references_type(dt: &DataType) -> bool {
    dpi_type_has_reference(dt, &|_| true)
}

pub(super) fn dpi_type_has_reference(dt: &DataType, matches: &impl Fn(&TypeName) -> bool) -> bool {
    match dt {
        DataType::TypeReference { name, .. } => matches(name),
        DataType::Struct(s) => s
            .members
            .iter()
            .any(|m| dpi_type_has_reference(&m.data_type, matches)),
        DataType::Enum(e) => e
            .base_type
            .as_ref()
            .is_some_and(|dt| dpi_type_has_reference(dt, matches)),
        _ => false,
    }
}

pub(crate) fn dpi_ports_reference_type(ports: &[FunctionPort]) -> bool {
    ports.iter().any(|p| dpi_type_references_type(&p.data_type))
}

pub(crate) fn dpi_proto_references_type(proto: &DPIProto) -> bool {
    match proto {
        DPIProto::Function(f) => {
            dpi_type_references_type(&f.return_type) || dpi_ports_reference_type(&f.ports)
        }
        DPIProto::Task(t) => dpi_ports_reference_type(&t.ports),
    }
}

fn dpi_has_array_member(dt: &DataType, elab: &ElaboratedModule, depth: u32) -> bool {
    depth < 32
        && !elab.typedef_unpacked_dims.is_empty()
        && matches!(resolve_typedef_chain(dt, &elab.typedef_types), DataType::Struct(s)
        if !s.packed && s.members.iter().any(|m| {
            typedef_array_dims(&m.data_type, elab).is_some()
                || dpi_has_array_member(&m.data_type, elab, depth + 1)
        }))
}

pub(crate) fn fixed_unit_dpi_dims(
    elab: &ElaboratedModule,
    unit_types: &HashSet<String>,
) -> HashMap<String, Vec<UnpackedDimension>> {
    elab.typedef_unpacked_dims
        .iter()
        .filter(|(name, _)| unit_types.contains(*name))
        .filter_map(|(name, dims)| {
            let folded = fold_unpacked_dims(dims, &elab.parameters, &elab.typedef_types);
            folded
                .iter()
                .all(|d| match d {
                    UnpackedDimension::Expression { expr, .. } => {
                        matches!(expr.kind, ExprKind::Number(_))
                            && const_eval_i64_with_params(expr, None).is_some_and(|n| n > 0)
                    }
                    UnpackedDimension::Range { left, right, .. } => {
                        matches!(left.kind, ExprKind::Number(_))
                            && matches!(right.kind, ExprKind::Number(_))
                    }
                    _ => false,
                })
                .then(|| (format!("$unit::{name}"), folded))
        })
        .collect()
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
    let c_name = e.c_name.clone().unwrap_or_else(|| name.clone());
    register_dpi_export_key(e, name, c_name, elab);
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
    let c_name = e.c_name.clone().unwrap_or(sv);
    register_dpi_export_key(e, name, c_name, elab);
}

fn register_dpi_export_key(
    e: &DPIExport,
    name: String,
    c_name: String,
    elab: &mut ElaboratedModule,
) {
    if elab.dpi_exports.contains(&name) {
        return;
    }
    if e.compilation_unit {
        let ports = match &e.proto {
            DPIProto::Function(f) => &f.ports,
            DPIProto::Task(t) => &t.ports,
        };
        if !ports.is_empty() {
            elab.dpi_export_ports.insert(name.clone(), ports.clone());
        }
    }
    elab.dpi_exports.push(name);
    elab.dpi_export_c_names.push(c_name);
}

/// §6.18, §7.4.2, §35.5.6: use the same typedef dimensions as a
/// declaration in this scope. The declarator supplies the outer dimensions.
pub(crate) fn lower_dpi_ports(
    ports: &mut [FunctionPort],
    elab: &ElaboratedModule,
    params: &HashMap<String, Value>,
    unit_types: Option<&HashSet<String>>,
) -> bool {
    let mut changed = false;
    for p in ports {
        changed |= lower_dpi_port(p, &p.data_type.clone(), elab, params, unit_types);
    }
    changed
}

pub(super) fn lower_dpi_port(
    port: &mut FunctionPort,
    declared_type: &DataType,
    elab: &ElaboratedModule,
    params: &HashMap<String, Value>,
    unit_types: Option<&HashSet<String>>,
) -> bool {
    // A borrowed slice means the typedef contributed no unpacked dimensions.
    let std::borrow::Cow::Owned(dims) =
        struct_member_dims(declared_type, &port.dimensions, &elab.typedef_unpacked_dims)
    else {
        // §6.18, H.7.8: a scalar struct can still carry an array through
        // a member typedef. Keep its declaring scope for the member ABI.
        if dpi_has_array_member(declared_type, elab, 0) {
            port.data_type = scope_unit_dpi_type(declared_type, unit_types);
            return true;
        }
        return false;
    };
    let Some(mut element) = bare_typedef_step(declared_type, &elab.typedef_types) else {
        return false;
    };
    // Instance typedefs can retain links after their dimensions are combined.
    // Skip those links without expanding the leaf struct's member typedefs.
    for _ in 0..32 {
        if typedef_array_dims(&element, elab).is_none() {
            break;
        }
        let Some(next) = bare_typedef_step(&element, &elab.typedef_types) else {
            break;
        };
        element = next;
    }
    let resolved = resolve_typedef_chain(&element, &elab.typedef_types);
    // Keep the aggregate's scoped key for field access in exported bodies.
    port.data_type = if matches!(resolved, DataType::Struct(_) | DataType::Enum(_))
        && typedef_array_dims(&element, elab).is_none()
    {
        scope_unit_dpi_type(&element, unit_types)
    } else {
        inline_body_typedefs(&element, &elab.typedef_types).unwrap_or_else(|| resolved.clone())
    };
    lsdd_data_type(&mut port.data_type, params);
    port.dimensions = normalize_unpacked_dims(&dims, params, &elab.typedef_types);
    for dim in &mut port.dimensions {
        match dim {
            UnpackedDimension::Expression { expr, .. } => lsdd_expr(expr, params),
            UnpackedDimension::Range { left, right, .. } => {
                lsdd_expr(left, params);
                lsdd_expr(right, params);
            }
            _ => {}
        }
    }
    true
}

fn scope_unit_dpi_type(dt: &DataType, unit_types: Option<&HashSet<String>>) -> DataType {
    match unit_types {
        Some(names) => scope_local_typerefs(dt, &names.iter().cloned().collect(), "$unit::"),
        None => dt.clone(),
    }
}

pub(crate) fn check_dpi_result(
    name: &str,
    dt: &DataType,
    elab: &ElaboratedModule,
) -> Result<(), String> {
    if typedef_array_dims(dt, elab).is_some() {
        return Err(format!(
            "DPI function '{name}' cannot return an unpacked array (§35.5.5)"
        ));
    }
    Ok(())
}

pub(crate) fn lower_dpi_proto(
    proto: &mut DPIProto,
    elab: &ElaboratedModule,
    unit_types: Option<&HashSet<String>>,
) -> Result<(), String> {
    if let DPIProto::Function(f) = proto {
        check_dpi_result(&f.name.name.name, &f.return_type, elab)?;
    }
    lower_dpi_ports(proto.ports_mut(), elab, &elab.parameters, unit_types);
    Ok(())
}

/// Export declarations name a separately declared function or task. Its
/// signature is available after the scope has registered its subroutines.
pub(super) fn lower_dpi_exports(
    elab: &mut ElaboratedModule,
    first: usize,
    unit_exports: &HashSet<String>,
    instance_params: Option<&HashMap<String, Value>>,
) -> Result<(), String> {
    for i in first..elab.dpi_exports.len() {
        let key = elab.dpi_exports[i].clone();
        if unit_exports.contains(&key) {
            continue;
        }
        let ports = if let Some(f) = elab.functions.get(&key) {
            check_dpi_result(&key, &f.return_type, elab)?;
            &f.ports
        } else if let Some(t) = elab.tasks.get(&key) {
            &t.ports
        } else {
            continue;
        };
        if dpi_ports_reference_type(ports) {
            let mut ports = ports.clone();
            if lower_dpi_ports(
                &mut ports,
                elab,
                instance_params.unwrap_or(&elab.parameters),
                None,
            ) {
                elab.dpi_export_ports.insert(key, ports);
            }
        }
    }
    Ok(())
}

/// `pkg`: the package the declaration is in, None for any other scope.
pub(super) fn register_dpi_import(
    di: &DPIImport,
    elab: &mut ElaboratedModule,
    pkg: Option<&str>,
) -> Result<(), String> {
    register_scoped_dpi_import(di, elab, pkg, |proto, elab| {
        lower_dpi_proto(proto, elab, None)
    })
}

pub(super) fn register_scoped_dpi_import(
    di: &DPIImport,
    elab: &mut ElaboratedModule,
    pkg: Option<&str>,
    lower: impl FnOnce(&mut DPIProto, &ElaboratedModule) -> Result<(), String>,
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
    let mut proto = di.proto.clone();
    if !di.compilation_unit {
        if let Some(scoped) = &di.generated_proto {
            let mut scoped = scoped.as_ref().clone();
            lower(&mut scoped, elab)?;
            for (original, resolved) in proto.ports_mut().iter_mut().zip(scoped.ports_mut()) {
                if resolved.dimensions.len() > original.dimensions.len()
                    || dpi_has_array_member(&resolved.data_type, elab, 0)
                {
                    std::mem::swap(original, resolved);
                }
            }
        } else {
            lower(&mut proto, elab)?;
        }
    }
    let spec = DpiImportSpec {
        c_name,
        property: di.property,
        proto,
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
