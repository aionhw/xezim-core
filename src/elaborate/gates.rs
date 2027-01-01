use super::*;

/// Build a high-impedance (`'z`) literal expression for tristate gate models.
/// `'0` / `'1` — an unbased-unsized fill, which replicates to the consuming
/// width. Used as the implicit weak driver of a tri0/tri1 net (§6.6.3).
pub(super) fn make_fill_expr(one: bool, span: Span) -> Expression {
    Expression::new(
        ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::UnbasedUnsized(if one {
            '1'
        } else {
            '0'
        }))),
        span,
    )
}

pub(super) fn make_z_expr(span: Span) -> Expression {
    Expression::new(
        ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::UnbasedUnsized('z'))),
        span,
    )
}

/// `cond ? then : 'z` — the canonical enabled-output / tristate shape used by
/// `bufif`/`notif` and the MOS/switch primitives.
pub(super) fn make_tristate(cond: Expression, then_e: Expression, span: Span) -> Expression {
    Expression::new(
        ExprKind::Conditional {
            condition: Box::new(cond),
            then_expr: Box::new(then_e),
            else_expr: Box::new(make_z_expr(span)),
        },
        span,
    )
}

pub(super) fn gate_inst_to_assign_pairs(gi: &GateInstantiation) -> Vec<(Expression, Expression)> {
    let mut pairs = Vec::new();
    for inst in &gi.instances {
        // §28 pull gates: `pullup (net)` / `pulldown (net)` — single terminal
        // tied to a constant. Handled before the 2-terminal guard.
        match gi.gate_type {
            GateType::Pullup | GateType::Pulldown => {
                if let Some(net) = inst.terminals.first() {
                    let v = if matches!(gi.gate_type, GateType::Pullup) {
                        '1'
                    } else {
                        '0'
                    };
                    let lit = Expression::new(
                        ExprKind::Number(Box::new(crate::ast::expr::NumberLiteral::UnbasedUnsized(v))),
                        net.span,
                    );
                    // §28.4: pullup/pulldown are WEAK (pull strength). Tag the
                    // driver so multi-driver resolution lets a strong driver win
                    // and only falls back to the pull where the net is otherwise
                    // z. A lone pull driver evaluates to its value ($__pull is
                    // identity in the simulator).
                    let weak = if let Some(strength) = gi.strength {
                        drive_with_strength(lit, strength)
                    } else {
                        let code = strength_code_literal(5 * 8 + 5, net.span);
                        make_syscall("$__pull", vec![lit, code], net.span)
                    };
                    pairs.push((net.clone(), weak));
                }
                continue;
            }
            _ => {}
        }
        if inst.terminals.len() < 2 {
            continue;
        }
        let out = inst.terminals[0].clone();
        let in1 = inst.terminals[1].clone();
        let sp = out.span;
        match gi.gate_type {
            // §28 tristate buffers/inverters: `bufif1(out,in,ctl)` etc.
            GateType::Bufif1 | GateType::Bufif0 | GateType::Notif1 | GateType::Notif0
                if inst.terminals.len() >= 3 =>
            {
                let ctl = inst.terminals[2].clone();
                // §28.4 Table 28-5: a bufif with a `z` data input drives `x`
                // (the gate is a buffer, not a switch). `d ^ '0` maps z to x
                // and passes 0, 1 and x unchanged; notif's `~d` already does.
                let data = if matches!(gi.gate_type, GateType::Notif0 | GateType::Notif1) {
                    Expression::new(
                        ExprKind::Unary {
                            op: UnaryOp::BitNot,
                            operand: Box::new(in1),
                        },
                        sp,
                    )
                } else {
                    Expression::new(
                        ExprKind::Binary {
                            op: BinaryOp::BitXor,
                            left: Box::new(in1),
                            right: Box::new(make_fill_expr(false, sp)),
                        },
                        sp,
                    )
                };
                let active_high = matches!(gi.gate_type, GateType::Bufif1 | GateType::Notif1);
                let cond = if active_high {
                    ctl
                } else {
                    Expression::new(
                        ExprKind::Unary {
                            op: UnaryOp::LogNot,
                            operand: Box::new(ctl),
                        },
                        sp,
                    )
                };
                pairs.push((out, make_tristate(cond, data, sp)));
            }
            // §28 MOS switches: `nmos(out,data,ctl)` conducts on ctl, `pmos` on !ctl.
            GateType::Nmos | GateType::Rnmos | GateType::Pmos | GateType::Rpmos
                if inst.terminals.len() >= 3 =>
            {
                let ctl = inst.terminals[2].clone();
                let active_high = matches!(gi.gate_type, GateType::Nmos | GateType::Rnmos);
                let cond = if active_high {
                    ctl
                } else {
                    Expression::new(
                        ExprKind::Unary {
                            op: UnaryOp::LogNot,
                            operand: Box::new(ctl),
                        },
                        sp,
                    )
                };
                // §28.13/§28.14: the output carries the data terminal's
                // strength (supply reduced to strong, or Table 28-8 for a
                // resistive switch). That strength is only known once every
                // driver of the data net is in hand, so tag the pair for
                // `resolve_mos_strengths` with the data terminal itself.
                let marker = if matches!(gi.gate_type, GateType::Rnmos | GateType::Rpmos) {
                    "$__rmos"
                } else {
                    "$__mos"
                };
                let data = in1.clone();
                pairs.push((
                    out,
                    make_syscall(marker, vec![make_tristate(cond, in1, sp), data], sp),
                ));
            }
            // §28 CMOS: `cmos(out,data,nctl,pctl)` — conducts when nctl|!pctl.
            GateType::Cmos | GateType::Rcmos if inst.terminals.len() >= 4 => {
                let nctl = inst.terminals[2].clone();
                let pctl = inst.terminals[3].clone();
                let pnot = Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::LogNot,
                        operand: Box::new(pctl),
                    },
                    sp,
                );
                let cond = Expression::new(
                    ExprKind::Binary {
                        op: BinaryOp::LogOr,
                        left: Box::new(nctl),
                        right: Box::new(pnot),
                    },
                    sp,
                );
                let marker = if matches!(gi.gate_type, GateType::Rcmos) {
                    "$__rmos"
                } else {
                    "$__mos"
                };
                let data = in1.clone();
                pairs.push((
                    out,
                    make_syscall(marker, vec![make_tristate(cond, in1, sp), data], sp),
                ));
            }
            // §28.8 bidirectional switches are not one-directional assigns.
            // They are recorded and resolved against each terminal's own
            // drivers by `resolve_bidirectional_switches`.
            GateType::Tran | GateType::Rtran => {}
            GateType::Tranif1 | GateType::Rtranif1 | GateType::Tranif0 | GateType::Rtranif0 => {}
            GateType::And => {
                let mut rhs = in1;
                for i in 2..inst.terminals.len() {
                    rhs = Expression::new(
                        ExprKind::Binary {
                            op: BinaryOp::BitAnd,
                            left: Box::new(rhs),
                            right: Box::new(inst.terminals[i].clone()),
                        },
                        out.span,
                    );
                }
                pairs.push((out, rhs));
            }
            GateType::Or => {
                let mut rhs = in1;
                for i in 2..inst.terminals.len() {
                    rhs = Expression::new(
                        ExprKind::Binary {
                            op: BinaryOp::BitOr,
                            left: Box::new(rhs),
                            right: Box::new(inst.terminals[i].clone()),
                        },
                        out.span,
                    );
                }
                pairs.push((out, rhs));
            }
            GateType::Xor => {
                let mut rhs = in1;
                for i in 2..inst.terminals.len() {
                    rhs = Expression::new(
                        ExprKind::Binary {
                            op: BinaryOp::BitXor,
                            left: Box::new(rhs),
                            right: Box::new(inst.terminals[i].clone()),
                        },
                        out.span,
                    );
                }
                pairs.push((out, rhs));
            }
            GateType::Nand => {
                let mut rhs = in1;
                for i in 2..inst.terminals.len() {
                    rhs = Expression::new(
                        ExprKind::Binary {
                            op: BinaryOp::BitAnd,
                            left: Box::new(rhs),
                            right: Box::new(inst.terminals[i].clone()),
                        },
                        out.span,
                    );
                }
                rhs = Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::BitNot,
                        operand: Box::new(rhs),
                    },
                    out.span,
                );
                pairs.push((out, rhs));
            }
            GateType::Nor => {
                let mut rhs = in1;
                for i in 2..inst.terminals.len() {
                    rhs = Expression::new(
                        ExprKind::Binary {
                            op: BinaryOp::BitOr,
                            left: Box::new(rhs),
                            right: Box::new(inst.terminals[i].clone()),
                        },
                        out.span,
                    );
                }
                rhs = Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::BitNot,
                        operand: Box::new(rhs),
                    },
                    out.span,
                );
                pairs.push((out, rhs));
            }
            GateType::Xnor => {
                let mut rhs = in1;
                for i in 2..inst.terminals.len() {
                    rhs = Expression::new(
                        ExprKind::Binary {
                            op: BinaryOp::BitXor,
                            left: Box::new(rhs),
                            right: Box::new(inst.terminals[i].clone()),
                        },
                        out.span,
                    );
                }
                rhs = Expression::new(
                    ExprKind::Unary {
                        op: UnaryOp::BitNot,
                        operand: Box::new(rhs),
                    },
                    out.span,
                );
                pairs.push((out, rhs));
            }
            // §28.4: `buf` and `not` have one or more outputs and one input,
            // the last terminal (`buf (o1, o2, i);`).
            GateType::Not => {
                let (input, outs) = inst.terminals.split_last().unwrap_or((&in1, &[]));
                for o in outs {
                    let rhs = Expression::new(
                        ExprKind::Unary {
                            op: UnaryOp::BitNot,
                            operand: Box::new(input.clone()),
                        },
                        o.span,
                    );
                    pairs.push((o.clone(), rhs));
                }
            }
            GateType::Buf => {
                let (input, outs) = inst.terminals.split_last().unwrap_or((&in1, &[]));
                for o in outs {
                    // §28.5 Table 28-4: a `buf` with a `z` input drives `x`
                    // (the gate is a buffer, not a switch). `i ^ '0` maps z
                    // to x and passes 0, 1 and x unchanged, as in the bufif
                    // arm above; `not`'s `~i` already does.
                    let rhs = Expression::new(
                        ExprKind::Binary {
                            op: BinaryOp::BitXor,
                            left: Box::new(input.clone()),
                            right: Box::new(make_fill_expr(false, o.span)),
                        },
                        o.span,
                    );
                    pairs.push((o.clone(), rhs));
                }
            }
            _ => {}
        }
    }
    if let Some(strength) = gi.strength
        && !matches!(gi.gate_type, GateType::Pullup | GateType::Pulldown)
    {
        for (_, rhs) in &mut pairs {
            *rhs = drive_with_strength(rhs.clone(), strength);
        }
    }
    pairs
}

/// LRM §17.2 checker port substitution helper. Substitutes formal
/// names with actual expressions in a ModuleItem. Reuses
/// `rewrite_stmt` / `rewrite_expr` with an empty prefix and no
/// interface map. Only handles the item shapes a checker body can
/// realistically contain (initial/always/assertion/etc.).
pub(super) fn rewrite_module_item_subst(
    item: &ModuleItem,
    subst: &HashMap<String, Expression>,
) -> ModuleItem {
    let empty: std::collections::HashSet<String> = std::collections::HashSet::new();
    let empty_iface: HashMap<String, String> = HashMap::default();
    match item {
        ModuleItem::InitialConstruct(ic) => {
            let mut new_ic = ic.clone();
            new_ic.stmt = rewrite_stmt(&ic.stmt, "", subst, &empty, &empty_iface);
            ModuleItem::InitialConstruct(new_ic)
        }
        ModuleItem::AlwaysConstruct(ac) => {
            let mut new_ac = ac.clone();
            new_ac.stmt = rewrite_stmt(&ac.stmt, "", subst, &empty, &empty_iface);
            ModuleItem::AlwaysConstruct(new_ac)
        }
        ModuleItem::AssertionItem(a) => {
            let mut new_a = a.clone();
            new_a.expr = rewrite_expr(&a.expr, "", subst, &empty, &empty_iface);
            if let Some(act) = &a.action {
                new_a.action = Some(Box::new(rewrite_stmt(act, "", subst, &empty, &empty_iface)));
            }
            if let Some(ea) = &a.else_action {
                new_a.else_action =
                    Some(Box::new(rewrite_stmt(ea, "", subst, &empty, &empty_iface)));
            }
            ModuleItem::AssertionItem(new_a)
        }
        // §17.2/§18.3: a class in the checker body reads the formals from
        // its constraints, property initializers and method bodies; without
        // substitution the constraint named the formal itself, which no
        // enclosing scope declares.
        ModuleItem::ClassDeclaration(cd) => {
            let mut new_cd = cd.as_ref().clone();
            subst_checker_class(&mut new_cd, subst);
            ModuleItem::ClassDeclaration(Box::new(new_cd))
        }
        // Other item kinds are passed through unchanged — extending
        // this map is straightforward when a real testbench needs it.
        other => other.clone(),
    }
}

/// Checker-formal substitution inside a class declaration (see
/// `rewrite_module_item_subst`).
fn subst_checker_class(
    c: &mut crate::ast::decl::ClassDeclaration,
    subst: &HashMap<String, Expression>,
) {
    use crate::ast::decl::{ClassItem, ClassMethodKind};
    let empty: std::collections::HashSet<String> = std::collections::HashSet::new();
    let empty_iface: HashMap<String, String> = HashMap::default();
    for item in &mut c.items {
        match item {
            ClassItem::Constraint(k) => {
                let k = std::sync::Arc::make_mut(k);
                k.items = k
                    .items
                    .iter()
                    .map(|i| rewrite_constraint_item(i, "", subst, &empty, &empty_iface))
                    .collect();
            }
            ClassItem::Property(pr) => {
                for d in &mut pr.declarators {
                    if let Some(init) = &d.init {
                        d.init = Some(Box::new(rewrite_expr(
                            init,
                            "",
                            subst,
                            &empty,
                            &empty_iface,
                        )));
                    }
                }
            }
            ClassItem::Method(m) => {
                let (ports, items) = match &mut m.kind {
                    ClassMethodKind::Function(f)
                    | ClassMethodKind::Extern(f)
                    | ClassMethodKind::PureVirtual(f) => (&f.ports, &mut f.items),
                    ClassMethodKind::Task(t) => (&t.ports, &mut t.items),
                };
                // A formal or local of the method hides the checker's.
                let locals: std::collections::HashSet<String> =
                    ports.iter().map(|p| p.name.name.clone()).collect();
                *items = items
                    .iter()
                    .map(|st| rewrite_stmt(st, "", subst, &locals, &empty_iface))
                    .collect::<Vec<_>>()
                    .into();
            }
            ClassItem::Class(inner) => subst_checker_class(inner, subst),
            _ => {}
        }
    }
}

/// Flat dotted name of an identifier expression. A hierarchical reference may
/// parse as an `Ident` with several path segments OR as a `MemberAccess` chain
/// (`top.inst.net`), so fold both shapes.
pub(super) fn ident_flat_name(e: &Expression) -> Option<String> {
    match &e.kind {
        ExprKind::Ident(bx_ident) if (&**bx_ident).path.iter().all(|s| s.selects.is_empty()) => { let h = &**bx_ident; Some(
            h.path
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join("."),
        ) },
        ExprKind::MemberAccess(bx_member_access) => {let (expr, member) = (&bx_member_access.expr, &bx_member_access.member);
            Some(format!("{}.{}", ident_flat_name(expr)?, member.name))
        }
        _ => None,
    }
}

/// §10.3: every net/variable a continuous-assign LHS drives, as flat
/// names — through a concatenation and through bit/part selects, so the
/// §10.3.3/§10.3.4 legality checks see `assign (strong0, weak1) {a, b} = …`
/// and `assign (strong0, weak1) a[0] = …`, not only a plain identifier.
pub(super) fn cont_assign_lhs_names(e: &Expression) -> Vec<String> {
    fn walk(e: &Expression, out: &mut Vec<String>) {
        match &e.kind {
            ExprKind::Concatenation(parts) => {
                for part in parts {
                    walk(part, out);
                }
            }
            ExprKind::Replication(rep) => {
                for part in &rep.exprs {
                    walk(part, out);
                }
            }
            ExprKind::Index { expr, .. } => walk(expr, out),
            ExprKind::RangeSelect(sel) => walk(&sel.expr, out),
            ExprKind::Paren(inner) => walk(inner, out),
            _ => {
                if let Some(n) = ident_flat_name(e) {
                    out.push(n);
                }
            }
        }
    }
    let mut out = Vec::new();
    walk(e, &mut out);
    out
}

/// True when a continuous-assign drive strength is entirely WEAK (pull/weak/
/// highz on both the 1 and 0 sides) — such a driver behaves like a pullup/
/// pulldown and loses to any strong driver. A mixed strength (e.g. strong1,
/// pull0) is not treated as weak (approximated as strong).
/// The resolution marker for a continuous assign's drive strength (§28.12):
/// `$__supply` when both sides are supply, `$__weak` when both are weak,
/// `$__pull` for any other all-weak (pull/weak/highz) pair, and `None` for a
/// strong driver. A mixed strong/weak pair (`strong0, weak1`) is approximated
/// as strong, as before.
///
/// Every marker carries the exact pair as a second argument (see
/// `strength_code`) for `%v`; a pair with a strong or supply side that is not
/// all-supply gets `$__drive`, which resolves like an unmarked (strong)
/// driver.
pub(super) fn strength_marker(s: &str) -> Option<(&'static str, u8)> {
    let toks: Vec<&str> = s
        .split(',')
        .map(|t| t.trim().trim_end_matches(['0', '1']))
        .filter(|t| !t.is_empty())
        .collect();
    let code = strength_code(s);
    if toks.is_empty() {
        None
    } else if toks.iter().all(|t| *t == "supply") {
        Some(("$__supply", code))
    } else if toks.iter().all(|t| *t == "weak") {
        Some(("$__weak", code))
    } else if strength_is_weak(s) {
        Some(("$__pull", code))
    } else {
        Some(("$__drive", code))
    }
}

/// §28.12 strength level of one strength keyword: 7 supply, 6 strong,
/// 5 pull, 4 large, 3 weak, 2 medium, 1 small, 0 highz.
fn strength_level(tok: &str) -> u8 {
    match tok.trim().trim_end_matches(['0', '1']) {
        "supply" => 7,
        "strong" => 6,
        "pull" => 5,
        "large" => 4,
        "weak" => 3,
        "medium" => 2,
        "small" => 1,
        "highz" => 0,
        _ => 6,
    }
}

/// A drive-strength pair `(s0, s1)` packed as `s0 * 8 + s1`; a side the
/// spec leaves out is strong.
fn strength_code(s: &str) -> u8 {
    let (mut s0, mut s1) = (6u8, 6u8);
    for tok in s.split(',').map(str::trim) {
        if tok.ends_with('0') {
            s0 = strength_level(tok);
        } else if tok.ends_with('1') {
            s1 = strength_level(tok);
        }
    }
    s0 * 8 + s1
}

pub(super) fn drive_with_strength(
    value: Expression,
    strength: crate::ast::decl::PrimitiveStrength,
) -> Expression {
    let code = strength.code();
    let marker = match (code / 8).max(code % 8) {
        7 if code == 63 => "$__supply",
        0..=3 => "$__weak",
        4..=5 => "$__pull",
        _ => "$__drive",
    };
    let span = value.span;
    make_syscall(marker, vec![value, strength_code_literal(code, span)], span)
}

pub(super) fn strength_code_literal(code: u8, span: Span) -> Expression {
    const_value_literal(&Value::from_u64(u64::from(code), 8), span).expect("strength literal")
}

fn strength_is_weak(s: &str) -> bool {
    let toks: Vec<&str> = s
        .split(',')
        .map(|t| t.trim())
        .filter(|t| !t.is_empty())
        .collect();
    !toks.is_empty()
        && toks.iter().all(|t| {
            let base = t.trim_end_matches(['0', '1']);
            matches!(base, "pull" | "weak" | "highz")
        })
}

pub(super) fn make_syscall(name: &str, args: Vec<Expression>, span: Span) -> Expression {
    Expression::new(
        ExprKind::SystemCall(Box::new(SystemCallData {
            name: name.to_string(),
            args,
        })),
        span,
    )
}

/// §28.3.5/§28.3.6: expand a gate array that reaches lowering still
/// unexpanded (the top module and generate bodies do not pass through
/// `ai_expand_instance_arrays`, which handles inlined children). The
/// slicing context is the elaborated scope: signal widths, each signal's
/// declared packed dimensions, and the parameters sizing the range.
fn expand_gate_array(gi: &GateInstantiation, elab: &ElaboratedModule) -> GateInstantiation {
    if !gi.instances.iter().any(|g| !g.dimensions.is_empty()) {
        return gi.clone();
    }
    let widths: HashMap<String, u32> = elab
        .signals
        .iter()
        .map(|(name, signal)| (name.clone(), signal.width))
        .collect();
    let unpacked: HashMap<String, Vec<(i64, i64)>> = elab
        .arrays
        .iter()
        .map(|(name, &(lo, hi, _))| (name.clone(), vec![(lo, hi)]))
        .collect();
    let mut packed: HashMap<String, (Vec<(i64, i64)>, u32)> = HashMap::default();
    // §6.18, §7.4.1: the range of a vector may be in its typedef
    let types = ai_tls_typedef_types();
    for (name, signal) in &elab.signals {
        if let Some(shape) = decl_shape_of(name)
            && let Some(dims) = ai_packed_full_dims(&shape.data_type, &elab.parameters, &types)
            && !dims.is_empty()
        {
            packed.insert(name.clone(), (dims, signal.width));
        }
    }
    let structs: HashMap<String, DataType> = HashMap::default();
    let typedefs: HashMap<String, u32> = HashMap::default();
    let cx = AiCtx {
        widths: &widths,
        packed: &packed,
        unpacked: &unpacked,
        structs: &structs,
        typedefs: &typedefs,
        params: &elab.parameters,
        input: false,
    };
    let mut expanded = gi.clone();
    expanded.instances = ai_expand_gate_array(gi, cx);
    expanded
}

pub(super) fn gate_inst_to_assigns(gi: &GateInstantiation, elab: &mut ElaboratedModule) {
    let expanded = expand_gate_array(gi, elab);
    let gi = &expanded;
    // §28.8 bidirectional switches: record, don't lower to an assign.
    if record_tran_switches(gi, elab, elab.default_net_type, |e| e.clone()) {
        return;
    }
    // Gate delay (`buf #(4)`) — pre-scaled to ticks by the module-delay
    // rewrite; carried onto the lowered cont-assign, whose delayed-update
    // path models the §28.9 single-delay INERTIAL behavior (a pulse
    // narrower than the delay is filtered).
    let (delay, fall, off, delay_exprs) = cont_assign_delays(
        [
            gi.delay.as_deref(),
            gi.delay_fall.as_deref(),
            gi.delay_off.as_deref(),
        ],
        &elab.parameters,
    );
    let pairs = gate_inst_to_assign_pairs(gi);
    for (lhs, rhs) in pairs {
        // Mark the driven net as gate-driven so the runtime keeps §28.4 truth-
        // table semantics for it and only for it. An expanded gate array
        // drives one bit-select per element; the mark is the base net.
        for n in cont_assign_lhs_names(&lhs) {
            elab.gate_driven_nets.insert(n);
        }
        if let Some(f) = fall {
            if f != delay {
                for n in cont_assign_lhs_names(&lhs) {
                    elab.gate_fall_delays.insert(n, f);
                }
            }
        }
        elab.continuous_assigns.push(ContinuousAssignment::with_extras(
            lhs.clone(),
            rhs,
            delay,
            false,
            None,
            off,
            fall,
            delay_exprs.clone(),
            None,
            None,
        ));
    }
}

/// Return the index into `elab.udp_defs` for the given primitive, creating a
/// deduplicated definition (its truth table + sequential/initial flags) on
/// first sight so identical row lists aren't cloned into every `UdpInstance`.
fn udp_def_id(elab: &mut ElaboratedModule, udp: &crate::ast::decl::UdpDecl) -> u32 {
    let name = &udp.name.name;
    for (i, d) in elab.udp_defs.iter().enumerate() {
        if &d.name == name {
            return i as u32;
        }
    }
    let id = elab.udp_defs.len() as u32;
    elab.udp_defs.push(UdpDef {
        name: name.clone(),
        is_sequential: udp.is_sequential,
        init: udp.init,
        rows: udp.rows.clone(),
        span: udp.span,
    });
    id
}

/// IEEE 1800-2017 §29: lower each UDP instance in `inst` into a flattened
/// `UdpInstance` on `elab`. Terminals are positional; supports instance arrays
/// (`u[hi:lo](...)`, bit-selecting each terminal) and a scalar `#(delay)`.
pub(super) fn lower_udp_instances(
    elab: &mut ElaboratedModule,
    udp: &crate::ast::decl::UdpDecl,
    inst: &ModuleInstantiation,
    prefix: &str,
    local_names: &std::collections::HashSet<String>,
    interface_map: &HashMap<String, String>,
    default_net_type: Option<NetType>,
) -> Result<(), String> {
    use crate::ast::decl::PortConnection;
    let n_ports = udp.ports.len();
    // Instance delay: `#(d)` or `#(rise, fall)` before the instance — scalar
    // time values in the enclosing module's time units (§28.16, §29.3).
    // A parameter it names (`#(D)`) belongs to the enclosing INSTANCE: bring
    // the expression into that scope first, like the terminals below, or an
    // inlined instance's `D` missed the flattened `u.D` and the delay was 0.
    let delay_at = |k: usize| -> Option<u64> {
        match inst.params.as_ref()?.get(k)? {
            crate::ast::decl::ParamConnection::Ordered(Some(
                crate::ast::decl::ParamValue::Expr(e),
            )) => {
                // §3.14.2: `rewrite_udp_instance_delays` left the value in
                // ticks: a literal folded to a real count, any other
                // expression multiplied by the ticks of one time unit.
                let (inner, scale) = match &e.kind {
                    ExprKind::Binary {
                        op: BinaryOp::Mul,
                        left,
                        right,
                    } => match &right.kind {
                        ExprKind::Number(bx_number) if matches!(&**bx_number, crate::ast::expr::NumberLiteral::Real(_s))  => { let crate::ast::expr::NumberLiteral::Real(s) = &**bx_number else { unreachable!() };
                            (left.as_ref(), *s)
                        }
                        _ => (e, 1.0),
                    },
                    _ => (e, 1.0),
                };
                let inner =
                    rewrite_expr(inner, prefix, &HashMap::default(), local_names, interface_map);
                let ticks = |units: f64| -> u64 {
                    let t = (units * scale).round();
                    if t.is_finite() && t > 0.0 { t as u64 } else { 0 }
                };
                let v = eval_const_expr_val(&inner, &elab.parameters);
                if v.is_real {
                    Some(ticks(v.to_f64()))
                } else if v.has_xz() {
                    // An unknown delay value is no delay, as the reference
                    // simulator takes it.
                    Some(0)
                } else {
                    // A non-constant value stays "not given". The integer
                    // evaluator has no select of a parameter (`#(V[3:0] + 0)`
                    // is 0 to it); the value evaluator has.
                    let by_value = || {
                        if v.is_signed {
                            v.to_i64().unwrap_or(0).max(0) as u64
                        } else {
                            v.to_u64().unwrap_or(0)
                        }
                    };
                    match const_eval_i64_with_params(&inner, Some(&elab.parameters)) {
                        Some(0) => Some(ticks(by_value() as f64)),
                        Some(d) => Some(ticks(d.max(0) as f64)),
                        None => Some(by_value()).filter(|u| *u > 0).map(|u| ticks(u as f64)),
                    }
                }
            }
            _ => None,
        }
    };
    let delay: u64 = delay_at(0).unwrap_or(0);
    // The fall delay: a 1->0 output change waited the rise delay instead.
    let delay_fall: Option<u64> = delay_at(1);
    // Deduplicated definition (truth table + sequential/initial flags), shared
    // by every instance of this primitive instead of cloning its rows.
    let def_id = udp_def_id(elab, udp);

    // Diagnostic-only instance path. A NAMED UDP instance's name has already
    // been scope-prefixed by the generate pass (`cells[0].u`); a NAMELESS one
    // (per §29.8 a primitive instance may omit its identifier) keeps an empty
    // name so the §23.3.2 reject-a-nameless-MODULE-instance check still fires,
    // and so it introduces no identifier into the scope. The generate-block
    // scope is carried only through that name rewrite, which a nameless
    // instance deliberately does not get, so synthesize a unique, dot-clean
    // path from the primitive's name + a module-local ordinal instead.
    // The module-wide base is the number of UDP instances lowered so far, and
    // the per-call counter rides on top, so nameless instances stay unique
    // even though each generate iteration lowers through a separate
    // `ModuleInstantiation` item (and thus a fresh `lower_udp_instances` call).
    let mut anon = elab.udp_instances.len();
    for hi in &inst.instances {
        // Positional terminals only (§29.7).
        let mut terms: Vec<Expression> = Vec::with_capacity(n_ports);
        anon += 1;
        let mut bad = false;
        for (index, conn) in hi.connections.iter().enumerate() {
            match conn {
                PortConnection::Ordered(Some(e)) => terms.push(rewrite_expr(
                    e,
                    prefix,
                    &HashMap::default(),
                    local_names,
                    interface_map,
                )),
                PortConnection::Ordered(None) if index != 0 => {
                    terms.push(make_z_expr(hi.name.span));
                }
                _ => {
                    bad = true;
                    break;
                }
            }
        }
        let inst_path = if hi.name.name.is_empty() {
            // Nameless UDP instance (e.g. `maj3 (z, a, b);`): synthesise a
            // discriminating name for diagnostics/verbose so instances are
            // distinguishable instead of all printing as an empty path.
            format!("{}#{}", udp.name.name, anon)
        } else {
            cat2(&prefix, &hi.name.name)
        };
        // §6.10: an undeclared identifier used in a PRIMITIVE TERMINAL gets an
        // implicit 1-bit net, exactly like one in a continuous assign. The
        // cont-assign pass never sees a net that only wires two UDPs together
        // (e.g. a vendor cell's `udp_mux2 I1 (n1, ...)` feeding
        // `udp_dff I0 (n0, n1, ...)`) — without this, both instances were
        // DROPPED as unresolved and the cell went dead.
        if hi.dimensions.is_empty() {
            // (instance arrays excluded: their terminals are vectors that get
            // bit-selected per element — a 1-bit implicit net would be wrong)
            for t in &terms {
                if let ExprKind::Ident(bx_ident1) = &t.kind { let h = &**bx_ident1;
                    if h.path.iter().all(|seg| seg.selects.is_empty()) {
                        let name = h
                            .path
                            .iter()
                            .map(|seg| seg.name.name.as_str())
                            .collect::<Vec<_>>()
                            .join(".");
                        if !name.is_empty()
                            && !elab.signals.contains_key(&name)
                            && !elab.parameters.contains_key(&name)
                        {
                            let kind = require_implicit_net_kind(&name, default_net_type)?;
                            if crate::implicit_net_warn() {
                                crate::elab_diag(format!(
                                    "[xezim][warning] implicit 1-bit net created for undeclared identifier '{}' \
                                     (IEEE 1800-2017 §6.10, primitive terminal of '{}'). Add an explicit declaration to silence.",
                                    name, inst_path
                                ));
                            }
                            store_implicit_net(elab, name, kind);
                        }
                    }
                }
            }
        }
        if bad || terms.len() != n_ports {
            eprintln!(
                "\n========================================================================\n\
                 Warning: UDP INSTANCE PORT MISMATCH — '{}' instance '{}'\n\
                 primitive '{}' expects {} positional terminals (1 output + {} inputs)\n\
                 but the instantiation supplied {}{}.\n\
                 Consequence: this instance is SKIPPED; its output net is left UNDRIVEN.\n\
                 ========================================================================\n",
                udp.name.name,
                inst_path,
                udp.name.name,
                n_ports,
                n_ports.saturating_sub(1),
                hi.connections.len(),
                if bad {
                    " (non-positional/unconnected terminal)"
                } else {
                    ""
                },
            );
            continue;
        }

        // §29.8, §28.3.5: an input terminal may be any expression. The
        // simulator reads a terminal as one bit of a net, so any other
        // expression drives a hidden net that takes its place. Without it the
        // instance was dropped and its output left at `z`.
        if hi.dimensions.is_empty() {
            for (i, term) in terms.iter_mut().enumerate().skip(1) {
                if !udp_terminal_is_bit(elab, term) {
                    *term = udp_terminal_net(elab, &inst_path, i, term);
                }
            }
        }

        // Instance array `u[...]` — expand to one UdpInstance per element,
        // bit-selecting the matching wire bit of every terminal. In normal
        // flows the module-array pass (`ai_expand_instances`) has already
        // expanded sized `[N]`, range `[hi:lo]`, parameter and
        // multi-dimensional UDP arrays, so `hi.dimensions` is empty here and
        // this resolves to a single per-element instance below. This fallback
        // only engages when a caller leaves dimensions attached — the
        // sized / expression-dimensional array forms the audit flagged — and
        // uses the same robust dimension enumeration as that pass
        // (`declared_unpacked_dims`) so a single scalar range is no longer the
        // only shape that expands.
        if let Some(dims) = declared_unpacked_dims(&hi.dimensions, &elab.parameters) {
            let normalized: Vec<(i64, i64)> =
                dims.iter().map(|&(l, r)| (l.min(r), l.max(r))).collect();
            let ok = dims.iter().try_fold(1u32, |count, &(l, r)| {
                count.checked_mul(u32::try_from(l.abs_diff(r) + 1).ok()?)
            }).filter(|n| *n <= 1 << 20).is_some();
            if !ok {
                // Oversized or non-enumerable array: fall through to a single
                // instance, exactly like `ai_expand_instances`'s bail.
                elab.udp_instances.push(UdpInstance {
                    strength: inst.strength,
                    def_id,
                    inst_path,
                    output: terms[0].clone(),
                    inputs: terms[1..].to_vec(),
                    delay,
                    delay_fall,
                    span: udp.span,
                });
                continue;
            }
            for indices in shape_index_tuples(&normalized) {
                let selects = indices
                    .iter()
                    .map(|&idx| make_udp_int_expr(idx))
                    .collect::<Vec<_>>();
                let sel = |e: &Expression| {
                    selects.iter().fold(e.clone(), |acc, index| {
                        Expression::new(
                            ExprKind::Index {
                                expr: Box::new(acc),
                                index: Box::new(index.clone()),
                            },
                            Span::dummy(),
                        )
                    })
                };
                let tag = indices
                    .iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join("][");
                elab.udp_instances.push(UdpInstance {
                    strength: inst.strength,
                    def_id,
                    inst_path: format!("{}[{tag}]", inst_path),
                    output: sel(&terms[0]),
                    inputs: terms[1..].iter().map(sel).collect(),
                    delay,
                    delay_fall,
                    span: udp.span,
                });
            }
        } else {
            elab.udp_instances.push(UdpInstance {
                strength: inst.strength,
                def_id,
                inst_path,
                output: terms[0].clone(),
                inputs: terms[1..].to_vec(),
                delay,
                delay_fall,
                span: udp.span,
            });
        }
    }
    Ok(())
}

/// Whether the UDP input terminal `e` is a constant or one bit of a net or
/// variable, which the simulator reads without a net of its own.
fn udp_terminal_is_bit(elab: &ElaboratedModule, e: &Expression) -> bool {
    match &e.kind {
        ExprKind::Paren(inner) => udp_terminal_is_bit(elab, inner),
        ExprKind::Number(_) => true,
        ExprKind::Ident(_) | ExprKind::Index { .. } => {
            let mut base = e;
            let mut selects = 0;
            while let ExprKind::Index { expr, index } = &base.kind {
                if !is_constant_index(elab, index) {
                    return false;
                }
                base = expr;
                selects += 1;
            }
            let ExprKind::Ident(h) = &base.kind else {
                return false;
            };
            for select in h.path.iter().flat_map(|s| &s.selects) {
                if !is_constant_index(elab, select) {
                    return false;
                }
                selects += 1;
            }
            let name = h
                .path
                .iter()
                .map(|s| s.name.name.as_str())
                .collect::<Vec<_>>()
                .join(".");
            // A whole vector gives its least significant bit (§28.3.5).
            selects > 0
                || elab
                    .signals
                    .get(&name)
                    .is_none_or(|signal| signal.width == 1)
        }
        _ => false,
    }
}

/// Whether `index` is a constant, also one that names no bit: x, or past 64
/// bits (§11.5.1).
fn is_constant_index(elab: &ElaboratedModule, index: &Expression) -> bool {
    let mut constant = true;
    for_each_sub_expr(index, &mut |e| match &e.kind {
        ExprKind::Ident(h) => {
            let name = &h.path[0].name.name;
            constant &= h.path.len() == 1 && elab.parameters.contains_key(name);
        }
        ExprKind::Call(_) | ExprKind::SystemCall(_) | ExprKind::MemberAccess(_) => {
            constant = false;
        }
        _ => {}
    });
    constant || const_eval_i64_with_params(index, Some(&elab.parameters)).is_some()
}

/// The hidden net of input terminal `index` of the UDP instance `inst_path`,
/// driven by the terminal's expression.
fn udp_terminal_net(
    elab: &mut ElaboratedModule,
    inst_path: &str,
    index: usize,
    terminal: &Expression,
) -> Expression {
    let mut name = format!("{inst_path}.__xz_terminal_{index}");
    while elab.signals.contains_key(&name) {
        name.push('_');
    }
    store_implicit_net(elab, name.clone(), NetType::Wire);
    elab.implicit_nets.remove(&name);
    let mut net = make_ident_expr(&name);
    net.span = terminal.span;
    elab.continuous_assigns.push(ContinuousAssignment::with_extras(
        net.clone(),
        terminal.clone(),
        0,
        false,
        None,
        None,
        None,
        None,
        None,
        None,
    ));
    net
}

/// A plain decimal integer-literal expression (for synthesized bit-selects).
pub(super) fn make_udp_int_expr(v: i64) -> Expression {
    use crate::ast::expr::{NumberBase, NumberLiteral, UnaryOp};
    // A leading minus belongs to a unary expression, never to a numeric
    // token (§5.7.1). Preserve it when synthesizing negative unpacked indices.
    let number = Expression::new(
        ExprKind::Number(Box::new(NumberLiteral::Integer {
            size: (v < 0).then_some(64),
            signed: true,
            base: NumberBase::Decimal,
            value: v.unsigned_abs().to_string(),
            cached_val: crate::ast::cache::LiteralCache::new(None),
        })),
        Span::dummy(),
    );
    if v < 0 {
        Expression::new(
            ExprKind::Unary {
                op: UnaryOp::Minus,
                operand: Box::new(number),
            },
            Span::dummy(),
        )
    } else {
        number
    }
}

/// `name[idx]` as an expression.
pub(super) fn make_index_expr(name: &str, idx: i64) -> Expression {
    index_expr(make_ident_expr(name), idx)
}

pub(super) fn index_expr(base: Expression, idx: i64) -> Expression {
    Expression::new(
        ExprKind::Index {
            expr: Box::new(base),
            index: Box::new(make_udp_int_expr(idx)),
        },
        Span::dummy(),
    )
}
