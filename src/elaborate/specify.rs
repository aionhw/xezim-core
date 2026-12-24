use super::*;
use std::rc::Rc;
use std::sync::Arc;

/// §31: argument positions holding time limits. They count the module's
/// time unit like any delay and are pre-scaled to ticks with it.
pub fn timing_check_limit_args(name: &str) -> &'static [usize] {
    match name {
        "$setup" | "$hold" | "$recovery" | "$removal" | "$skew" | "$timeskew" => &[2],
        "$setuphold" | "$recrem" | "$fullskew" | "$nochange" => &[2, 3],
        "$period" => &[1],
        "$width" => &[1, 2],
        _ => &[],
    }
}

/// §31.4.4/§31.4.5: `event_based_flag` / `remain_active_flag` positions.
pub fn timing_check_flag_args(name: &str) -> &'static [usize] {
    match name {
        "$timeskew" => &[4, 5],
        "$fullskew" => &[5, 6],
        _ => &[],
    }
}

/// Index into `ModulePath::delays` of the transition between two levels
/// (0, 1, 2 = x, 3 = z); `None` when the level does not change.
pub fn path_transition_index(from: u8, to: u8) -> Option<usize> {
    Some(match (from, to) {
        (0, 1) => 0,
        (1, 0) => 1,
        (0, 3) => 2,
        (3, 1) => 3,
        (1, 3) => 4,
        (3, 0) => 5,
        (0, 2) => 6,
        (2, 1) => 7,
        (1, 2) => 8,
        (2, 0) => 9,
        (2, 3) => 10,
        (3, 2) => 11,
        _ => return None,
    })
}

/// §30.5.1 Table 30-3: the twelve transition delays of a 1, 2, 3, 6 or 12
/// value delay list. Short of twelve, the x transitions follow §30.5.2 —
/// to x the smallest, from x the largest of the delays they could stand for.
pub fn path_transition_delays(d: &[u64]) -> [u64; 12] {
    let g = |i: usize| d.get(i).copied().unwrap_or(0);
    let (t01, t10, t0z, tz1, t1z, tz0) = match d.len() {
        0 => (0, 0, 0, 0, 0, 0),
        1 => (g(0), g(0), g(0), g(0), g(0), g(0)),
        2 => (g(0), g(1), g(0), g(0), g(1), g(1)),
        3..=5 => (g(0), g(1), g(2), g(0), g(2), g(1)),
        _ => (g(0), g(1), g(2), g(3), g(4), g(5)),
    };
    if d.len() >= 12 {
        return [
            t01,
            t10,
            t0z,
            tz1,
            t1z,
            tz0,
            g(6),
            g(7),
            g(8),
            g(9),
            g(10),
            g(11),
        ];
    }
    [
        t01,
        t10,
        t0z,
        tz1,
        t1z,
        tz0,
        t01.min(t0z),
        t01.max(tz1),
        t10.min(t1z),
        t10.max(tz0),
        t0z.max(t1z),
        tz1.min(tz0),
    ]
}

/// An expression of a specify block as one instance reads it: the source
/// expression, shared by every instance of the cell, and the instance's
/// rewrite context. A gate-level design has millions of path and check
/// conditions, so the flat expression is made only when it is read.
#[derive(Debug, Clone)]
pub struct InstanceExpr {
    source: Arc<Expression>,
    /// `None`: `source` is already in the flat namespace.
    ctx: Option<Rc<RewriteCtx>>,
}

impl InstanceExpr {
    /// The expression in the flat namespace.
    pub fn flat(&self) -> Expression {
        match &self.ctx {
            Some(ctx) => with_type_bind_tls(ctx, || {
                rewrite_expr(
                    &self.source,
                    &ctx.prefix,
                    &ctx.port_map,
                    &ctx.local_names,
                    &ctx.interface_map,
                )
            }),
            None => (*self.source).clone(),
        }
    }
}

impl serde::Serialize for InstanceExpr {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.flat().serialize(s)
    }
}

impl<'de> serde::Deserialize<'de> for InstanceExpr {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Ok(InstanceExpr {
            source: Arc::new(Expression::deserialize(d)?),
            ctx: None,
        })
    }
}

/// A timing check argument, shared by every instance of the cell.
#[derive(Debug)]
pub struct TimingCheckSourceArg {
    pub edges: Option<u16>,
    pub expr: Arc<Expression>,
    pub cond: Option<Arc<Expression>>,
    /// Source spelling (`posedge clk &&& en`), for diagnostics.
    pub text: Arc<str>,
}

/// A timing check as its specify block declares it.
#[derive(Debug)]
pub struct TimingCheckSource {
    pub name: Arc<str>,
    pub args: Vec<Option<TimingCheckSourceArg>>,
    pub span: crate::ast::Span,
}

impl TimingCheckSource {
    fn new(tc: &crate::ast::decl::TimingCheck) -> Self {
        TimingCheckSource {
            name: tc.name.as_str().into(),
            args: tc
                .args
                .iter()
                .map(|a| {
                    a.as_ref().map(|a| TimingCheckSourceArg {
                        edges: a.edges,
                        expr: Arc::new(a.expr.clone()),
                        cond: a.cond.clone().map(Arc::new),
                        text: a.text.as_str().into(),
                    })
                })
                .collect(),
            span: tc.span,
        }
    }
}

/// The instance a timing check belongs to.
#[derive(Debug)]
pub struct TimingCheckSite {
    /// Instance scope (`u_a.u_b`), empty for the top module.
    pub scope: Arc<str>,
    /// Module definition (locates its source file for diagnostics).
    pub def_name: Arc<str>,
    ctx: Option<Rc<RewriteCtx>>,
}

/// IEEE 1800-2017 §31 timing check of one instance. Terminals, conditions
/// and the notifier are rewritten into the parent namespace when they are
/// read (the simulator resolves them like a UDP terminal); the limit and flag
/// arguments are evaluated.
#[derive(Debug, Clone)]
pub struct TimingCheckInstance {
    pub check: Arc<TimingCheckSource>,
    pub site: Rc<TimingCheckSite>,
    /// Per argument: a limit in simulation ticks, or an integer flag
    /// (`timing_check_limit_args` / `timing_check_flag_args`).
    pub consts: Arc<[Option<i64>]>,
}

impl TimingCheckInstance {
    /// Argument `i` as the source spells it; `None` where omitted.
    pub fn arg(&self, i: usize) -> Option<&TimingCheckSourceArg> {
        self.check.args.get(i)?.as_ref()
    }

    /// The event, notifier or limit expression of argument `i`.
    pub fn expr(&self, i: usize) -> Option<InstanceExpr> {
        self.arg(i).map(|a| self.instance_expr(&a.expr))
    }

    /// The `&&&` condition of argument `i`.
    pub fn cond(&self, i: usize) -> Option<InstanceExpr> {
        self.arg(i)?.cond.as_ref().map(|c| self.instance_expr(c))
    }

    fn instance_expr(&self, source: &Arc<Expression>) -> InstanceExpr {
        InstanceExpr {
            source: Arc::clone(source),
            ctx: self.site.ctx.clone(),
        }
    }
}

/// The stored form of a `TimingCheckInstance`: everything expanded.
#[derive(serde::Serialize, serde::Deserialize)]
struct FlatTimingCheck {
    name: String,
    scope: String,
    def_name: String,
    args: Vec<Option<crate::ast::decl::TimingCheckArg>>,
    consts: Vec<Option<i64>>,
    span: crate::ast::Span,
}

impl serde::Serialize for TimingCheckInstance {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        FlatTimingCheck {
            name: self.check.name.to_string(),
            scope: self.site.scope.to_string(),
            def_name: self.site.def_name.to_string(),
            args: (self.check.args.iter())
                .map(|a| {
                    a.as_ref().map(|a| crate::ast::decl::TimingCheckArg {
                        edges: a.edges,
                        expr: self.instance_expr(&a.expr).flat(),
                        cond: a.cond.as_ref().map(|c| self.instance_expr(c).flat()),
                        text: a.text.to_string(),
                    })
                })
                .collect(),
            consts: self.consts.to_vec(),
            span: self.check.span,
        }
        .serialize(s)
    }
}

impl<'de> serde::Deserialize<'de> for TimingCheckInstance {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let f = FlatTimingCheck::deserialize(d)?;
        Ok(TimingCheckInstance {
            check: Arc::new(TimingCheckSource::new(&crate::ast::decl::TimingCheck {
                name: f.name,
                args: f.args,
                span: f.span,
            })),
            site: Rc::new(TimingCheckSite {
                scope: f.scope.into(),
                def_name: f.def_name.into(),
                ctx: None,
            }),
            consts: f.consts.into(),
        })
    }
}

/// One §30.4 module path into a destination net.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ModulePath {
    /// §30.5 delay per output transition, in ticks, in Table 30-3 order:
    /// 0->1, 1->0, 0->z, z->1, 1->z, z->0, 0->x, x->1, 1->x, x->0, x->z,
    /// z->x (see `path_transition_index`).
    pub delays: Arc<[u64; 12]>,
    /// Input terminals, flat names.
    pub srcs: Arc<[String]>,
    /// §30.4.4 condition; `None` = always enabled.
    pub cond: Option<InstanceExpr>,
    /// Unqualified condition and input edge for SDF path matching.
    pub cond_text: Option<Arc<str>>,
    pub edge: Option<Arc<str>>,
    /// §30.4.4.3 `ifnone`: enabled only while no conditional path from the
    /// same input is.
    pub ifnone: bool,
    /// §30.7.1 `PATHPULSE$` reject and error limits, in ticks.
    #[serde(default)]
    pub pulse_limits: Option<[u64; 2]>,
    /// §30.7.4 pulse style of the output (`PULSE_ONDETECT`,
    /// `PULSE_SHOWCANCELLED`).
    #[serde(default)]
    pub pulse_style: u8,
}

/// The delays and `PATHPULSE$` limits of a module path, in ticks.
#[derive(Debug, Clone, PartialEq)]
struct PathValues {
    delays: Arc<[u64; 12]>,
    pulse_limits: Option<[u64; 2]>,
}

/// The delays and limits of a specify block, evaluated in the parameter
/// scope of an instance.
#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct SpecifyValues {
    paths: Rc<[PathValues]>,
    checks: Rc<[Arc<[Option<i64>]>]>,
}

/// What the instances of a cell share of its specify block.
#[derive(Debug)]
pub(super) struct SpecifySource {
    /// Condition, its text and the input edge of each path.
    paths: Vec<(Option<Arc<Expression>>, Option<Arc<str>>, Option<Arc<str>>)>,
    checks: Vec<Arc<TimingCheckSource>>,
    /// The values of the last instance. Nearly always those of the next.
    last: std::cell::RefCell<SpecifyValues>,
}

impl SpecifySource {
    pub(super) fn new(sb: &crate::ast::decl::SpecifyBlock) -> Self {
        let text = |t: &Option<String>| t.as_deref().map(Arc::from);
        SpecifySource {
            paths: (sb.paths.iter())
                .map(|p| {
                    (
                        p.cond.clone().map(Arc::new),
                        text(&p.cond_text),
                        text(&p.edge),
                    )
                })
                .collect(),
            checks: (sb.timing_checks.iter())
                .map(|tc| Arc::new(TimingCheckSource::new(tc)))
                .collect(),
            last: Default::default(),
        }
    }

    /// The delays and limits of `sb` in the parameter scope of an instance: a
    /// specparam-valued delay (`(a => y) = tpd;`) names a local parameter.
    /// The delays were scaled to ticks by the module-delay rewrite.
    pub(super) fn values(
        &self,
        sb: &crate::ast::decl::SpecifyBlock,
        params: &HashMap<String, Value>,
    ) -> SpecifyValues {
        let path = |p: &crate::ast::decl::SpecifyPath| {
            let eval = |d: &Expression| eval_const_expr(d, params);
            let delays: Vec<u64> = p.delays.iter().map(eval).collect();
            let limits: Vec<u64> = p.pulse_limits.iter().map(eval).collect();
            PathValues {
                delays: Arc::new(path_transition_delays(&delays)),
                // §30.7: the error limit is at least as large as the reject
                // limit.
                pulse_limits: match limits[..] {
                    [reject, error] => Some([reject, error.max(reject)]),
                    _ => None,
                },
            }
        };
        let check = |tc: &crate::ast::decl::TimingCheck| {
            let limits = timing_check_limit_args(&tc.name);
            let flags = timing_check_flag_args(&tc.name);
            (tc.args.iter().enumerate())
                .map(|(i, a)| {
                    let a = a.as_ref()?;
                    if !limits.contains(&i) && !flags.contains(&i) {
                        return None;
                    }
                    let v = eval_const_expr_val(&a.expr, params);
                    if v.is_real {
                        let f = v.to_f64();
                        f.is_finite().then(|| f.round() as i64)
                    } else if v.has_xz() {
                        None
                    } else {
                        v.to_i64()
                    }
                })
                .collect::<Arc<[_]>>()
        };
        let values = SpecifyValues {
            paths: sb.paths.iter().map(path).collect(),
            checks: sb.timing_checks.iter().map(check).collect(),
        };
        let mut last = self.last.borrow_mut();
        if *last != values {
            *last = values;
        }
        last.clone()
    }
}

/// Record one instance's §30.4 module paths in `elab.module_paths` (and the
/// per-net `specify_delays` summary: the largest delay, which marks the net as
/// path-delayed) and its §31 timing checks in `elab.timing_checks`. `ctx` maps
/// a module-local expression into the flat namespace; `None` for the top
/// module.
pub(super) fn elaborate_specify(
    elab: &mut ElaboratedModule,
    sb: &crate::ast::decl::SpecifyBlock,
    source: &SpecifySource,
    values: SpecifyValues,
    ctx: Option<&Rc<RewriteCtx>>,
    def_name: &str,
) {
    let instance_expr = |source: &Arc<Expression>| InstanceExpr {
        source: Arc::clone(source),
        ctx: ctx.cloned(),
    };
    let flat = |id: &Identifier| -> Option<String> {
        match instance_expr(&Arc::new(make_ident_expr(&id.name)))
            .flat()
            .kind
        {
            ExprKind::Ident(h) => Some(
                h.path
                    .iter()
                    .map(|s| s.name.name.as_str())
                    .collect::<Vec<_>>()
                    .join("."),
            ),
            _ => None,
        }
    };
    // The conditional paths of a cell repeat their terminals.
    let mut last_srcs: Option<(&[Identifier], Arc<[String]>)> = None;
    for ((p, vals), (cond, cond_text, edge)) in
        sb.paths.iter().zip(values.paths.iter()).zip(&source.paths)
    {
        let same = |ids: &[Identifier]| {
            ids.len() == p.srcs.len() && ids.iter().zip(&p.srcs).all(|(a, b)| a.name == b.name)
        };
        let srcs = match &last_srcs {
            Some((ids, srcs)) if same(ids) => Arc::clone(srcs),
            _ => p.srcs.iter().filter_map(flat).collect(),
        };
        last_srcs = Some((&p.srcs, Arc::clone(&srcs)));
        let most = vals.delays.iter().copied().max().unwrap_or(0);
        for (i, dst) in p.dsts.iter().enumerate() {
            let Some(name) = flat(dst) else {
                continue;
            };
            let d = elab.specify_delays.entry(name.clone()).or_insert(0);
            *d = (*d).max(most);
            elab.module_paths.entry(name).or_default().push(ModulePath {
                delays: Arc::clone(&vals.delays),
                srcs: Arc::clone(&srcs),
                cond: cond.as_ref().map(instance_expr),
                cond_text: cond_text.clone(),
                edge: edge.clone(),
                ifnone: p.ifnone,
                pulse_limits: vals.pulse_limits,
                pulse_style: p.pulse_styles.get(i).copied().unwrap_or(0),
            });
        }
    }
    if source.checks.is_empty() {
        return;
    }
    let site = Rc::new(TimingCheckSite {
        scope: ctx.map_or_else(|| "".into(), |c| Arc::clone(&c.origin_scope)),
        def_name: def_name.into(),
        ctx: ctx.cloned(),
    });
    elab.timing_checks
        .extend(
            (source.checks.iter().zip(values.checks.iter())).map(|(check, consts)| {
                TimingCheckInstance {
                    check: Arc::clone(check),
                    site: Rc::clone(&site),
                    consts: Arc::clone(consts),
                }
            }),
        );
}
