//! Request comparison in a private compiler copy. One typed inventory
//! supplies the observations for one checked unit. Only the written side
//! can add roots or edges to the input graph.
use super::behavior::FunctionArgument;
use super::generics::{GenericArgument, GenericParameterKey, GenericSubstitution};
use super::{CheckStop, CheckedType, DeclarationId, FunctionSignature, NodeId, PreludeType, TypeContext};
use crate::semantic::model::{CheckedConst, CheckedFunction, FloatType, IntegerType, WindowShape};
use crate::ContainerShape;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt::Write as _;
use std::sync::atomic::{AtomicUsize, Ordering};

pub(super) mod model;
use model::{ConstError, Counts, Graph, Id, Key, Limit, Origin, Term, Terms};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Head {
    Integer(IntegerType),
    Float(FloatType),
    Unit,
    Bool,
    Box,
    Storage(ContainerShape),
    Option,
    Result,
    Nominal(DeclarationId),
    // Counted in `unmodeled`; such a unit is unresolved coverage.
    Unmodeled,
}

pub(super) fn integer_max(ty: IntegerType) -> u64 {
    let bits = u32::from(ty.width()) - u32::from(ty.signed());
    if bits == 64 { u64::MAX } else { (1_u64 << bits) - 1 }
}

/// Written facts shared by the model and the observer of one phase.
#[derive(Default, Clone)]
pub(super) struct Names {
    pub parameters: HashMap<GenericParameterKey, (usize, usize)>,
    pub functions: BTreeMap<usize, String>,
    // FN-6's lexical binder test, for origin resets.
    pub closed: BTreeSet<usize>,
    // Request kind of each written site: call, bound or supply.
    pub kinds: BTreeMap<usize, &'static str>,
    // A supply site written at an argument position of a parent site.
    pub supplies: BTreeMap<usize, BTreeSet<(usize, usize)>>,
    pub operands: BTreeMap<usize, (usize, usize, usize)>,
    pub bindings: BTreeSet<usize>,
    // The template a nominal site is written in, which requests it.
    pub owners: BTreeMap<usize, usize>,
    pub members: BTreeMap<usize, usize>,
    pub body_nominals: BTreeSet<usize>,
    pub headers: BTreeMap<usize, Vec<Arrival>>,
    // Function templates, whose targets' origins the observer can rebuild.
    pub callables: BTreeSet<usize>,
    // Each const parameter's written type, read before template formation.
    pub const_types: HashMap<DeclarationId, IntegerType>,
    pub positions: BTreeMap<usize, (String, u64)>,
    // Written dependency edges this comparison does not model.
    pub unmodeled: BTreeMap<String, usize>,
    constructors: HashMap<Head, usize>,
}

impl Names {
    pub fn opaque(&mut self, terms: &mut Terms, kind: &'static str) -> Id {
        *self.unmodeled.entry(kind.into()).or_default() += 1;
        self.intern(terms, Head::Unmodeled, vec![])
    }

    pub fn parameter(&mut self, terms: &mut Terms, key: GenericParameterKey) -> Id {
        match self.parameters.get(&key) {
            Some(&(owner, slot)) => terms.param(owner, slot),
            None => self.opaque(terms, "parameter"),
        }
    }

    pub fn tag(&mut self, head: Head) -> usize {
        let next = self.constructors.len();
        *self.constructors.entry(head).or_insert(next)
    }

    pub fn intern(&mut self, terms: &mut Terms, head: Head, children: Vec<Id>) -> Id {
        let decl = self.tag(head);
        terms.intern(Term::Type(decl, children))
    }
}

type Arrival = (Key, usize, Key);

// Each compiler entry point supplies its own kind before deduplication.
// The written site table is deliberately unavailable to this recorder.
#[derive(Default)]
struct Observations {
    total: usize,
    by_kind: BTreeMap<&'static str, BTreeMap<Arrival, usize>>,
}

impl Observations {
    fn record(&mut self, kind: &'static str, arrival: Arrival) {
        self.total += 1;
        *self.by_kind.entry(kind).or_default().entry(arrival).or_default() += 1;
    }

    fn edges(&self, kind: &'static str) -> impl Iterator<Item = &Arrival> {
        self.by_kind.get(kind).into_iter().flat_map(|rows| rows.keys())
    }

    fn calls(&self) -> impl Iterator<Item = &Arrival> {
        self.edges("call").chain(self.edges("bound")).chain(self.edges("operand"))
    }

    fn count(&self, kind: &str, edge: &Arrival) -> usize {
        self.by_kind.get(kind).and_then(|rows| rows.get(edge)).copied().unwrap_or(0)
    }
}

// Binding declarations have a site and a destination but no requesting function.
fn binding_edge(site: usize, target: Key) -> Arrival {
    (Key { target: usize::MAX, args: vec![] }, site, target)
}

#[derive(Default)]
struct Phase {
    names: Names,
    terms: Terms,
    types: HashMap<CheckedType, Id>,
    error: Option<ConstError>,
    // Model: call and bound requests, supply-site requests, the functions
    // each reached instance names, and the binding roots.
    direct: BTreeSet<Arrival>,
    bound: BTreeSet<Arrival>,
    operands: BTreeSet<Arrival>,
    supplied: BTreeSet<Arrival>,
    nominals: BTreeSet<Arrival>,
    fields: BTreeSet<Arrival>,
    materialize: BTreeSet<Arrival>,
    roots: BTreeSet<Arrival>,
    // Observer: the same relations from the compiler's requests.
    actual: Observations,
    selector_templates: BTreeSet<usize>,
    reused_fields: BTreeSet<Arrival>,
    reused_operands: BTreeSet<Arrival>,
    active_members: BTreeSet<usize>,
    components: BTreeSet<(usize, usize, bool, bool)>,
    renamed: BTreeSet<Key>,
    name: &'static str,
    seeds: Vec<(Origin, Key)>,
    predicted: Counts,
    // The structural limits over the same graph, as written rows.
    limits: Vec<String>,
    sites: usize,
    bodies: usize,
    renamings: usize,
    analyses: usize,
    proof_roots: usize,
    graph: Option<Graph>,
}

impl Phase {
    fn new(graph: Graph, names: Names, sites: usize, errors: &[ConstError], name: &'static str) -> Self {
        Self {
            names, sites, name, seeds: graph.seeds().to_vec(), terms: graph.terms.clone(),
            graph: Some(graph), error: errors.first().cloned(), ..Self::default()
        }
    }

    // A window operation writes no generic arguments. Project the selected
    // place's type in the template's own body, before substitution. No
    // concrete caller or destination inventory is an input to the graph.
    fn predict(&mut self, cx: &TypeContext<'_>, patterns: &Patterns) -> Result<(), CheckStop> {
        let mut graph = self.graph.take().unwrap();
        if self.error.is_some() {
            return Ok(());
        }
        if self.name != "preflight" {
            let mut input = Self { terms: graph.terms, names: self.names.clone(), ..Self::default() };
            let mut applications = Vec::new();
            for (&site, &(caller, target, arity)) in &self.names.operands {
                let mut args = Vec::new();
                for slot in 0..arity {
                    let Some(&(operand, element)) = patterns.get(&(site, slot)) else { break };
                    let ty = if element {
                        let inner = cx.box_content(operand)?.unwrap_or(operand);
                        match inner {
                            CheckedType::Window { element, .. } | CheckedType::Array { element, .. } =>
                                cx.element_type(element)?,
                            _ => break,
                        }
                    } else {
                        operand
                    };
                    args.push(input.ty(cx, ty)?);
                }
                if args.len() != arity {
                    *input.names.unmodeled.entry(format!("operand pattern {}", self.name_of(target))).or_default() += 1;
                    continue;
                }
                if args.iter().all(|&id| !input.terms.is_open(id)) {
                    input.names.closed.insert(site);
                }
                applications.push((caller, site, Key { target, args }));
            }
            self.names = input.names;
            graph.terms = input.terms;
            for (caller, site, pattern) in applications {
                graph.apply(caller, site, pattern);
            }
        }
        let started = std::time::Instant::now();
        let full = match graph.complete() {
            Ok(full) => full,
            Err(error) => {
                self.error = Some(error);
                return Ok(());
            }
        };
        self.limits.push(format!("elapsed\tcomplete\t{}", started.elapsed().as_nanos()));
        let rows = self.limit_rows(&graph, &full.counts);
        self.limits.extend(rows);
        // The two walks intern terms in different orders. Translate only
        // after all limits have been evaluated on the written input alone.
        let ids = self.terms.import(&full.terms);
        let key = |k: &Key| Key { target: k.target, args: k.args.iter().map(|id| ids[id.0]).collect() };
        for (caller, edges) in &full.requests {
            for edge in edges {
                let arrival = (key(caller), edge.site, key(&edge.key));
                match self.names.kinds.get(&edge.site) {
                    Some(&"supply") => self.supplied.insert(arrival),
                    Some(&"nominal") => self.nominals.insert(arrival),
                    Some(&"field") => self.fields.insert(arrival),
                    Some(&"call") => self.direct.insert(arrival),
                    Some(&"bound") => self.bound.insert(arrival),
                    Some(&"operand") => self.operands.insert(arrival),
                    _ => {
                        *self.names.unmodeled.entry("unknown application kind".into()).or_default() += 1;
                        false
                    }
                };
            }
            // Every instance with a function argument materializes it.
            for (slot, arg) in caller.args.iter().enumerate() {
                if let Term::Function(function) = full.terms.node(*arg) {
                    self.materialize.insert((key(caller), slot, key(function)));
                }
            }
        }
        for (origin, root) in graph.seeds() {
            if let Origin::Site(site) = origin && self.names.bindings.contains(site) {
                self.roots.insert(binding_edge(*site, key(root)));
            }
        }
        self.predicted = full.counts.translate(&ids);
        Ok(())
    }

    // The least K each pooled and per-origin limit accepts, for every target
    // and for function targets, then the first refusal at fixed limits with
    // the written sites of each refused vector's path.
    fn limit_rows(&self, graph: &Graph, counts: &Counts) -> Vec<String> {
        let eligible = graph.eligible();
        let mut rows = Vec::new();
        for (target, sources) in &eligible {
            for origin in sources {
                let (kind, source) = match origin {
                    Origin::Site(site) => ("site", site),
                    Origin::Ordinary(decl) => ("ordinary", decl),
                    Origin::Symbolic(decl) => ("symbolic", decl),
                };
                rows.push(format!("eligible\t{target}\t{kind}\t{source}"));
            }
        }
        let mut panel = BTreeSet::from([1, 2, 4, 8]);
        for (scope, functions) in [("all", false), ("functions", true)] {
            let keep = |decl: &usize| !functions || self.names.callables.contains(decl);
            let (mut b, mut c, mut outside) = (1, 1, 0);
            for ((decl, origin), vectors) in counts.by_origin.iter().filter(|((decl, _), _)| keep(decl)) {
                if !eligible.get(decl).is_some_and(|origins| origins.contains(origin)) {
                    outside += 1;
                }
                b = b.max(vectors.len());
            }
            for (decl, vectors) in counts.union.iter().filter(|(decl, _)| keep(*decl)) {
                let origins = eligible.get(decl).map_or(0, BTreeSet::len);
                c = c.max(vectors.len().div_ceil(origins.max(1)));
            }
            let targets = counts.union.keys().filter(|decl| keep(*decl)).count();
            let pairs = counts.by_origin.keys().filter(|(decl, _)| keep(decl)).count();
            rows.push(format!("limits\t{scope}\t{b}\t{c}\t{targets}\t{pairs}\t{outside}"));
            if !functions {
                for k in [b, c] {
                    panel.extend([k.saturating_sub(1).max(1), k, k + 1]);
                }
            }
        }
        let place = |site: &usize| self.names.positions.get(site)
            .map_or_else(|| format!("?{site}"), |(file, offset)| format!("{file}:{offset}"));
        for limit in panel.into_iter().flat_map(|k| [if k == 1 { Limit::A } else { Limit::B(k) }, Limit::C(k)]) {
            let started = std::time::Instant::now();
            let result = graph.bounded(limit);
            rows.push(format!("elapsed\t{limit:?}\t{}", started.elapsed().as_nanos()));
            let row = match result {
                Err(error) => format!("walk\t{limit:?}\terror\t{}", place(&error.site)),
                Ok(walk) => {
                    let work = &walk.work;
                    rows.push(format!("work\t{limit:?}\t{}\t{}\t{}", work.attempts, work.repeats, work.new_terms));
                    let mut row = format!("walk\t{limit:?}\t{}\t{}\t{}\t{}\t{}\t{}",
                                          if walk.excess.is_some() { "excess" } else { "complete" },
                                          work.distinct_keys, work.expanded_keys, work.expansions, work.edges,
                                          walk.pending);
                    if let Some(excess) = &walk.excess {
                        let name = self.name_of(excess.target);
                        let origin = match excess.origin {
                            None => "pool".to_owned(),
                            Some(Origin::Site(site)) => format!("site {}", place(&site)),
                            Some(Origin::Ordinary(decl)) => format!("ordinary {}", self.name_of(decl)),
                            Some(Origin::Symbolic(decl)) => format!("symbolic {}", self.name_of(decl)),
                        };
                        let paths: Vec<String> = walk.paths().iter()
                            .map(|path| path.iter().map(place).collect::<Vec<_>>().join(">")).collect();
                        write!(row, "\t{name}\t{}\t{origin}\t{}\t{}\t{}",
                               u8::from(self.names.callables.contains(&excess.target)),
                               excess.vectors.len(), paths.join(";"), excess.target).unwrap();
                    }
                    row
                }
            };
            rows.push(row);
        }
        rows
    }

    fn name_of(&self, decl: usize) -> &str {
        self.names.functions.get(&decl).map_or("?", String::as_str)
    }

    // Checked arguments contain local inventory indices. Follow a child
    // once, even when both fields of every constructor name that child.
    fn ty(&mut self, cx: &TypeContext<'_>, ty: CheckedType) -> Result<Id, CheckStop> {
        if let Some(&id) = self.types.get(&ty) {
            return Ok(id);
        }
        let id = match ty {
            CheckedType::Generic(d) | CheckedType::GenericInt(d) | CheckedType::GenericFloat(d) => {
                self.parameter(GenericParameterKey::Source(d))
            }
            CheckedType::Nominal(nominal) => {
                let (head, args) = if let Some((index, values)) = cx.source_nominal_instance_entry(nominal)? {
                    let decl = cx.nominal_templates[index].declaration;
                    (Head::Nominal(decl), self.arguments(cx, values)?)
                } else if let Some(value) = cx.box_content(ty)? {
                    (Head::Box, vec![self.ty(cx, value)?])
                } else {
                    match cx.prelude_type(nominal) {
                        Some(PreludeType::Option(value)) => (Head::Option, vec![self.ty(cx, value)?]),
                        Some(PreludeType::Result(ok, err)) => {
                            (Head::Result, vec![self.ty(cx, ok)?, self.ty(cx, err)?])
                        }
                        _ => {
                            *self.names.unmodeled.entry("observed nominal".into()).or_default() += 1;
                            (Head::Unmodeled, vec![])
                        }
                    }
                };
                self.names.intern(&mut self.terms, head, args)
            }
            CheckedType::Array { element, length } =>
                self.storage(cx, ContainerShape::Array, element, Some(length))?,
            CheckedType::Buffer { element } => self.storage(cx, ContainerShape::Array, element, None)?,
            CheckedType::Segments { element } => self.storage(cx, ContainerShape::Segments, element, None)?,
            CheckedType::Entries { element } => self.storage(cx, ContainerShape::Entries, element, None)?,
            CheckedType::Window { shape, element, capacity } => {
                let shape = match shape {
                    WindowShape::Slots => ContainerShape::Slots,
                    WindowShape::Ring => ContainerShape::Ring,
                    WindowShape::Paged => ContainerShape::Paged,
                };
                self.storage(cx, shape, element, capacity)?
            }
            other => {
                let head = match other {
                    CheckedType::Integer(ty) => Head::Integer(ty),
                    CheckedType::Float(ty) => Head::Float(ty),
                    CheckedType::Unit => Head::Unit,
                    CheckedType::Bool => Head::Bool,
                    CheckedType::KeySet => Head::Storage(ContainerShape::KeySet),
                    _ => {
                        let id = self.names.opaque(&mut self.terms, "observed type");
                        self.types.insert(ty, id);
                        return Ok(id);
                    }
                };
                self.names.intern(&mut self.terms, head, vec![])
            }
        };
        self.types.insert(ty, id);
        Ok(id)
    }

    fn storage(&mut self, cx: &TypeContext<'_>, shape: ContainerShape,
               element: crate::semantic::model::CheckedElement, capacity: Option<CheckedConst>)
        -> Result<Id, CheckStop>
    {
        let mut args = vec![self.ty(cx, cx.element_type(element)?)?];
        if let Some(capacity) = capacity {
            args.push(self.constant(cx, capacity, IntegerType::U64)?);
        }
        Ok(self.names.intern(&mut self.terms, Head::Storage(shape), args))
    }

    fn parameter(&mut self, key: GenericParameterKey) -> Id {
        self.names.parameter(&mut self.terms, key)
    }

    // CONST-1 values carry no type. The parameter's declared type gives the
    // model's tag and bound, as it types a written literal there.
    fn constant(&mut self, cx: &TypeContext<'_>, value: CheckedConst, ty: IntegerType) -> Result<Id, CheckStop> {
        Ok(match value {
            CheckedConst::Value(n) => {
                let tag = self.names.tag(Head::Integer(ty));
                self.terms.intern(Term::Value(tag, n))
            }
            CheckedConst::Parameter(d) => self.parameter(GenericParameterKey::Source(d)),
            CheckedConst::Derived(id) => {
                let derived = cx.derived_const(id)?;
                let left = self.constant(cx, derived.left, ty)?;
                let right = self.constant(cx, derived.right, ty)?;
                let tag = self.names.tag(Head::Integer(ty));
                let op = derived.operation.spelling().chars().next().unwrap();
                self.terms.intern(Term::Operation(tag, integer_max(ty), op, left, right))
            }
        })
    }

    fn function(&mut self, cx: &TypeContext<'_>, argument: FunctionArgument) -> Result<Id, CheckStop> {
        Ok(match argument {
            FunctionArgument::Parameter(key) => self.parameter(key),
            FunctionArgument::Source { .. } => {
                let key = self.reference(cx, argument)?.expect("source reference");
                self.terms.intern(Term::Function(key))
            }
        })
    }

    // A formal hypothesis is no instance: only a source reference has a key.
    fn reference(&mut self, cx: &TypeContext<'_>, argument: FunctionArgument) -> Result<Option<Key>, CheckStop> {
        let FunctionArgument::Source { reference, .. } = argument else {
            return Ok(None);
        };
        let value = cx.function_reference(reference)?;
        let args = self.arguments(cx, &value.substitution)?;
        Ok(Some(Key { target: value.declaration.index(), args }))
    }

    fn arguments(&mut self, cx: &TypeContext<'_>, values: &GenericSubstitution)
        -> Result<Vec<Id>, CheckStop>
    {
        // A key has no region axis. Count where the compiler's has one.
        if !values.region_arguments().is_empty() {
            *self.names.unmodeled.entry("region axis".into()).or_default() += 1;
        }
        let mut result = Vec::new();
        for (key, value) in values.entries() {
            result.push(match value {
                GenericArgument::Type(ty) => self.ty(cx, *ty)?,
                GenericArgument::Function(function) => self.function(cx, *function)?,
                GenericArgument::Const(value) => {
                    let ty = match key {
                        GenericParameterKey::Source(declaration) => self.names.const_types.get(declaration).copied(),
                        GenericParameterKey::Member { .. } => None,
                    };
                    match ty {
                        Some(ty) => self.constant(cx, *value, ty)?,
                        None => self.names.opaque(&mut self.terms, "observed const"),
                    }
                }
            });
        }
        Ok(result)
    }

    fn key(&mut self, cx: &TypeContext<'_>, signature: &FunctionSignature) -> Result<Key, CheckStop> {
        Ok(Key { target: signature.declaration.index(), args: self.arguments(cx, &signature.substitution)? })
    }

    // FN-9 and FN-3 may form just a symbolic header. Compare those
    // applications separately, then follow their nominal fields without
    // adding a function body that the checker never activated.
    fn header_roots(&mut self) {
        let graph = self.graph.as_mut().unwrap();
        for decl in &self.selector_templates {
            for (caller, site, target) in self.names.headers.get(decl).into_iter().flatten() {
                let origin = if self.names.closed.contains(site) {
                    Origin::Site(*site)
                } else {
                    Origin::Symbolic(caller.target)
                };
                graph.root(origin, target.clone());
            }
        }
        for decl in &self.active_members {
            graph.root(Origin::Ordinary(*decl), Key { target: *decl, args: vec![] });
        }
        self.seeds = graph.seeds().to_vec();
    }

    // A one-to-one renaming consumes the canonical body's disposition.
    // Replay only its observed operand requests with the new binder IDs.
    // Keep those rows out of the raw arrival and body-work counters.
    fn reuse_operands(&mut self) {
        let mut canonical = BTreeMap::<usize, Vec<_>>::new();
        for (caller, site, target) in self.actual.edges("operand") {
            if caller.args.iter().enumerate().all(|(i, t)| self.terms.node(*t) == &Term::Param(caller.target, i))
            {
                canonical.entry(caller.target).or_default().push((*site, target));
            }
        }
        for caller in &self.renamed {
            for &(site, pattern) in canonical.get(&caller.target).into_iter().flatten() {
                match self.terms.substitute(caller, pattern, site) {
                    Ok(key) => { self.reused_operands.insert((caller.clone(), site, key)); }
                    Err(error) => { self.error = Some(error); }
                }
            }
        }
    }

    // The compiler reads a supplied function from its instance's
    // substitution. Its written site is a position of a parent application,
    // so read the function there in the parent's observed destination.
    fn supplies(&self) -> BTreeSet<Arrival> {
        let mut by_site = BTreeMap::<usize, BTreeSet<(Key, Key)>>::new();
        for (caller, site, callee) in self.actual.calls().chain(self.actual.edges("nominal"))
            .chain(self.actual.edges("field")).chain(&self.reused_fields) {
            by_site.entry(*site).or_default().insert((caller.clone(), callee.clone()));
        }
        let mut result = BTreeSet::new();
        let mut changed = true;
        while changed {
            changed = false;
            for (site, parents) in &self.names.supplies {
                if self.names.kinds.get(site) != Some(&"supply") {
                    continue;
                }
                for (parent, slot) in parents {
                    for (caller, destination) in by_site.get(parent).cloned().unwrap_or_default() {
                        let Term::Function(function) = self.terms.node(destination.args[*slot]) else {
                            continue;
                        };
                        if result.insert((caller.clone(), *site, function.clone())) {
                            by_site.entry(*site).or_default().insert((caller, function.clone()));
                            changed = true;
                        }
                    }
                }
            }
        }
        result
    }

    // Reconstruct membership from the actual edges and lexical reset sites.
    // In particular, never take the origin of a shared key from its first caller.
    fn observed_origins(&self, supplies: &BTreeSet<Arrival>) -> Counts {
        let mut incoming = BTreeMap::<&Key, BTreeSet<Origin>>::new();
        let mut outgoing = BTreeMap::<&Key, Vec<(usize, &Key)>>::new();
        for (caller, site, callee) in self.actual.calls().chain(&self.reused_operands).chain(supplies)
            .chain(self.actual.edges("nominal")).chain(self.actual.edges("field")).chain(&self.reused_fields) {
            outgoing.entry(caller).or_default().push((*site, callee));
        }
        let mut work: VecDeque<_> = self.seeds.iter().map(|(origin, key)| (key, *origin)).collect();
        let mut counts = Counts::default();
        while let Some((caller, origin)) = work.pop_front() {
            if !incoming.entry(caller).or_default().insert(origin) {
                continue;
            }
            for &(site, key) in outgoing.get(caller).into_iter().flatten() {
                if self.names.closed.contains(&site) {
                    work.push_back((key, Origin::Site(site)));
                } else {
                    counts.by_origin.entry((key.target, origin)).or_default().insert(key.args.clone());
                    counts.union.entry(key.target).or_default().insert(key.args.clone());
                    work.push_back((key, origin));
                }
            }
        }
        counts
    }

    // Completing a nominal for the first time checks its fields. An
    // activation in another view reads the completed nominal instead.
    // Follow only previously observed field requests of activated keys.
    fn field_cache(&mut self, cx: &TypeContext<'_>, cache: &[Field]) -> Result<(), CheckStop> {
        let mut fields = BTreeMap::<Key, Vec<(usize, Key)>>::new();
        for (source, site, target, caller, values) in cache {
            let from = Key { target: *source, args: self.arguments(cx, caller)? };
            let to = Key { target: *target, args: self.arguments(cx, values)? };
            fields.entry(from).or_default().push((*site, to));
        }
        let mut todo: Vec<_> = self.seeds.iter().map(|(_, root)| root.clone())
            .chain(self.actual.edges("nominal").map(|(_, _, key)| key.clone())).collect();
        while let Some(caller) = todo.pop() {
            for (site, key) in fields.remove(&caller).unwrap_or_default() {
                todo.push(key.clone());
                let edge = (caller.clone(), site, key);
                if self.actual.count("field", &edge) == 0 {
                    self.reused_fields.insert(edge);
                }
            }
        }
        Ok(())
    }

    fn render(&self, heads: &BTreeMap<usize, Head>, id: Id, depth: usize) -> String {
        if depth == 0 {
            return "..".into();
        }
        let list = |ids: &[Id]| ids.iter().map(|t| self.render(heads, *t, depth - 1)).collect::<Vec<_>>().join(",");
        match self.terms.node(id) {
            Term::Param(owner, slot) => format!("${owner}.{slot}"),
            Term::Type(head, args) => format!("{:?}<{}>", heads[head], list(args)),
            Term::Function(key) => format!("fn {}", self.render_key(heads, key, depth - 1)),
            Term::Value(_, n) => n.to_string(),
            Term::Operation(_, _, op, a, b) => format!("({} {op} {})", self.render(heads, *a, depth - 1),
                                                       self.render(heads, *b, depth - 1)),
        }
    }

    fn render_key(&self, heads: &BTreeMap<usize, Head>, key: &Key, depth: usize) -> String {
        let name = self.names.functions.get(&key.target).map_or("?", String::as_str);
        let args = key.args.iter().map(|t| self.render(heads, *t, depth)).collect::<Vec<_>>().join(",");
        format!("{name}#{}<{args}>", key.target)
    }

    fn compare(&self, output: &mut String, phase: &str, relation: &str,
               actual: &BTreeSet<Arrival>, expected: &BTreeSet<Arrival>) {
        let heads: BTreeMap<_, _> = self.names.constructors.iter().map(|(&h, &id)| (id, h)).collect();
        for (direction, difference) in [("missing", expected.difference(actual)), ("extra", actual.difference(expected))] {
            for (caller, site, callee) in difference.take(8) {
                writeln!(output, "mismatch\t{phase}\t{relation}\t{direction}\t{}\t{site}\t{}",
                         self.render_key(&heads, caller, 6), self.render_key(&heads, callee, 6)).unwrap();
            }
        }
    }

    fn report(self, output: &mut String, phase: &str, nodes: usize) {
        for (kind, count) in &self.names.unmodeled {
            writeln!(output, "unmodeled\t{phase}\t{kind}\t{count}").unwrap();
        }
        let counts = |output: &mut String, distinct: usize| {
            writeln!(output, "counts\t{phase}\t{nodes}\t{}\t{}\t{distinct}\t{}\t{}\t{}\t{}\t{}",
                     self.sites, self.actual.total, self.terms.len(),
                     self.bodies, self.renamings, self.analyses, self.proof_roots).unwrap();
        };
        for row in &self.limits {
            let (kind, rest) = row.split_once('\t').unwrap();
            writeln!(output, "{kind}\t{phase}\t{rest}").unwrap();
        }
        if let Some(error) = &self.error {
            let value = error.value.map_or("overflow".into(), |n| n.to_string());
            let (file, offset) = self.names.positions.get(&error.site).cloned().unwrap_or_default();
            writeln!(output, "error\t{phase}\t{}\t{file}\t{offset}\t{value}", error.site).unwrap();
            counts(output, self.actual.calls().count());
            return;
        }
        let supplies = self.supplies();
        let headers = self.selector_templates.iter()
            .flat_map(|decl| self.names.headers.get(decl).into_iter().flatten()).cloned().collect();
        // Compare each kind separately. A cached operation covers a logical
        // dependency but contributes no observer event in this phase.
        let model = [
            ("call", &self.direct), ("bound", &self.bound), ("operand", &self.operands),
            ("supply", &self.supplied), ("nominal", &self.nominals), ("field", &self.fields),
            ("selector", &headers), ("materialize", &self.materialize), ("binding", &self.roots),
        ];
        for (kind, expected) in model {
            let mut observed: BTreeSet<_> = self.actual.edges(kind).cloned().collect();
            match kind {
                "supply" => observed.extend(supplies.iter().cloned()),
                "field" => observed.extend(self.reused_fields.iter().cloned()),
                "operand" => observed.extend(self.reused_operands.iter().cloned()),
                _ => {}
            }
            self.compare(output, phase, kind, &observed, expected);
        }
        let observed = self.observed_origins(&supplies);
        writeln!(output, "fields\t{phase}\t{}\t{}\t{}", self.fields.len(), self.actual.edges("field").count(),
                 self.reused_fields.len()).unwrap();
        if observed != self.predicted {
            writeln!(output, "mismatch\t{phase}\torigins\tdiffer\t{}\t{}",
                     observed.by_origin.len(), self.predicted.by_origin.len()).unwrap();
        }

        let mut instances = BTreeMap::new();
        let mut number = |key: &Key| {
            let next = instances.len();
            *instances.entry(key.clone()).or_insert(next)
        };
        let mut relations = Vec::new();
        for kind in ["call", "bound", "operand", "nominal", "materialize", "field", "selector"] {
            relations.extend(self.actual.edges(kind).map(|edge| (kind, edge)));
        }
        for (kind, edges) in [("supply", &supplies), ("cached-field", &self.reused_fields),
                              ("cached-operand", &self.reused_operands)] {
            relations.extend(edges.iter().map(|edge| (kind, edge)));
        }
        for (_, (caller, _, target)) in &relations {
            number(caller);
            number(target);
        }
        for (_, _, target) in self.actual.edges("binding") {
            number(target);
        }
        for (_, key) in &self.seeds {
            number(key);
        }
        for (origin, key) in &self.seeds {
            let (kind, index) = match origin {
                Origin::Site(site) => ("site", site),
                Origin::Ordinary(decl) => ("ordinary", decl),
                Origin::Symbolic(decl) => ("symbolic", decl),
            };
            writeln!(output, "seed\t{phase}\t{kind}\t{index}\t{}", instances[key]).unwrap();
        }
        let mut sites: BTreeSet<usize> = self.names.kinds.keys().copied().collect();
        sites.extend(&self.names.bindings);
        for site in sites {
            let kind = self.names.kinds.get(&site).copied().unwrap_or("binding");
            let (file, offset) = self.names.positions.get(&site).cloned().unwrap_or_default();
            let closed = u8::from(self.names.closed.contains(&site));
            writeln!(output, "site\t{phase}\t{site}\t{kind}\t{closed}\t{file}\t{offset}").unwrap();
        }
        let mut pending = Vec::new();
        for (key, id) in &instances {
            write!(output, "key\t{phase}\t{id}\t{}\t{}", key.target,
                   self.names.functions.get(&key.target).map_or("?", String::as_str)).unwrap();
            for arg in &key.args {
                pending.push(*arg);
                write!(output, "\t{}", arg.0).unwrap();
            }
            writeln!(output).unwrap();
        }
        let heads: BTreeMap<_, _> = self.names.constructors.iter().map(|(&h, &id)| (id, h)).collect();
        let mut seen = BTreeSet::new();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            write!(output, "term\t{phase}\t{}\t", id.0).unwrap();
            let children: &[Id] = match self.terms.node(id) {
                Term::Param(owner, slot) => {
                    write!(output, "param\t{owner}\t{slot}").unwrap();
                    &[]
                }
                Term::Type(head, args) => {
                    match heads[head] {
                        Head::Integer(ty) => write!(output, "{ty:?}"),
                        Head::Float(ty) => write!(output, "{ty:?}"),
                        Head::Nominal(decl) => write!(output, "nominal\t{}", decl.index()),
                        other => write!(output, "{other:?}"),
                    }.unwrap();
                    args
                }
                Term::Function(key) => {
                    write!(output, "function\t{}", key.target).unwrap();
                    &key.args
                }
                Term::Value(tag, n) => {
                    write!(output, "value\t{:?}\t{n}", heads[tag]).unwrap();
                    &[]
                }
                Term::Operation(tag, max, op, a, b) => {
                    write!(output, "op{op}\t{:?}\t{max}\t{}\t{}", heads[tag], a.0, b.0).unwrap();
                    pending.extend([*a, *b]);
                    &[]
                }
            };
            for child in children {
                pending.push(*child);
                write!(output, "\t{}", child.0).unwrap();
            }
            writeln!(output).unwrap();
        }
        for ((target, origin), vectors) in &observed.by_origin {
            let (kind, source) = match origin {
                Origin::Ordinary(i) => ("ordinary", i),
                Origin::Symbolic(i) => ("symbolic", i),
                Origin::Site(i) => ("site", i),
            };
            for args in vectors {
                let id = instances[&Key { target: *target, args: args.clone() }];
                writeln!(output, "origin\t{phase}\t{kind}\t{source}\t{id}").unwrap();
            }
        }
        for (kind, (caller, site, target)) in relations {
            writeln!(output, "edge\t{phase}\t{kind}\t{site}\t{}\t{}\t{}\t{}",
                     self.names.functions.get(&caller.target).map_or("?", String::as_str),
                     self.names.functions.get(&target.target).map_or("?", String::as_str),
                     instances[caller], instances[target]).unwrap();
        }
        for (_, site, key) in self.actual.edges("binding") {
            writeln!(output, "binding\t{phase}\t{site}\t{}", instances[key]).unwrap();
        }
        // Deliver a second relation from the model. Attach the pre-dedup
        // multiplicity of each exact identity for independent replay.
        // Missing keys already have mismatch rows and must remain reportable.
        for (kind, expected) in model {
            for edge @ (caller, site, target) in expected {
                let Some(to) = instances.get(target) else { continue };
                let from = if kind == "binding" {
                    -1
                } else if let Some(&id) = instances.get(caller) {
                    id as i64
                } else {
                    continue;
                };
                writeln!(output, "expected\t{phase}\t{kind}\t{site}\t{from}\t{to}\t{}",
                         self.actual.count(kind, edge)).unwrap();
            }
        }
        for (binding, uses) in &self.names.supplies {
            for (site, slot) in uses {
                writeln!(output, "argument\t{phase}\t{binding}\t{site}\t{slot}").unwrap();
            }
        }
        for &(from, to, component, execution) in &self.components {
            writeln!(output, "component\t{phase}\t{from}\t{to}\t{}\t{}\t{}\t{}",
                     self.name_of(from), self.name_of(to), u8::from(component), u8::from(execution)).unwrap();
        }
        counts(output, self.actual.calls().count());
    }
}

type Patterns = BTreeMap<(usize, usize), (CheckedType, bool)>;
type Field = (usize, usize, usize, GenericSubstitution, GenericSubstitution);

struct Unit {
    target: std::ffi::OsString,
    label: String,
    nodes: usize,
    current: &'static str,
    phases: BTreeMap<&'static str, Phase>,
    patterns: Patterns,
    fields: Vec<Field>,
    preflight_fields: usize,
    cycles: String,
    prefixes: Vec<String>,
}

thread_local! {
    static AUDIT: RefCell<Option<Unit>> = const { RefCell::new(None) };
}

// Module verdicts run on separate threads. Each unit writes its own file.
static UNITS: AtomicUsize = AtomicUsize::new(0);

pub(super) fn begin(nodes: usize, bundle: &crate::source::SourceBundle) {
    let label = bundle.files().iter().map(|file| file.logical_path().as_str()).collect::<Vec<_>>().join(",");
    AUDIT.set(std::env::var_os("EXPANSION_TRACE").map(|target| Unit {
        target, label, nodes, current: "preflight", phases: BTreeMap::new(),
        patterns: BTreeMap::new(), fields: Vec::new(), preflight_fields: 0, cycles: String::new(), prefixes: vec![],
    }));
}

pub(in crate::semantic) fn active() -> bool {
    AUDIT.with_borrow(Option::is_some)
}

// FN-6 rejects a changing cycle before graph capture. Keep its written
// argument and path even though this unit has no instance counts.
pub(super) fn cycle(site: u64, argument: u64, path: &[String]) {
    AUDIT.with_borrow_mut(|audit| {
        if let Some(unit) = audit {
            writeln!(unit.cycles, "cycle\t{}\t{site}\t{argument}\t{}", unit.current, path.join(">")).unwrap();
        }
    });
}

pub(super) fn select(phase: &'static str) {
    AUDIT.with_borrow_mut(|audit| {
        if let Some(unit) = audit {
            if unit.current == "preflight" {
                unit.preflight_fields = unit.fields.len();
            }
            unit.current = phase;
        }
    });
}

// A separate diagnostic invocation for the branching family stops here,
// at the FN-6 written graph, before any inventory, body, or complete walk.
// Exit 86 identifies this research stop. It is never a source verdict.
fn early_stop(graph: &Graph, names: &Names, nodes: usize, argument: &str) -> ! {
    let limit = match argument {
        "A" => Limit::A,
        _ => {
            let k = argument[1..].parse().unwrap();
            match &argument[..1] {
                "B" => Limit::B(k),
                "C" => Limit::C(k),
                _ => panic!("unknown limit"),
            }
        }
    };
    assert!(names.unmodeled.is_empty());
    assert!(names.operands.is_empty(), "this family writes all arguments");
    let started = std::time::Instant::now();
    let walk = graph.bounded(limit).unwrap();
    let ns = started.elapsed().as_nanos();
    let excess = walk.excess.as_ref().expect("the branching prefix must exceed this limit");
    let work = &walk.work;
    let paths = walk.paths().iter().map(|path| path.iter()
        .map(|site| names.positions[site].1.to_string()).collect::<Vec<_>>().join(">"))
        .collect::<Vec<_>>().join(";");
    println!("excess\t{}\t{nodes}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{ns}\t{paths}",
        names.functions[&excess.target], work.distinct_keys, work.expanded_keys, work.expansions,
        work.edges, work.attempts, work.repeats, work.new_terms, walk.pending,
        walk.eligible[&excess.target].len(), excess.vectors.len());
    std::process::exit(86);
}

// Direct, nominal and callback edges generate the instances whose
// places must be typed. An operand-directed operation is a leaf: it can
// add a key and a charge, but never another producer of requests. Run
// this necessary test on the written producers before the first inventory.
// Passing it means "continue", never that a limit has been met.
fn producer_prefix(mut graph: Graph, names: &Names, symbolic: &[Key]) -> Vec<String> {
    for key in symbolic {
        graph.root(Origin::Symbolic(key.target), key.clone());
    }
    for &member in names.members.values() {
        graph.root(Origin::Ordinary(member), Key { target: member, args: vec![] });
    }
    if names.operands.values().any(|&(_, target, _)| !graph.is_leaf(target)) {
        return vec!["mismatch\tproducer\tnonleaf".into()];
    }
    let mut rows = vec![];
    for k in [1, 2, 3, 4, 5, 6, 8] {
        for limit in [if k == 1 { Limit::A } else { Limit::B(k) }, Limit::C(k)] {
            let start = std::time::Instant::now();
            let Ok(walk) = graph.bounded(limit) else { continue };
            let ns = start.elapsed().as_nanos();
            let work = &walk.work;
            let (status, target, width) = match &walk.excess {
                Some(e) => ("excess", names.functions[&e.target].as_str(), e.vectors.len()),
                None => ("continue", "-", 0),
            };
            rows.push(format!("prefix\t{limit:?}\t{status}\t{target}\t{width}\t{}\t{}\t{}\t{}\t{}\t{}\t{ns}",
                              work.distinct_keys, work.expanded_keys, work.expansions, work.edges,
                              work.attempts, work.new_terms));
        }
    }
    rows
}

pub(super) fn written(mut graph: Graph, names: Names, sites: usize, symbolic: Vec<Key>, errors: Vec<ConstError>) {
    AUDIT.with_borrow_mut(|audit| {
        let unit = audit.as_mut().unwrap();
        if let Ok(argument) = std::env::var("EXPANSION_EARLY") {
            assert!(errors.is_empty() && unit.phases.is_empty());
            early_stop(&graph, &names, unit.nodes, &argument);
        }
        if unit.phases.is_empty() && errors.is_empty() {
            unit.prefixes = producer_prefix(graph.clone(), &names, &symbolic);
        }
        if unit.current == "preflight" {
            graph.retain_ordinary(&names.callables);
            graph.omit_sites(&names.body_nominals);
        }
        let phase = Phase::new(graph.clone(), names.clone(), sites, &errors, unit.current);
        assert!(unit.phases.insert(unit.current, phase).is_none());
        if unit.current == "concrete" && !symbolic.is_empty() {
            for key in symbolic {
                graph.root(Origin::Symbolic(key.target), key);
            }
            let mut phase = Phase::new(graph, names, sites, &errors, "symbolic");
            phase.limits = std::mem::take(&mut unit.prefixes);
            assert!(unit.phases.insert("symbolic", phase).is_none());
        }
    });
}

// The selector view activates ordinary nominal roots lazily. This event
// precedes the first field lookup. Ordinary checking roots all declarations.
pub(super) fn ordinary_nominal(declaration: DeclarationId) {
    let _ = observe(|phase| {
        if phase.name == "preflight" {
            let target = declaration.index();
            let key = Key { target, args: vec![] };
            phase.graph.as_mut().unwrap().root(Origin::Ordinary(target), key.clone());
            phase.seeds.push((Origin::Ordinary(target), key));
        }
        Ok(())
    });
}

pub(super) fn activate_member(node: NodeId) {
    let _ = observe(|phase| {
        if let Some(&member) = phase.names.members.get(&node.index()) {
            phase.active_members.insert(member);
        }
        Ok(())
    });
}

// The selector driver may request only a symbolic header, with no
// corresponding function instance or executable body.
pub(super) fn selector_signature(declaration: DeclarationId) {
    let _ = observe(|phase| {
        phase.selector_templates.insert(declaration.index());
        Ok(())
    });
}

fn observe(record: impl FnOnce(&mut Phase) -> Result<(), CheckStop>) -> Result<(), CheckStop> {
    AUDIT.with_borrow_mut(|audit| {
        let Some(unit) = audit else { return Ok(()) };
        let Some(phase) = unit.phases.get_mut(unit.current) else { return Ok(()) };
        record(phase)
    })
}

pub(super) fn call(cx: &TypeContext<'_>, caller: &FunctionSignature, site: NodeId,
                   target: DeclarationId, values: &GenericSubstitution) -> Result<(), CheckStop> {
    record_call("call", cx, caller, site, target, values)
}

fn record_call(kind: &'static str, cx: &TypeContext<'_>, caller: &FunctionSignature, site: NodeId,
               target: DeclarationId, values: &GenericSubstitution) -> Result<(), CheckStop> {
    observe(|phase| {
        let source = phase.key(cx, caller)?;
        let destination = Key { target: target.index(), args: phase.arguments(cx, values)? };
        phase.actual.record(kind, (source, site.index(), destination));
        Ok(())
    })
}

// The projection table names which component of the selected place types
// each parameter. Keep those inputs only at the ordinary or canonical
// body. A parameter renamed from a different template is not canonical.
pub(super) fn selected(cx: &TypeContext<'_>, caller: &FunctionSignature, site: NodeId,
                       slot: usize, operand: CheckedType, element: bool) -> Result<(), CheckStop> {
    AUDIT.with_borrow_mut(|audit| {
        let Some(unit) = audit else { return Ok(()) };
        let Some(phase) = unit.phases.get_mut(unit.current) else { return Ok(()) };
        let source = phase.key(cx, caller)?;
        if source.args.iter().enumerate().all(|(i, id)|
            phase.terms.node(*id) == &Term::Param(source.target, i))
        {
            let previous = unit.patterns.insert((site.index(), slot), (operand, element));
            if previous.is_some_and(|value| value != (operand, element)) {
                *phase.names.unmodeled.entry("inconsistent operand".into()).or_default() += 1;
            }
        }
        Ok(())
    })
}

pub(super) fn operand(cx: &TypeContext<'_>, caller: &FunctionSignature, site: NodeId,
                      target: DeclarationId, values: &GenericSubstitution) -> Result<(), CheckStop> {
    record_call("operand", cx, caller, site, target, values)
}

// Read the component adjacency after the FN-9 augmentation, and the
// statement calls before it. Neither edge is inferred from an argument.
pub(in crate::semantic) fn component_edges(functions: &[&CheckedFunction],
        calls: &[crate::semantic::entailment::ConcreteCallOccurrence], graph: &[Vec<usize>]) {
    let _ = observe(|phase| {
        let execution: BTreeSet<_> = calls.iter()
            .map(|call| (call.caller.0 as usize, call.callee.0 as usize)).collect();
        for (index, function) in functions.iter().enumerate() {
            for actual in &function.function_actuals {
                let target = actual.0 as usize;
                phase.components.insert((function.declaration.index(), functions[target].declaration.index(),
                                         graph[index].contains(&target), execution.contains(&(index, target))));
            }
        }
        Ok(())
    });
}

pub(super) fn bound(cx: &TypeContext<'_>, caller: &FunctionSignature, site: NodeId,
                    argument: FunctionArgument) -> Result<(), CheckStop> {
    observe(|phase| {
        let Some(destination) = phase.reference(cx, argument)? else { return Ok(()) };
        let source = phase.key(cx, caller)?;
        phase.actual.record("bound", (source, site.index(), destination));
        Ok(())
    })
}

pub(super) fn actual(cx: &TypeContext<'_>, owner: DeclarationId, values: &GenericSubstitution,
                     key: GenericParameterKey, argument: FunctionArgument) -> Result<(), CheckStop> {
    observe(|phase| {
        let Some(function) = phase.reference(cx, argument)? else { return Ok(()) };
        let instance = Key { target: owner.index(), args: phase.arguments(cx, values)? };
        let Some(&(_, slot)) = phase.names.parameters.get(&key) else { return Ok(()) };
        phase.actual.record("materialize", (instance, slot, function));
        Ok(())
    })
}

// A nominal instance requested where its type or constructor is written.
pub(super) fn nominal(cx: &TypeContext<'_>, site: NodeId, target: DeclarationId,
                      caller: &GenericSubstitution, instance: &GenericSubstitution) -> Result<(), CheckStop> {
    AUDIT.with_borrow_mut(|audit| {
        let Some(unit) = audit else { return Ok(()) };
        let Some(phase) = unit.phases.get_mut(unit.current) else { return Ok(()) };
        // A nominal without parameters has its one instance.
        if instance.entries().is_empty() {
            return Ok(());
        }
        let Some(&owner) = phase.names.owners.get(&site.index()) else {
            let location = cx.declarations.tree.coordinate(site)?;
            let file = cx.declarations.resolved.syntax().classified_bundle().source_bundle()
                .file(location.source()).unwrap().logical_path().as_str().to_owned();
            *phase.names.unmodeled.entry(format!("nominal {file}:{}", location.start().value())).or_default() += 1;
            return Ok(());
        };
        let source = Key { target: owner, args: phase.arguments(cx, caller)? };
        let destination = Key { target: target.index(), args: phase.arguments(cx, instance)? };
        let arrival = (source, site.index(), destination);
        let owner_role = cx.declarations.resolved.declarations()[owner].role();
        if matches!(owner_role, crate::DeclarationRole::Struct | crate::DeclarationRole::Enum) {
            unit.fields.push((owner, site.index(), target.index(), caller.clone(), instance.clone()));
            phase.actual.record("field", arrival);
        } else if phase.name != "symbolic" && arrival.0.args.iter().any(|t| phase.terms.is_open(*t)) {
            // A transient selector or formal signature has no callable
            // body in this view. Compare against the selected header.
            phase.actual.record("selector", arrival);
        } else {
            phase.actual.record("nominal", arrival);
        }
        Ok(())
    })
}

pub(super) fn binding(cx: &TypeContext<'_>, site: NodeId, argument: FunctionArgument) -> Result<(), CheckStop> {
    observe(|phase| {
        let Some(key) = phase.reference(cx, argument)? else { return Ok(()) };
        phase.actual.record("binding", binding_edge(site.index(), key));
        Ok(())
    })
}

pub(super) fn body(cx: &TypeContext<'_>, signature: &FunctionSignature,
                   renamed: bool, bodyless: bool) -> Result<(), CheckStop> {
    observe(|phase| {
        if renamed {
            let key = phase.key(cx, signature)?;
            phase.renamed.insert(key);
        }
        phase.renamings += usize::from(renamed);
        phase.bodies += usize::from(!renamed && !bodyless);
        Ok(())
    })
}

pub(super) fn analysis(roots: usize) {
    let _ = observe(|phase| {
        phase.analyses += 1;
        phase.proof_roots += roots;
        Ok(())
    });
}

pub(super) fn finish<T>(cx: &TypeContext<'_>, result: &Result<T, CheckStop>) {
    let Some(unit) = AUDIT.take() else { return };
    let outcome = match result {
        Ok(_) => "accept".to_owned(),
        Err(CheckStop::Issue(issue)) => format!("reject {:?}", issue.rule),
        Err(CheckStop::Unsupported(_)) => "unsupported".to_owned(),
        Err(CheckStop::ReferenceSummaryChanged) => "retry".to_owned(),
        Err(_) => "stop".to_owned(),
    };
    let mut output = format!("unit\t{}\t{outcome}\n", unit.label);
    output.push_str(&unit.cycles);
    for (name, mut phase) in unit.phases {
        phase.header_roots();
        phase.reuse_operands();
        let fields = if name == "preflight" { &unit.fields[..unit.preflight_fields] } else { &unit.fields[..] };
        if phase.field_cache(cx, fields).is_err() || phase.predict(cx, &unit.patterns).is_err() {
            writeln!(output, "mismatch\t{name}\tmodel\tincomplete").unwrap();
        }
        phase.report(&mut output, name, unit.nodes);
    }
    let number = UNITS.fetch_add(1, Ordering::Relaxed);
    let path = std::path::Path::new(&unit.target).join(format!("unit-{number}.tsv"));
    std::fs::write(path, output).unwrap();
}
