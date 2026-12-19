//! Request comparison in a private compiler copy. One typed inventory
//! supplies the observations for one checked unit. Only the written side
//! can add roots or edges to the input graph.
use super::behavior::FunctionArgument;
use super::generics::{GenericArgument, GenericParameterKey, GenericSubstitution};
use super::{CheckStop, CheckedType, DeclarationId, FunctionSignature, NodeId, PreludeType, TypeContext};
use crate::semantic::model::{CheckedConst, FloatType, IntegerType};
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
    pub bindings: BTreeSet<usize>,
    // The template a nominal site is written in, which requests it.
    pub owners: BTreeMap<usize, usize>,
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

#[derive(Default)]
struct Phase {
    names: Names,
    terms: Terms,
    types: HashMap<CheckedType, Id>,
    error: Option<ConstError>,
    // Model: call and bound requests, supply-site requests, the functions
    // each reached instance names, and the binding roots.
    expected: BTreeSet<Arrival>,
    supplied: BTreeSet<Arrival>,
    nominals: BTreeSet<Arrival>,
    fields: BTreeSet<Arrival>,
    materialize: BTreeSet<Arrival>,
    roots: BTreeSet<(usize, Key)>,
    // Observer: the same relations from the compiler's requests.
    actual: BTreeSet<Arrival>,
    observed_nominals: BTreeSet<Arrival>,
    observed_fields: BTreeSet<Arrival>,
    name: &'static str,
    materialized: BTreeSet<Arrival>,
    bound_roots: BTreeSet<(usize, Key)>,
    seeds: Vec<(Origin, Key)>,
    predicted: Counts,
    // The structural limits over the same graph, as written rows.
    limits: Vec<String>,
    sites: usize,
    requests: usize,
    bodies: usize,
    renamings: usize,
    analyses: usize,
    proof_roots: usize,
}

impl Phase {
    fn predict(graph: &Graph, names: Names, sites: usize, errors: &[ConstError], name: &'static str) -> Self {
        let mut phase = Self { names, sites, name, seeds: graph.seeds().to_vec(), ..Self::default() };
        let full = match errors.first().cloned().map_or_else(|| graph.complete(), Err) {
            Ok(full) => full,
            Err(error) => {
                phase.error = Some(error);
                phase.terms = graph.terms.clone();
                return phase;
            }
        };
        for (caller, edges) in &full.requests {
            for edge in edges {
                let arrival = (caller.clone(), edge.site, edge.key.clone());
                match phase.names.kinds.get(&edge.site) {
                    Some(&"supply") => phase.supplied.insert(arrival),
                    Some(&"nominal") => phase.nominals.insert(arrival),
                    Some(&"field") => phase.fields.insert(arrival),
                    _ => phase.expected.insert(arrival),
                };
            }
            // Every instance with a function argument materializes it.
            for (slot, arg) in caller.args.iter().enumerate() {
                if let Term::Function(function) = full.terms.node(*arg) {
                    phase.materialize.insert((caller.clone(), slot, function.clone()));
                }
            }
        }
        for (origin, key) in graph.seeds() {
            if let Origin::Site(site) = origin && phase.names.bindings.contains(site) {
                phase.roots.insert((*site, key.clone()));
            }
        }
        phase.limits = phase.limit_rows(graph, &full.counts);
        phase.terms = full.terms;
        phase.predicted = full.counts;
        phase
    }

    // The least K each pooled and per-origin limit accepts, for every target
    // and for function targets, then the first refusal at fixed limits with
    // the written sites of each refused vector's path.
    fn limit_rows(&self, graph: &Graph, counts: &Counts) -> Vec<String> {
        let eligible = graph.eligible();
        let mut rows = Vec::new();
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
        }
        let place = |site: &usize| self.names.positions.get(site)
            .map_or_else(|| format!("?{site}"), |(file, offset)| format!("{file}:{offset}"));
        for limit in [Limit::A, Limit::B(2), Limit::B(4), Limit::B(8), Limit::C(1), Limit::C(2), Limit::C(4), Limit::C(8)] {
            let row = match graph.bounded(limit) {
                Err(error) => format!("walk\t{limit:?}\terror\t{}", place(&error.site)),
                Ok(walk) => {
                    let work = &walk.work;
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
                        write!(row, "\t{name}\t{}\t{origin}\t{}\t{}",
                               u8::from(self.names.callables.contains(&excess.target)),
                               excess.vectors.len(), paths.join(";")).unwrap();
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
            other => {
                let head = match other {
                    CheckedType::Integer(ty) => Head::Integer(ty),
                    CheckedType::Float(ty) => Head::Float(ty),
                    CheckedType::Unit => Head::Unit,
                    CheckedType::Bool => Head::Bool,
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

    // The compiler reads a supplied function from its instance's
    // substitution. Its written site is a position of a parent application,
    // so read the function there in the parent's observed destination.
    fn supplies(&self) -> BTreeSet<Arrival> {
        let mut by_site = BTreeMap::<usize, BTreeSet<(Key, Key)>>::new();
        for (caller, site, callee) in &self.actual {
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
        for (caller, site, callee) in self.actual.iter().chain(supplies).chain(&self.observed_nominals) {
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
                     self.sites, self.requests, self.terms.len(),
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
            counts(output, self.actual.len());
            return;
        }
        let supplies = self.supplies();
        self.compare(output, phase, "request", &self.actual, &self.expected);
        self.compare(output, phase, "supply", &supplies, &self.supplied);
        self.compare(output, phase, "nominal", &self.observed_nominals, &self.nominals);
        self.compare(output, phase, "materialized", &self.materialized, &self.materialize);
        let as_arrivals = |roots: &BTreeSet<(usize, Key)>| -> BTreeSet<Arrival> {
            roots.iter().map(|(site, key)| (Key { target: usize::MAX, args: vec![] }, *site, key.clone())).collect()
        };
        self.compare(output, phase, "binding", &as_arrivals(&self.bound_roots), &as_arrivals(&self.roots));
        let observed = self.observed_origins(&supplies);
        // Origins are compared on function targets: no path through a field
        // request reaches one, so the field requests, reported as counts,
        // cannot change them.
        let callable = |counts: &Counts| Counts {
            by_origin: counts.by_origin.iter().filter(|((target, _), _)| self.names.callables.contains(target))
                .map(|(key, vectors)| (*key, vectors.clone())).collect(),
            union: counts.union.iter().filter(|(target, _)| self.names.callables.contains(target))
                .map(|(key, vectors)| (*key, vectors.clone())).collect(),
        };
        writeln!(output, "fields\t{phase}\t{}\t{}", self.fields.len(), self.observed_fields.len()).unwrap();
        if callable(&observed) != callable(&self.predicted) {
            writeln!(output, "mismatch\t{phase}\torigins\tdiffer\t{}\t{}",
                     observed.by_origin.len(), self.predicted.by_origin.len()).unwrap();
        }

        let mut instances = BTreeMap::new();
        let mut number = |key: &Key| {
            let next = instances.len();
            *instances.entry(key.clone()).or_insert(next)
        };
        let relations: Vec<(&str, &BTreeSet<Arrival>)> =
            vec![("call", &self.actual), ("supply", &supplies), ("nominal", &self.observed_nominals),
                 ("materialize", &self.materialized)];
        for (_, relation) in &relations {
            for (caller, _, callee) in relation.iter() {
                number(caller);
                number(callee);
            }
        }
        for (_, key) in &self.bound_roots {
            number(key);
        }
        for (_, key) in &self.seeds {
            number(key);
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
        for (kind, relation) in relations {
            for (caller, site, target) in relation {
                // A materialization's position is the argument slot, not a site.
                let kind = if kind == "call" {
                    self.names.kinds.get(site).copied().unwrap_or("unwritten")
                } else {
                    kind
                };
                writeln!(output, "edge\t{phase}\t{kind}\t{site}\t{}\t{}\t{}\t{}",
                         self.names.functions.get(&caller.target).map_or("?", String::as_str),
                         self.names.functions.get(&target.target).map_or("?", String::as_str),
                         instances[caller], instances[target]).unwrap();
            }
        }
        for (site, key) in &self.bound_roots {
            writeln!(output, "binding\t{phase}\t{site}\t{}", instances[key]).unwrap();
        }
        counts(output, self.actual.len());
    }
}

struct Unit {
    target: std::ffi::OsString,
    label: String,
    nodes: usize,
    current: &'static str,
    phases: BTreeMap<&'static str, Phase>,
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
    }));
}

pub(super) fn active() -> bool {
    AUDIT.with_borrow(Option::is_some)
}

pub(super) fn select(phase: &'static str) {
    AUDIT.with_borrow_mut(|audit| {
        if let Some(unit) = audit {
            unit.current = phase;
        }
    });
}

pub(super) fn written(mut graph: Graph, names: Names, sites: usize, symbolic: Vec<Key>, errors: Vec<ConstError>) {
    AUDIT.with_borrow_mut(|audit| {
        let unit = audit.as_mut().unwrap();
        let phase = Phase::predict(&graph, names.clone(), sites, &errors, unit.current);
        assert!(unit.phases.insert(unit.current, phase).is_none());
        if unit.current == "concrete" && !symbolic.is_empty() {
            for key in symbolic {
                graph.root(Origin::Symbolic(key.target), key);
            }
            let phase = Phase::predict(&graph, names, sites, &errors, "symbolic");
            assert!(unit.phases.insert("symbolic", phase).is_none());
        }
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
    observe(|phase| {
        let source = phase.key(cx, caller)?;
        let destination = Key { target: target.index(), args: phase.arguments(cx, values)? };
        phase.requests += 1;
        phase.actual.insert((source, site.index(), destination));
        Ok(())
    })
}

pub(super) fn bound(cx: &TypeContext<'_>, caller: &FunctionSignature, site: NodeId,
                    argument: FunctionArgument) -> Result<(), CheckStop> {
    observe(|phase| {
        let Some(destination) = phase.reference(cx, argument)? else { return Ok(()) };
        let source = phase.key(cx, caller)?;
        phase.requests += 1;
        phase.actual.insert((source, site.index(), destination));
        Ok(())
    })
}

pub(super) fn supply(cx: &TypeContext<'_>, owner: &FunctionSignature, key: GenericParameterKey,
                     argument: FunctionArgument) -> Result<(), CheckStop> {
    if owner.formal_parameter.is_some() {
        return Ok(());
    }
    observe(|phase| {
        let Some(function) = phase.reference(cx, argument)? else { return Ok(()) };
        let instance = phase.key(cx, owner)?;
        let Some(&(_, slot)) = phase.names.parameters.get(&key) else { return Ok(()) };
        phase.requests += 1;
        phase.materialized.insert((instance, slot, function));
        Ok(())
    })
}

// A nominal instance requested where its type or constructor is written.
pub(super) fn nominal(cx: &TypeContext<'_>, site: NodeId, target: DeclarationId,
                      caller: &GenericSubstitution, instance: &GenericSubstitution) -> Result<(), CheckStop> {
    observe(|phase| {
        // A nominal without parameters has its one instance.
        if instance.entries().is_empty() {
            return Ok(());
        }
        let Some(&owner) = phase.names.owners.get(&site.index()) else {
            *phase.names.unmodeled.entry("observed nominal site".into()).or_default() += 1;
            return Ok(());
        };
        let source = Key { target: owner, args: phase.arguments(cx, caller)? };
        let destination = Key { target: target.index(), args: phase.arguments(cx, instance)? };
        phase.requests += 1;
        let arrival = (source, site.index(), destination);
        if phase.names.kinds.get(&site.index()) == Some(&"field") {
            phase.observed_fields.insert(arrival);
        } else if phase.name == "preflight" && arrival.0.args.iter().any(|t| phase.terms.is_open(*t)) {
            // Selector preflight forms each postcondition's symbolic
            // signature; its discovery itself takes concrete instances only.
            *phase.names.unmodeled.entry("preflight symbolic nominal".into()).or_default() += 1;
        } else {
            phase.observed_nominals.insert(arrival);
        }
        Ok(())
    })
}

pub(super) fn binding(cx: &TypeContext<'_>, site: NodeId, argument: FunctionArgument) -> Result<(), CheckStop> {
    observe(|phase| {
        let Some(key) = phase.reference(cx, argument)? else { return Ok(()) };
        phase.requests += 1;
        phase.bound_roots.insert((site.index(), key));
        Ok(())
    })
}

pub(super) fn body(renamed: bool, bodyless: bool) {
    let _ = observe(|phase| {
        phase.renamings += usize::from(renamed);
        phase.bodies += usize::from(!renamed && !bodyless);
        Ok(())
    });
}

pub(super) fn analysis(roots: usize) {
    let _ = observe(|phase| {
        phase.analyses += 1;
        phase.proof_roots += roots;
        Ok(())
    });
}

pub(super) fn finish<T>(result: &Result<T, CheckStop>) {
    let Some(unit) = AUDIT.take() else { return };
    let outcome = match result {
        Ok(_) => "accept".to_owned(),
        Err(CheckStop::Issue(issue)) => format!("reject {:?}", issue.rule),
        Err(CheckStop::Unsupported(_)) => "unsupported".to_owned(),
        Err(CheckStop::ReferenceSummaryChanged) => "retry".to_owned(),
        Err(_) => "stop".to_owned(),
    };
    let mut output = format!("unit\t{}\t{outcome}\n", unit.label);
    for (name, phase) in unit.phases {
        phase.report(&mut output, name, unit.nodes);
    }
    let number = UNITS.fetch_add(1, Ordering::Relaxed);
    let path = std::path::Path::new(&unit.target).join(format!("unit-{number}.tsv"));
    std::fs::write(path, output).unwrap();
}
