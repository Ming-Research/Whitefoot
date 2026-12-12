//! Direct-call comparison in a private compiler copy. One typed inventory
//! supplies the observations for one resolved unit. Only the written side
//! can add roots or edges to the input graph.
use super::generics::{GenericArgument, GenericParameterKey, GenericSubstitution};
use super::{CheckStop, CheckedType, DeclarationId, FunctionSignature, NodeId, PreludeType, TypeContext};
use crate::semantic::model::{FloatType, IntegerType};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::Write;

pub(super) mod model;
use model::{Counts, Graph, Id, Key, Origin, Term, Terms};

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
}

#[derive(Default, Clone)]
pub(super) struct Names {
    pub parameters: HashMap<GenericParameterKey, (usize, usize)>,
    pub functions: BTreeMap<usize, String>,
    pub closed: BTreeSet<usize>,
    constructors: HashMap<Head, usize>,
}

impl Names {
    pub fn intern(&mut self, terms: &mut Terms, head: Head, children: Vec<Id>) -> Id {
        let next = self.constructors.len();
        let decl = *self.constructors.entry(head).or_insert(next);
        terms.intern(Term::Type(decl, children))
    }
}

type Arrival = (Key, usize, Key);

#[derive(Default)]
struct Phase {
    names: Names,
    terms: Terms,
    types: HashMap<CheckedType, Id>,
    expected: BTreeSet<Arrival>,
    actual: BTreeSet<Arrival>,
    seeds: Vec<(Origin, Key)>,
    predicted: Counts,
    positions: BTreeMap<usize, (String, u64)>,
    sites: usize,
    requests: usize,
    bodies: usize,
    renamings: usize,
    analyses: usize,
    roots: usize,
}

impl Phase {
    fn predict(graph: &Graph, names: Names, sites: usize) -> Self {
        let full = graph.complete().expect("invalid written argument");
        let mut expected = BTreeSet::new();
        for (caller, edges) in full.requests {
            for edge in edges {
                expected.insert((caller.clone(), edge.site, edge.key));
            }
        }
        Self { names, sites, terms: full.terms, expected, seeds: graph.seeds().to_vec(),
               predicted: full.counts, ..Self::default() }
    }

    // Checked arguments contain local inventory indices. Follow a child
    // once, even when both fields of every constructor name that child.
    fn ty(&mut self, cx: &TypeContext<'_>, ty: CheckedType) -> Result<Id, CheckStop> {
        if let Some(&id) = self.types.get(&ty) {
            return Ok(id);
        }
        let id = match ty {
            CheckedType::Generic(d) | CheckedType::GenericInt(d) | CheckedType::GenericFloat(d) => {
                let (owner, slot) = self.names.parameters[&GenericParameterKey::Source(d)];
                self.terms.param(owner, slot)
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
                        _ => panic!("unmodeled nominal {nominal:?}"),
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
                    _ => panic!("unmodeled type {other:?}"),
                };
                self.names.intern(&mut self.terms, head, vec![])
            }
        };
        self.types.insert(ty, id);
        Ok(id)
    }

    fn arguments(&mut self, cx: &TypeContext<'_>, values: &GenericSubstitution)
        -> Result<Vec<Id>, CheckStop>
    {
        assert!(values.region_arguments().is_empty(), "region axis in trace");
        values.entries().iter().map(|(_, value)| match value {
            GenericArgument::Type(ty) => self.ty(cx, *ty),
            _ => panic!("unmodeled checked argument {value:?}"),
        }).collect()
    }

    // Reconstruct membership from the actual edges and lexical reset sites.
    // In particular, never take the origin of a shared key from its first caller.
    fn observed_origins(&self) -> Counts {
        let mut incoming = BTreeMap::<&Key, BTreeSet<Origin>>::new();
        let mut outgoing = BTreeMap::<&Key, Vec<(usize, &Key)>>::new();
        for (caller, site, callee) in &self.actual {
            outgoing.entry(caller).or_default().push((*site, callee));
        }
        let mut work: std::collections::VecDeque<_> =
            self.seeds.iter().map(|(origin, key)| (key, *origin)).collect();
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

    fn report(self, output: &mut impl Write, phase: &str, nodes: usize) {
        if self.actual != self.expected {
            panic!("{phase} missing {:?}, extra {:?}",
                   self.expected.difference(&self.actual).next(),
                   self.actual.difference(&self.expected).next());
        }
        let observed = self.observed_origins();
        assert_eq!(observed, self.predicted, "{phase} origin membership");
        let mut instances = BTreeMap::new();
        for (caller, _, target) in &self.actual {
            for key in [caller, target] {
                let next = instances.len();
                instances.entry(key.clone()).or_insert(next);
            }
        }
        for (site, (file, offset)) in &self.positions {
            writeln!(output, "site\t{phase}\t{site}\t{file}\t{offset}").unwrap();
        }
        let mut pending = Vec::new();
        for (key, id) in &instances {
            write!(output, "key\t{phase}\t{id}\t{}\t{}", key.target,
                   self.names.functions[&key.target]).unwrap();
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
                Term::Value(ty, n) => {
                    write!(output, "value\t{ty}\t{n}").unwrap();
                    &[]
                }
                Term::Operation(ty, max, op, a, b) => {
                    write!(output, "op{op}\t{ty}\t{max}\t{}\t{}", a.0, b.0).unwrap();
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
        for ((target, origin), vectors) in observed.by_origin {
            let (kind, source) = match origin {
                Origin::Ordinary(i) => ("ordinary", i),
                Origin::Symbolic(i) => ("symbolic", i),
                Origin::Site(i) => ("site", i),
            };
            for args in vectors {
                let id = instances[&Key { target, args }];
                writeln!(output, "origin\t{phase}\t{kind}\t{source}\t{id}").unwrap();
            }
        }
        for (caller, site, target) in &self.actual {
            writeln!(output, "edge\t{phase}\t{site}\t{}\t{}\t{}\t{}",
                     self.names.functions[&caller.target], self.names.functions[&target.target],
                     instances[caller], instances[target]).unwrap();
        }
        writeln!(output, "counts\t{phase}\t{nodes}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                 self.sites, self.requests, self.actual.len(), self.terms.len(),
                 self.bodies, self.renamings, self.analyses, self.roots).unwrap();
    }
}

struct Unit {
    target: std::ffi::OsString,
    nodes: usize,
    current: &'static str,
    phases: BTreeMap<&'static str, Phase>,
}

thread_local! {
    static AUDIT: RefCell<Option<Unit>> = const { RefCell::new(None) };
}

pub(super) fn begin(nodes: usize) {
    AUDIT.set(std::env::var_os("EXPANSION_TRACE").map(|target| Unit {
        target, nodes, current: "preflight", phases: BTreeMap::new(),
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

pub(super) fn written(mut graph: Graph, names: Names, sites: usize, symbolic: Vec<Key>) {
    AUDIT.with_borrow_mut(|audit| {
        let unit = audit.as_mut().unwrap();
        let phase = Phase::predict(&graph, names.clone(), sites);
        assert!(unit.phases.insert(unit.current, phase).is_none());
        if unit.current == "concrete" && !symbolic.is_empty() {
            for key in symbolic {
                graph.root(Origin::Symbolic(key.target), key);
            }
            let phase = Phase::predict(&graph, names, sites);
            assert!(unit.phases.insert("symbolic", phase).is_none());
        }
    });
}

pub(super) fn call(cx: &TypeContext<'_>, caller: &FunctionSignature, site: NodeId,
                   target: DeclarationId, values: &GenericSubstitution) -> Result<(), CheckStop> {
    AUDIT.with_borrow_mut(|audit| {
        if let Some(unit) = audit {
            let phase = unit.phases.get_mut(unit.current).unwrap();
            let coordinate = cx.declarations.tree.coordinate(site)?;
            let bundle = cx.declarations.resolved.syntax().classified_bundle().source_bundle();
            let file = bundle.file(coordinate.source()).unwrap();
            phase.positions.entry(site.index()).or_insert_with(||
                (file.logical_path().as_str().to_owned(), coordinate.start().value()));
            let source = Key {
                target: caller.declaration.index(),
                args: phase.arguments(cx, &caller.substitution)?,
            };
            let destination = Key { target: target.index(), args: phase.arguments(cx, values)? };
            phase.requests += 1;
            phase.actual.insert((source, site.index(), destination));
        }
        Ok(())
    })
}

pub(super) fn body(renamed: bool, bodyless: bool) {
    AUDIT.with_borrow_mut(|audit| {
        if let Some(unit) = audit {
            let phase = unit.phases.get_mut(unit.current).unwrap();
            phase.renamings += usize::from(renamed);
            phase.bodies += usize::from(!renamed && !bodyless);
        }
    });
}

pub(super) fn analysis(roots: usize) {
    AUDIT.with_borrow_mut(|audit| {
        if let Some(unit) = audit {
            let phase = unit.phases.get_mut(unit.current).unwrap();
            phase.analyses += 1;
            phase.roots += roots;
        }
    });
}

pub(super) fn finish() {
    if let Some(unit) = AUDIT.take() {
        let mut output = std::fs::OpenOptions::new().create(true).append(true).open(unit.target).unwrap();
        for (name, phase) in unit.phases {
            phase.report(&mut output, name, unit.nodes);
        }
    }
}
