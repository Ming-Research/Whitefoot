//! Expansion over resolved applications. The adapter supplies one declaration
//! table and one site table per checking context. A site identifies both
//! the binding and the use where a group abbreviates the application.
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type Decl = usize;
type Site = usize;
type Vector = Vec<Id>;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Id(pub(super) usize);

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Key {
    pub target: Decl,
    pub args: Vector,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Term {
    Param(Decl, usize),
    Type(Decl, Vector),
    Function(Key),
    Value(Decl, u64),
    // Integer type, largest allowed value, operator and ordered operands.
    Operation(Decl, u64, char, Id, Id),
}

impl Term {
    fn children(&self) -> &[Id] {
        match self {
            Self::Type(_, children) => children,
            Self::Function(key) => &key.args,
            Self::Param(..) | Self::Value(..) => &[],
            Self::Operation(..) => unreachable!("binary operands handled separately"),
        }
    }
}

#[derive(Clone, Default)]
pub struct Terms {
    ids: BTreeMap<Term, Id>,
    nodes: Vec<Term>,
    open: Vec<bool>,
}

impl Terms {
    pub(super) fn node(&self, id: Id) -> &Term {
        &self.nodes[id.0]
    }

    pub fn is_open(&self, id: Id) -> bool {
        self.open[id.0]
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    // Translate between independent traversal orders by exact structure.
    // A local integer is meaningful only in the table that allocated it.
    pub fn import(&mut self, source: &Self) -> Vec<Id> {
        let mut ids = Vec::new();
        for node in &source.nodes {
            let get = |t: &Id| ids[t.0];
            let translated = match node {
                Term::Type(decl, args) => Term::Type(*decl, args.iter().map(get).collect()),
                Term::Function(key) => Term::Function(Key {
                    target: key.target,
                    args: key.args.iter().map(get).collect(),
                }),
                Term::Operation(ty, max, op, a, b) => Term::Operation(*ty, *max, *op, get(a), get(b)),
                _ => node.clone(),
            };
            ids.push(self.intern(translated));
        }
        ids
    }

    pub fn atom(&mut self, decl: Decl) -> Id {
        self.intern(Term::Type(decl, Vec::new()))
    }

    pub fn param(&mut self, decl: Decl, slot: usize) -> Id {
        self.intern(Term::Param(decl, slot))
    }

    pub fn intern(&mut self, term: Term) -> Id {
        if let Some(&id) = self.ids.get(&term) {
            return id;
        }
        let open = match &term {
            Term::Param(..) => true,
            Term::Operation(_, _, _, x, y) => self.open[x.0] || self.open[y.0],
            other => other.children().iter().any(|id| self.open[id.0]),
        };
        let id = Id(self.nodes.len());
        self.ids.insert(term.clone(), id);
        self.nodes.push(term);
        self.open.push(open);
        id
    }

    pub fn operation(&mut self, ty: Decl, max: u64, op: char, x: Id, y: Id, site: Site)
        -> Result<Id, ConstError>
    {
        let (Term::Value(_, a), Term::Value(_, b)) = (&self.nodes[x.0], &self.nodes[y.0]) else {
            return Ok(self.intern(Term::Operation(ty, max, op, x, y)));
        };
        let value = match op {
            '+' => a.checked_add(*b),
            '-' => a.checked_sub(*b),
            '*' => a.checked_mul(*b),
            '/' => a.checked_div(*b),
            '%' => a.checked_rem(*b),
            _ => unreachable!("resolved CONST-1 operator"),
        };
        match value {
            Some(n) if n <= max => Ok(self.intern(Term::Value(ty, n))),
            _ => Err(ConstError { site, value }),
        }
    }

    // Collect each written subterm once. Child IDs precede parent IDs.
    // A substituted operand can refer to an entire shared tree. Do not
    // visit that tree or substitute inside it again.
    pub(super) fn substitute(&mut self, caller: &Key, pattern: &Key, site: Site) -> Result<Key, ConstError> {
        let mut needed = BTreeSet::new();
        let mut todo = pattern.args.clone();
        while let Some(id) = todo.pop() {
            if self.open[id.0] && needed.insert(id) {
                match &self.nodes[id.0] {
                    Term::Operation(_, _, _, a, b) => todo.extend([*a, *b]),
                    node => todo.extend_from_slice(node.children()),
                }
            }
        }
        let mut replacements = BTreeMap::<Id, Id>::new();
        for id in needed {
            let get = |t: Id| replacements.get(&t).copied().unwrap_or(t);
            let replacement = match self.nodes[id.0].clone() {
                Term::Param(decl, slot) => {
                    assert_eq!(decl, caller.target);
                    caller.args[slot]
                }
                Term::Type(decl, children) => {
                    self.intern(Term::Type(decl, children.into_iter().map(get).collect()))
                }
                Term::Function(mut key) => {
                    key.args = key.args.into_iter().map(get).collect();
                    self.intern(Term::Function(key))
                }
                Term::Operation(ty, max, op, a, b) => self.operation(ty, max, op, get(a), get(b), site)?,
                Term::Value(..) => unreachable!("a value is closed"),
            };
            replacements.insert(id, replacement);
        }
        let args = pattern.args.iter().map(|t| *replacements.get(t).unwrap_or(t)).collect();
        Ok(Key { target: pattern.target, args })
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Origin {
    Ordinary(Decl),
    Symbolic(Decl),
    Site(Site),
}

type State = (Origin, Key);
type Eligible = BTreeMap<Decl, BTreeSet<Origin>>;

#[derive(Clone)]
enum Edge {
    Apply { site: Site, pattern: Key, closed: bool },
    Bound { site: Site, slot: usize, possible: BTreeSet<Decl> },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Request {
    pub site: Site,
    pub key: Key,
    pub closed: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConstError {
    pub site: Site,
    pub value: Option<u64>,
}

impl Edge {
    fn resolve(&self, caller: &Key, terms: &mut Terms) -> Result<Option<Request>, ConstError> {
        match self {
            Self::Apply { site, pattern, closed } => {
                let key = terms.substitute(caller, pattern, *site)?;
                Ok(Some(Request { site: *site, key, closed: *closed }))
            }
            Self::Bound { site, slot, possible } => match &terms.nodes[caller.args[*slot].0] {
                Term::Function(key) => {
                    assert!(possible.contains(&key.target));
                    Ok(Some(Request { site: *site, key: key.clone(), closed: false }))
                }
                // A symbolic formal supplies a contract, with no concrete body.
                Term::Param(..) => Ok(None),
                _ => unreachable!("function-kind argument expected"),
            },
        }
    }
}

#[derive(Clone)]
pub struct Graph {
    pub terms: Terms,
    roots: Vec<State>,
    edges: Vec<Vec<Edge>>,
}

pub struct Full {
    pub requests: BTreeMap<Key, Vec<Request>>,
    pub counts: Counts,
    pub terms: Terms,
}

impl Graph {
    pub(super) fn seeds(&self) -> &[State] {
        &self.roots
    }

    pub fn new(declarations: usize) -> Self {
        Self { terms: Terms::default(), roots: vec![], edges: vec![vec![]; declarations] }
    }

    pub fn root(&mut self, origin: Origin, key: Key) {
        self.roots.push((origin, key));
    }

    pub(super) fn retain_ordinary(&mut self, active: &BTreeSet<Decl>) {
        self.roots.retain(|(origin, _)|
            !matches!(origin, Origin::Ordinary(target) if !active.contains(target)));
    }

    // Selector admission reads only signatures and the written argument
    // lists it needs to form calls. Exclude other nominal sites in this
    // view before computing either eligibility or reachability.
    pub(super) fn omit_sites(&mut self, sites: &BTreeSet<Site>) {
        for outgoing in &mut self.edges {
            outgoing.retain(|edge| !matches!(edge, Edge::Apply { site, .. } if sites.contains(site)));
        }
    }

    pub fn apply(&mut self, caller: Decl, site: Site, pattern: Key) {
        let closed = !pattern.args.iter().any(|t| self.terms.open[t.0]);
        self.edges[caller].push(Edge::Apply { site, pattern, closed });
    }

    pub fn bound(&mut self, caller: Decl, site: Site, slot: usize, possible: BTreeSet<Decl>) {
        self.edges[caller].push(Edge::Bound { site, slot, possible });
    }

    pub(super) fn is_leaf(&self, declaration: Decl) -> bool {
        self.edges[declaration].is_empty()
    }

    pub fn reverse(&mut self) {
        self.roots.reverse();
        for edges in &mut self.edges {
            edges.reverse();
        }
    }

    pub fn eligible(&self) -> Eligible {
        let mut eligible = Eligible::new();
        let mut seen = BTreeSet::new();
        let mut queue: VecDeque<_> = self.roots.iter().map(|(s, key)| (*s, key.target)).collect();
        while let Some((origin, decl)) = queue.pop_front() {
            if !seen.insert((origin, decl)) {
                continue;
            }
            for edge in &self.edges[decl] {
                let mut implicit = |target| {
                    eligible.entry(target).or_default().insert(origin);
                    queue.push_back((origin, target));
                };
                match edge {
                    Edge::Apply { site, pattern, closed: true } => {
                        queue.push_back((Origin::Site(*site), pattern.target));
                    }
                    Edge::Apply { pattern, .. } => implicit(pattern.target),
                    Edge::Bound { possible, .. } => possible.iter().copied().for_each(implicit),
                }
            }
        }
        eligible
    }

    // The unrestricted reference first closes the key graph, then follows
    // paths from each origin. It never invokes the limit checker.
    pub fn complete(&self) -> Result<Full, ConstError> {
        let mut terms = self.terms.clone();
        let mut requests = BTreeMap::new();
        let mut todo: Vec<_> = self.roots.iter().map(|(_, key)| key.clone()).collect();
        while let Some(caller) = todo.pop() {
            if requests.contains_key(&caller) {
                continue;
            }
            let mut next = Vec::new();
            for edge in &self.edges[caller.target] {
                if let Some(request) = edge.resolve(&caller, &mut terms)? {
                    todo.push(request.key.clone());
                    next.push(request);
                }
            }
            requests.insert(caller, next);
        }
        let counts = Counts::collect(&self.roots, &requests);
        Ok(Full { requests, counts, terms })
    }
}

#[derive(Default, Debug, Eq, PartialEq)]
pub struct Counts {
    pub by_origin: BTreeMap<(Decl, Origin), BTreeSet<Vector>>,
    pub union: BTreeMap<Decl, BTreeSet<Vector>>,
}

impl Counts {
    pub fn translate(&self, ids: &[Id]) -> Self {
        let map = |vectors: &BTreeSet<Vector>| -> BTreeSet<Vector> {
            vectors.iter().map(|args| args.iter().map(|t| ids[t.0]).collect()).collect()
        };
        Self {
            by_origin: self.by_origin.iter().map(|(&key, vs)| (key, map(vs))).collect(),
            union: self.union.iter().map(|(&key, vs)| (key, map(vs))).collect(),
        }
    }

    pub fn collect(roots: &[State], requests: &BTreeMap<Key, Vec<Request>>) -> Self {
        let mut counts = Self::default();
        let mut seen = BTreeSet::new();
        let mut stack = roots.to_vec();
        while let Some(state) = stack.pop() {
            if !seen.insert(state.clone()) {
                continue;
            }
            for request in &requests[&state.1] {
                let key = &request.key;
                if request.closed {
                    stack.push((Origin::Site(request.site), key.clone()));
                } else {
                    counts.by_origin.entry((key.target, state.0)).or_default().insert(key.args.clone());
                    stack.push((state.0, key.clone()));
                }
            }
        }
        for (&(decl, _), vectors) in &counts.by_origin {
            counts.union.entry(decl).or_default().extend(vectors.iter().cloned());
        }
        counts
    }

    pub fn minimum(&self, eligible: &Eligible) -> (usize, usize) {
        let mut b = 1;
        let mut c = 1;
        for (&(decl, origin), vectors) in &self.by_origin {
            assert!(eligible[&decl].contains(&origin));
            b = b.max(vectors.len());
        }
        for (&decl, vectors) in &self.union {
            c = c.max(vectors.len().div_ceil(eligible[&decl].len()));
        }
        (b, c)
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Limit {
    A,
    B(usize),
    C(usize),
}

#[derive(Default, Debug)]
pub struct Work {
    pub attempts: usize,
    // Count a key when a root or resolved edge first supplies it, including
    // the edge proving excess. Expansions count dequeued (origin, key) pairs.
    pub distinct_keys: usize,
    pub expanded_keys: usize,
    pub expansions: usize,
    pub repeats: usize,
    pub edges: usize,
    pub new_terms: usize,
}

pub struct Excess {
    pub target: Decl,
    pub origin: Option<Origin>,
    pub vectors: BTreeSet<Vector>,
}

type Predecessor = (State, Site);

#[derive(Default)]
pub struct Walk {
    pub terms: Terms,
    pub eligible: Eligible,
    pub counts: Counts,
    pub work: Work,
    pub pending: usize,
    pub excess: Option<Excess>,
    parents: BTreeMap<State, Option<Predecessor>>,
    producers: BTreeMap<(Option<Origin>, Key), Predecessor>,
}

impl Walk {
    // Keep a producing edge even if its destination was already a seed.
    // A seed alone cannot witness an implicit arrival at its own key.
    fn charge(&mut self, limit: Limit, parent: &State, request: &Request) -> bool {
        let origin = parent.0;
        let key = &request.key;
        let target = key.target;
        let eligible = &self.eligible[&target];
        assert!(eligible.contains(&origin));
        let local = self.counts.by_origin.entry((target, origin)).or_default();
        let pooled = self.counts.union.entry(target).or_default();
        local.insert(key.args.clone());
        pooled.insert(key.args.clone());
        let (source, vectors, allowed) = match limit {
            Limit::A => (Some(origin), local, 1),
            Limit::B(k) => (Some(origin), local, k),
            Limit::C(k) => (None, pooled, k.saturating_mul(eligible.len())),
        };
        self.producers.entry((source, key.clone())).or_insert_with(|| (parent.clone(), request.site));
        if vectors.len() <= allowed {
            return true;
        }
        self.excess = Some(Excess { target, origin: source, vectors: vectors.clone() });
        false
    }

    pub fn paths(&self) -> Vec<Vec<Site>> {
        let Some(excess) = &self.excess else {
            return vec![];
        };
        excess.vectors.iter().map(|args| {
            let key = Key { target: excess.target, args: args.clone() };
            let (state, last) = &self.producers[&(excess.origin, key)];
            let mut at = state;
            let mut path = vec![*last];
            while let Some((parent, site)) = &self.parents[at] {
                path.push(*site);
                at = parent;
            }
            path.reverse();
            path
        }).collect()
    }
}

impl Graph {
    pub fn bounded(&self, limit: Limit) -> Result<Walk, ConstError> {
        assert!(!matches!(limit, Limit::B(0) | Limit::C(0)));
        let mut walk = Walk {
            eligible: self.eligible(),
            terms: self.terms.clone(),
            ..Walk::default()
        };
        let mut queue = VecDeque::new();
        let mut discovered = BTreeSet::new();
        for state in &self.roots {
            walk.work.attempts += 1;
            discovered.insert(state.1.clone());
            if walk.parents.insert(state.clone(), None).is_none() {
                queue.push_back(state.clone());
            } else {
                walk.work.repeats += 1;
            }
        }
        let mut cache = BTreeMap::<Key, Vec<Option<Request>>>::new();
        'walk: while let Some(state) = queue.pop_front() {
            walk.work.expansions += 1;
            let resolved = cache.entry(state.1.clone()).or_default();
            for (i, edge) in self.edges[state.1.target].iter().enumerate() {
                walk.work.edges += 1;
                // Demand one edge at a time. A later sibling might itself
                // fail a const evaluation beyond the first excess.
                if resolved.len() == i {
                    resolved.push(edge.resolve(&state.1, &mut walk.terms)?);
                }
                let Some(request) = &resolved[i] else { continue };
                walk.work.attempts += 1;
                discovered.insert(request.key.clone());
                let origin = if request.closed {
                    Origin::Site(request.site)
                } else {
                    if !walk.charge(limit, &state, request) {
                        break 'walk;
                    }
                    state.0
                };
                let next = (origin, request.key.clone());
                match walk.parents.entry(next.clone()) {
                    std::collections::btree_map::Entry::Occupied(_) => walk.work.repeats += 1,
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        entry.insert(Some((state.clone(), request.site)));
                        queue.push_back(next);
                    }
                }
            }
        }
        walk.pending = queue.len();
        walk.work.distinct_keys = discovered.len();
        walk.work.expanded_keys = cache.len();
        walk.work.new_terms = walk.terms.nodes.len() - self.terms.nodes.len();
        Ok(walk)
    }
}
