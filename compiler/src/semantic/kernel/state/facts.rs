//! Facts: what holds of values at each point. A match edge's selection, and
//! each fact a source adds on an edge, holds wherever the edge dominates; at
//! a join, a fact some arms end with enters once, guarded by the arms that
//! lack it; a loop header takes only what holds where the loop is entered, so
//! no fact of a value one iteration computed reaches the next.
//!
//! Each block's entry facts are formed on demand in reverse postorder, up to
//! the block asked for; a fact added in a block drops only the entries of the
//! blocks after it, and a fact added on an edge those from the edge's target
//! on, so a walk in program order that adds facts as it goes forms each
//! entry about once.
//!
//! Where statements are judged as overlapped [PAR-1], what one of them
//! establishes does not hold in the next: a [`Bridge`] at the point where the
//! next begins gives it the facts from before the first, and one where the
//! last ends gives what follows the facts each of them ends with. Nor does a
//! value one of them writes stand in the next (`State::resume`).

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::super::number::Num;
use super::super::derive::{self, search::Work};
use super::super::relation::{Atom, RangeClause, Read, Relation, Root, Version};
use super::values::{Step, ValueId};
use super::{EdgeId, Point, State, StateFailure};
use crate::ir::{IrBlockId, IrParameterOf, IrRootId, IrRootKey, IrValueId};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::{BindingId, CheckedMeasure, CheckedType};

/// What each root a range clause reads stands for, by the version it is read
/// at [CALL-6].
pub(crate) type ClauseRoots = Vec<(Root, Version, ClauseRoot)>;

/// What one root of a range clause stands for.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum ClauseRoot {
    Value(ValueId),
    /// The place the reference argument at `position` of the call at `call`
    /// names, as it stands at `at`: each read of the clause below the
    /// parameter is a read of that place, so it is compared with a write
    /// there at its own path [OWN-7].
    Argument { call: Point, position: usize, at: Point },
}

impl ClauseRoot {
    /// The value, where the root stands for one.
    pub(crate) const fn value(self) -> Option<ValueId> {
        match self {
            Self::Value(value) => Some(value),
            Self::Argument { .. } => None,
        }
    }
}

/// What a match edge selects of its scrutinee.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Selected {
    /// An enum or `Bool` variant, by number.
    Tag(u32),
    /// One integer value.
    Integer(i128),
    /// Any integer but these.
    Other(Vec<i128>),
}

/// An affine sum over values whose coefficients and constant are each
/// `c0 + c1 * j` for one integer `j`: one side of a family's relation.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct FamilySum {
    /// Each value with its coefficient's `c0` and `c1`.
    pub(crate) terms: Vec<(ValueId, i128, i128)>,
    pub(crate) constant: (i128, i128),
}

/// One fact about values.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Fact {
    /// The scrutinee is what the edge selected.
    Selection { value: ValueId, selected: Selected },
    /// A relation over values [REL-1].
    Relation(Relation<ValueId>),
    /// `fact` holds unless the join was reached by one of the arms in
    /// `excluded`, numbered as `Graph::arms` orders the join's arms.
    Guarded {
        join: IrBlockId,
        excluded: Vec<usize>,
        fact: Box<Fact>,
    },
    /// `fact` holds where `guard` holds: a result fact after "when G:"
    /// [OP-17], a routed postcondition where its result holds its variant
    /// [CALL-6], or a join's bound of a part in a payload where the joined
    /// holder is of the part's variant [STATE-4]. The derivation judges the
    /// guard wherever the fact is read.
    When { guard: Box<Fact>, fact: Box<Fact> },
    /// For each integer `j >= 0`, `then <= 0` where `when <= 0`: a result
    /// fact "for each integer j >= 0" [OP-17], which the derivation
    /// instantiates at each `j` a literal of the problem compares it with.
    Family { when: FamilySum, then: FamilySum },
    /// A range clause [REL-1] that holds from `at` on: its reads are read at
    /// `at`, a root in `roots` read at a version standing for what it is at
    /// that version, as a call reads an argument at its entry and at its
    /// exit [CALL-6].
    Clause {
        /// Only requirements and enclosing headers can be named [PRF-2].
        /// Identical clauses may read different versions.
        lexical: Option<crate::NodePath>,
        clause: RangeClause<Read>,
        at: Point,
        roots: ClauseRoots,
    },
    /// One instance of a range clause at written values [PRF-2]: a step's
    /// relation, which a certificate adds to its target's problem alone
    /// [PRF-1]; no source publishes one.
    Instance(Instance),
    /// A bound a join records [STATE-4]; a payload's is under a `When`. It
    /// gives a later join no state form; a bound the join also carries does,
    /// as a [`Carried`] form.
    Bound { relation: Relation<ValueId> },
}

/// A point where the facts of other points replace those the code before it
/// gives.
#[derive(Clone, Debug)]
pub(crate) struct Bridge {
    number: usize,
    /// The index in its block of the instruction it stands before.
    index: usize,
    from: Vec<Source>,
}

/// Where facts a bridge gives are read.
#[derive(Clone, Copy, Debug)]
enum Source {
    /// Those that hold at a point.
    At(Point),
    /// Those the code before the bridge of a number in a block gives.
    Before(IrBlockId, usize),
}

/// A form a join carries [STATE-4]: `form <= bound`, over values that exist
/// after the join. It is no fact: no derivation reads it, and only a later
/// join whose fork the carrying join dominates reads it, as a state form.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Carried {
    pub(crate) form: Vec<(ValueId, Num)>,
    pub(crate) bound: Num,
}

impl Fact {
    /// The values the fact names, its guard's fact's included.
    pub(crate) fn values(&self) -> Vec<ValueId> {
        match self {
            Self::Selection { value, .. } => vec![*value],
            Self::Relation(relation) | Self::Bound { relation } => {
                let mut values = Vec::new();
                relation_keys(relation, &mut values);
                values
            }
            Self::Guarded { fact, .. } => fact.values(),
            Self::When { guard, fact } => {
                let mut values = guard.values();
                values.extend(fact.values());
                values
            }
            Self::Family { when, then } => when
                .terms
                .iter()
                .chain(&then.terms)
                .map(|(value, _, _)| *value)
                .collect(),
            Self::Clause { roots, .. } => roots.iter().filter_map(|(_, _, root)| root.value()).collect(),
            Self::Instance(instance) => instance.named(),
        }
    }
}

/// A range clause [REL-1] read at `at`, a root in `roots` standing for its
/// value as [`Fact::Clause`] reads one, at `values`, one for each bound
/// variable in order [PRF-2]: it asserts each conclusion where the ranges and
/// the guards hold at the values and every read that conclusion depends on is
/// defined [REL-4].
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Instance {
    pub(crate) clause: RangeClause<Read>,
    pub(crate) at: Point,
    pub(crate) roots: ClauseRoots,
    pub(crate) values: Vec<ValueId>,
}

impl Instance {
    /// The values the instance names: its roots' and its written values.
    pub(crate) fn named(&self) -> Vec<ValueId> {
        self.roots
            .iter()
            .filter_map(|(_, _, root)| root.value())
            .chain(self.values.iter().copied())
            .collect()
    }
}

/// The keys a relation's atoms name, in order.
pub(crate) fn relation_keys<K: Clone>(relation: &Relation<K>, keys: &mut Vec<K>) {
    match relation {
        Relation::True | Relation::False => {}
        Relation::Not(inner) => relation_keys(inner, keys),
        Relation::And(parts) | Relation::Or(parts) => {
            for part in parts {
                relation_keys(part, keys);
            }
        }
        Relation::Xor(sides) => {
            for side in sides.iter() {
                relation_keys(side, keys);
            }
        }
        Relation::Atom(Atom::Compare(atom)) => keys.extend(atom.terms().iter().map(|(key, _)| key.clone())),
        Relation::Atom(Atom::Domain(atom)) => {
            for operand in &atom.operands {
                keys.extend(operand.terms.iter().map(|(key, _)| key.clone()));
            }
        }
    }
}

/// The facts of a join of `arms`, each arm's facts at its end, those in
/// `left_out` aside [STATE-4]: one entry per fact, guarded by the arms that
/// lack it and those left out, where a remaining arm lacks it.
fn join(block: usize, arms: &[Vec<Fact>], left_out: &[usize]) -> Result<Vec<Fact>, StateFailure> {
    let join = block_id(block)?;
    // Temporary (#1853): the same facts in the same order, found by hash.
    #[cfg(test)]
    if crate::semantic::kernel::derive::phases::trial() {
        let held = arms.iter().map(|facts| facts.iter().collect::<HashSet<_>>()).collect::<Vec<_>>();
        let mut seen = HashSet::new();
        let mut joined = Vec::new();
        for (_, arm) in arms.iter().enumerate().filter(|(position, _)| !left_out.contains(position)) {
            for fact in arm {
                if !seen.insert(fact) {
                    continue;
                }
                let excluded = (0..arms.len())
                    .filter(|position| left_out.contains(position) || !held[*position].contains(fact))
                    .collect::<Vec<_>>();
                joined.push(if excluded.len() == left_out.len() {
                    fact.clone()
                } else {
                    Fact::Guarded { join, excluded, fact: Box::new(fact.clone()) }
                });
            }
        }
        return Ok(joined);
    }
    let mut joined = Vec::new();
    let mut seen: Vec<&Fact> = Vec::new();
    for (_, arm) in arms.iter().enumerate().filter(|(position, _)| !left_out.contains(position)) {
        for fact in arm {
            if seen.contains(&fact) {
                continue;
            }
            seen.push(fact);
            let excluded = arms
                .iter()
                .enumerate()
                .filter(|(position, facts)| left_out.contains(position) || !facts.contains(fact))
                .map(|(position, _)| position)
                .collect::<Vec<_>>();
            joined.push(if excluded.len() == left_out.len() {
                fact.clone()
            } else {
                Fact::Guarded {
                    join,
                    excluded,
                    fact: Box::new(fact.clone()),
                }
            });
        }
    }
    Ok(joined)
}

fn block_id(block: usize) -> Result<IrBlockId, StateFailure> {
    Ok(IrBlockId(
        u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?,
    ))
}

/// The facts at the start of each block formed so far, in reverse
/// postorder; the bounds each join recorded, with what they were computed
/// from; and the forms each join carries, by join and by each value they
/// name.
#[derive(Clone, Default)]
pub(crate) struct Cache {
    entries: Vec<Vec<Fact>>,
    /// The facts each bridge asked for gives, by its number.
    bridged: HashMap<usize, Rc<Vec<Fact>>>,
    bounds: HashMap<usize, Computed>,
    carried: HashMap<usize, Vec<Carried>>,
    naming: HashMap<ValueId, Vec<usize>>,
    /// The derivation's work on every join's bounds so far.
    pub(crate) work: Work,
    /// How many block entries were formed, each forming again counted.
    builds: usize,
}

/// A join's bounds and what they were computed from: the facts its inputs
/// end with, the values whose carried forms it read, and those forms.
#[derive(Clone)]
struct Computed {
    inputs: Vec<Vec<Fact>>,
    read_for: Vec<ValueId>,
    read: Vec<Carried>,
    bounds: Vec<Fact>,
}

/// The facts of `added` that `held` does not have, each once, in order.
fn new_facts<'a>(held: &[Fact], added: impl IntoIterator<Item = &'a (usize, Fact)>) -> Vec<Fact> {
    let mut seen = held.iter().collect::<HashSet<_>>();
    added
        .into_iter()
        .filter(|(_, fact)| seen.insert(fact))
        .map(|(_, fact)| fact.clone())
        .collect()
}

impl State<'_> {
    /// The facts that hold before instruction `point.index` of its block.
    pub(crate) fn facts(&mut self, point: Point) -> Result<Vec<Fact>, StateFailure> {
        let applied = self
            .bridges
            .get(point.block.index())
            .map_or(0, |bridges| bridges.iter().filter(|bridge| bridge.index <= point.index).count());
        self.flowing(point, applied)
    }

    /// The facts at `point` where only the first `applied` bridges of its
    /// block apply.
    fn flowing(&mut self, point: Point, applied: usize) -> Result<Vec<Fact>, StateFailure> {
        let block = point.block.index();
        let bridge = applied
            .checked_sub(1)
            .and_then(|last| self.bridges.get(block)?.get(last))
            .map(|bridge| (bridge.number, bridge.index));
        let mut facts = match (bridge, self.graph.rank(block)) {
            (Some((number, _)), _) => self.bridged(point.block, number)?.as_ref().clone(),
            (None, Some(position)) => {
                self.facts_through(position)?;
                self.cache.entries.get(position).cloned().unwrap_or_default()
            }
            (None, None) => Vec::new(),
        };
        if let Some(added) = self.added.get(block) {
            let here = |index: usize| index <= point.index && bridge.is_none_or(|(_, from)| index > from);
            let new = new_facts(&facts, added.iter().filter(|(index, _)| here(*index)));
            facts.extend(new);
        }
        Ok(facts)
    }

    /// How often what holds at a point may have changed: a fact added, or
    /// what a member of overlapped statements begins or ends with.
    pub(crate) const fn revision(&self) -> usize {
        self.revision
    }

    /// The facts the bridge `number` of `block` gives.
    fn bridged(&mut self, block: IrBlockId, number: usize) -> Result<Rc<Vec<Fact>>, StateFailure> {
        if let Some(known) = self.cache.bridged.get(&number) {
            return Ok(Rc::clone(known));
        }
        let from = self.bridges[block.index()]
            .iter()
            .find(|bridge| bridge.number == number)
            .map(|bridge| bridge.from.clone())
            .ok_or_else(|| StateFailure(format!("block {} has no bridge {number}", block.0)))?;
        let mut facts = Vec::new();
        for source in from {
            let given = match source {
                Source::At(point) => self.facts(point)?,
                Source::Before(block, number) => {
                    let bridges = &self.bridges[block.index()];
                    let applied = bridges
                        .iter()
                        .position(|bridge| bridge.number == number)
                        .ok_or_else(|| StateFailure(format!("block {} has no bridge {number}", block.0)))?;
                    let index = bridges[applied].index;
                    self.flowing(Point { block, index }, applied)?
                }
            };
            for fact in given {
                if !facts.contains(&fact) {
                    facts.push(fact);
                }
            }
        }
        let facts = Rc::new(facts);
        self.cache.bridged.insert(number, Rc::clone(&facts));
        Ok(facts)
    }

    /// Gives the member of overlapped statements that begins at `begins` the
    /// facts that hold at `start`, where the first of them begins [PAR-1];
    /// the bridge's number.
    pub(crate) fn withhold(&mut self, start: Point, begins: Point) -> usize {
        self.revision += 1;
        let number = self.bridges.iter().map(Vec::len).sum();
        self.bridges[begins.block.index()].push(Bridge {
            number,
            index: begins.index,
            from: vec![Source::At(start)],
        });
        self.bridges[begins.block.index()].sort_by_key(|bridge| bridge.index);
        number
    }

    /// Gives the member of overlapped statements that begins at `begins` and
    /// has instructions in `blocks` the values places have at `start`, where
    /// the first of them begins [PAR-1, STATE-3]. A variable the ones before
    /// it declare has a value nothing is known of; a reference they declare
    /// keeps its place, since every use of its name is an access, which
    /// conflicts with the declaration. Only where nothing after the members is
    /// read, and before the walk goes over this one.
    pub(crate) fn resume(&mut self, start: Point, begins: Point, blocks: &HashSet<usize>) {
        self.revision += 1;
        let form = self.form;
        let storage = |root: IrRootId| matches!(form.analysis.roots[root.index()].key, IrRootKey::Storage(_));
        self.graph.resume(form, (start, begins), blocks, storage);
    }

    /// Gives what follows overlapped statements at `after` the facts each of
    /// them ends with: `members` are the bridges where those after the first
    /// begin. Statements around these that end or begin at the same point do
    /// so after them.
    pub(crate) fn rejoin(&mut self, members: &[(IrBlockId, usize)], after: Point) {
        self.revision += 1;
        let number = self.bridges.iter().map(Vec::len).sum();
        let mut from = members.iter().map(|(block, number)| Source::Before(*block, *number)).collect::<Vec<_>>();
        from.push(Source::Before(after.block, number));
        let bridges = &mut self.bridges[after.block.index()];
        let place = bridges.iter().take_while(|bridge| bridge.index < after.index).count();
        bridges.insert(place, Bridge { number, index: after.index, from });
    }

    /// Forms entry facts from here on only of `blocks`, those a walk goes
    /// over; a block outside them has none.
    pub(crate) fn form_within(&mut self, blocks: HashSet<usize>) {
        self.revision += 1;
        let known = self.formed_within.replace(blocks);
        let formed = self.cache.entries.len();
        let anew = known.and_then(|known| {
            let within = self.formed_within.as_ref()?;
            self.graph.order[..formed].iter().position(|block| within.contains(block) && !known.contains(block))
        });
        if let Some(position) = anew {
            self.cache.entries.truncate(position);
        }
    }

    /// Drops the facts of each bridge that a fact added at `index` of the
    /// block of rank `position`, or at its start with none, may reach.
    fn unbridge(&mut self, position: usize, index: Option<usize>) {
        if self.cache.bridged.is_empty() {
            return;
        }
        for (block, bridges) in self.bridges.iter().enumerate() {
            let Some(rank) = self.graph.rank(block) else {
                continue;
            };
            for bridge in bridges {
                if rank > position || (rank == position && index.is_none_or(|index| bridge.index >= index)) {
                    self.cache.bridged.remove(&bridge.number);
                }
            }
        }
    }

    /// Adds a fact that holds from `point` on, as a later fact source does.
    /// The block's own entry does not read it, so only the entries of the
    /// blocks after it are formed again.
    pub(crate) fn add(&mut self, point: Point, fact: Fact) {
        let block = point.block.index();
        self.revision += 1;
        if let Some(added) = self.added.get_mut(block) {
            added.push((point.index, fact));
        }
        if let Some(position) = self.graph.rank(block) {
            self.cache.entries.truncate(position + 1);
            self.unbridge(position, Some(point.index));
        }
    }

    /// Adds a fact that holds on `edge` [STATE-2]: it enters its target
    /// through that arm alone, and a join guards it by the other arms.
    pub(crate) fn add_on_edge(&mut self, edge: EdgeId, fact: Fact) -> Result<(), StateFailure> {
        let target = super::graph::Graph::edge_target(self.form, edge.from.index(), edge.slot)
            .ok_or_else(|| StateFailure(format!("block {} has no edge {}", edge.from.0, edge.slot)))?;
        self.revision += 1;
        self.edge_added.entry(edge).or_default().push(fact);
        if let Some(position) = self.graph.rank(target) {
            self.cache.entries.truncate(position);
            self.unbridge(position, None);
        }
        Ok(())
    }

    /// The facts that hold on `edge` beyond those its source ends with: the
    /// selection a match edge makes and each fact a source added on it.
    pub(crate) fn edge_facts(&mut self, edge: EdgeId) -> Result<Vec<Fact>, StateFailure> {
        let target = super::graph::Graph::edge_target(self.form, edge.from.index(), edge.slot)
            .ok_or_else(|| StateFailure(format!("block {} has no edge {}", edge.from.0, edge.slot)))?;
        let mut facts = Vec::new();
        let selects = self
            .graph
            .incoming
            .get(target)
            .and_then(|incoming| {
                incoming
                    .iter()
                    .find(|candidate| candidate.from == edge.from.index() && candidate.slot == edge.slot)
            })
            .and_then(|candidate| candidate.selects.clone());
        if let Some((scrutinee, selected)) = selects {
            facts.extend(self.selection(scrutinee, selected)?);
        }
        facts.extend(self.edge_added.get(&edge).into_iter().flatten().cloned());
        Ok(facts)
    }

    /// The selection a match edge makes of its scrutinee; none of a `Bool`
    /// where the fact sources publish, which add what the edge states of it
    /// [STATE-2].
    fn selection(&mut self, scrutinee: IrValueId, selected: Selected) -> Result<Option<Fact>, StateFailure> {
        let value = self.class(scrutinee)?;
        let published = self.sourced && self.type_of(value) == Some(CheckedType::Bool);
        Ok((!published).then_some(Fact::Selection { value, selected }))
    }

    /// How many block entries the state has formed, counting each forming
    /// again.
    #[cfg_attr(not(test), expect(dead_code, reason = "the corpus recording counts block entries formed"))]
    pub(crate) const fn entry_builds(&self) -> usize {
        self.cache.builds
    }

    /// The derivation's work on the bounds of every join so far [STATE-4].
    pub(crate) fn join_work(&self) -> Work {
        self.cache.work
    }

    /// The facts at the start of every reachable block, by block.
    #[cfg_attr(not(test), expect(dead_code, reason = "the state's validation, which only tests run, reads every block's entry facts"))]
    pub(super) fn entry_facts(&mut self) -> Result<Vec<Vec<Fact>>, StateFailure> {
        self.facts_through(usize::MAX)?;
        let mut entries = vec![Vec::new(); self.form.blocks.len()];
        for (position, block) in self.graph.order.iter().enumerate() {
            entries[*block].clone_from(&self.cache.entries[position]);
        }
        Ok(entries)
    }

    /// Forms the facts at the start of each block in reverse postorder,
    /// through the block at `last`.
    fn facts_through(&mut self, last: usize) -> Result<(), StateFailure> {
        while self.cache.entries.len() <= last && self.cache.entries.len() < self.graph.order.len() {
            let position = self.cache.entries.len();
            let block = self.graph.order[position];
            if self.formed_within.as_ref().is_some_and(|within| !within.contains(&block)) {
                self.cache.entries.push(Vec::new());
                continue;
            }
            let edges = self.graph.arms(block);
            let mut arms = Vec::with_capacity(edges.len());
            for edge in &edges {
                let mut facts = self.facts(self.end(block_id(edge.from)?))?;
                if let Some((scrutinee, selected)) = &edge.selects
                    && let Some(fact) = self.selection(*scrutinee, selected.clone())?
                    && !facts.contains(&fact)
                {
                    facts.push(fact);
                }
                let id = EdgeId {
                    from: block_id(edge.from)?,
                    slot: edge.slot,
                };
                if let Some(added) = self.edge_added.get(&id) {
                    for fact in added {
                        if !facts.contains(fact) {
                            facts.push(fact.clone());
                        }
                    }
                }
                arms.push(facts);
            }
            let here = match arms.len() {
                0 => Vec::new(),
                1 => arms.pop().unwrap_or_default(),
                _ => {
                    if self.graph.is_header(block) {
                        join(block, &arms, &[])?
                    } else {
                        self.leave_out(block, &arms)?;
                        let mut here = join(block, &arms, self.left_out(block_id(block)?))?;
                        here.extend(self.bounds_of(block, arms)?);
                        here
                    }
                }
            };
            self.cache.entries.push(here);
            self.cache.builds += 1;
        }
        Ok(())
    }

    /// Temporary (#1853): how many facts the entries hold, and how often the
    /// largest repeats one fact under other guards.
    #[cfg(test)]
    pub(crate) fn fact_shape(&self) -> String {
        fn under(fact: &Fact) -> (&Fact, usize) {
            let (mut fact, mut depth) = (fact, 0);
            while let Fact::Guarded { fact: inner, .. } = fact {
                (fact, depth) = (inner, depth + 1);
            }
            (fact, depth)
        }
        let entries = &self.cache.entries;
        let largest = entries.iter().max_by_key(|facts| facts.len()).map_or(&[][..], Vec::as_slice);
        let mut kinds: std::collections::BTreeMap<String, usize> = Default::default();
        let mut bases: HashMap<&Fact, usize> = HashMap::new();
        for fact in largest {
            let (base, _) = under(fact);
            *bases.entry(base).or_default() += 1;
            let text = format!("{base:?}");
            *kinds.entry(text.split([' ', '(']).next().unwrap_or_default().to_owned()).or_default() += 1;
        }
        format!(
            "facts blocks {} joins {} builds {} total {} largest {} of {} under guards, most repeats {}, deepest guard {}, {kinds:?}",
            entries.len(),
            self.cache.bounds.len(),
            self.cache.builds,
            entries.iter().map(Vec::len).sum::<usize>(),
            largest.len(),
            bases.len(),
            bases.values().max().unwrap_or(&0),
            largest.iter().map(|fact| under(fact).1).max().unwrap_or(0),
        )
    }

    /// Forms the facts where `block` begins, and so finds the arms its join
    /// leaves out before a value after the join is asked for.
    pub(crate) fn enter(&mut self, block: usize) -> Result<(), StateFailure> {
        match self.graph.rank(block) {
            Some(position) => self.facts_through(position),
            None => Ok(()),
        }
    }

    /// Finds the arms the join at `block` leaves out, given the facts each
    /// ends with [STATE-4], asked again only where those changed.
    fn leave_out(&mut self, block: usize, arms: &[Vec<Fact>]) -> Result<(), StateFailure> {
        if self.cache.bounds.get(&block).is_some_and(|computed| computed.inputs == arms)
            || self.contradicted.as_ref().is_some_and(|known| !known.joins.contains(&block))
        {
            return Ok(());
        }
        let (contradictory, work) = derive::join::contradictory_inputs(self, block_id(block)?, arms)?;
        self.cache.work = derive::add(self.cache.work, work);
        #[cfg(test)]
        if self.selected.contains(&block) {
            let known = self.left_out.get(&block).map_or(&[][..], Vec::as_slice);
            self.left_out_late += contradictory.iter().filter(|arm| !known.contains(arm)).count();
        }
        if !contradictory.is_empty() {
            self.left_out.insert(block, contradictory);
        }
        Ok(())
    }

    /// The bounds the join at `block` records [STATE-4], computed again only
    /// where its inputs' facts or the carried forms it read changed; the
    /// forms it carries replace those it carried before.
    fn bounds_of(&mut self, block: usize, arms: Vec<Vec<Fact>>) -> Result<Vec<Fact>, StateFailure> {
        let join = block_id(block)?;
        if let Some(computed) = self.cache.bounds.get(&block)
            && computed.inputs == arms
            && self.carried_at(&computed.read_for, self.fork(join)) == computed.read
        {
            return Ok(computed.bounds.clone());
        }
        let contradictory = self.left_out.get(&block).cloned().unwrap_or_default();
        let joined = derive::join::bounds(self, join, &arms, &contradictory)?;
        self.cache.work = derive::add(self.cache.work, joined.work);
        self.carry(block, joined.carried);
        self.cache.bounds.insert(
            block,
            Computed {
                inputs: arms,
                read_for: joined.read_for,
                read: joined.read,
                bounds: joined.facts.clone(),
            },
        );
        Ok(joined.facts)
    }

    /// Makes `forms` the forms the join at `block` carries.
    fn carry(&mut self, block: usize, forms: Vec<Carried>) {
        if let Some(before) = self.cache.carried.remove(&block) {
            for value in before.iter().flat_map(|form| form.form.iter().map(|(value, _)| *value)) {
                if let Some(joins) = self.cache.naming.get_mut(&value) {
                    joins.retain(|join| *join != block);
                }
            }
        }
        for value in forms.iter().flat_map(|form| form.form.iter().map(|(value, _)| *value)) {
            let joins = self.cache.naming.entry(value).or_default();
            if !joins.contains(&block) {
                joins.push(block);
            }
        }
        self.cache.carried.insert(block, forms);
    }

    /// The forms carried by the joins that dominate `fork` that name one of
    /// `values`, each once, in the order of the joins and of their forms
    /// [STATE-4]; none where there is no fork.
    pub(crate) fn carried_at(&self, values: &[ValueId], fork: Option<IrBlockId>) -> Vec<Carried> {
        let Some(fork) = fork else {
            return Vec::new();
        };
        let mut joins = values
            .iter()
            .flat_map(|value| self.cache.naming.get(value).into_iter().flatten().copied())
            .collect::<Vec<_>>();
        joins.sort_by_key(|join| self.graph.rank(*join));
        joins.dedup();
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        for join in joins {
            if !self.graph.dominates(join, fork.index()) {
                continue;
            }
            for form in self.cache.carried.get(&join).into_iter().flatten() {
                if form.form.iter().any(|(value, _)| values.contains(value)) && seen.insert(form) {
                    out.push(form.clone());
                }
            }
        }
        out
    }

    /// The point before the terminator of `block`.
    pub(crate) fn end(&self, block: IrBlockId) -> Point {
        Point {
            block,
            index: self.form.blocks.get(block.index()).map_or(0, |body| body.instructions.len()),
        }
    }

    /// The values of the parameters of `block`: at a join, the values its
    /// inputs pass along their edges.
    pub(crate) fn parameter_values(&mut self, block: IrBlockId) -> Result<Vec<ValueId>, StateFailure> {
        let parameters = self
            .form
            .blocks
            .get(block.index())
            .map(|body| body.parameters.iter().map(|(value, _)| *value).collect::<Vec<_>>())
            .unwrap_or_default();
        parameters.into_iter().map(|value| self.class(value)).collect()
    }

    /// Whether each parameter of `block` is a reference: the content of a
    /// reference variable, or a delivered value formed as one.
    pub(crate) fn parameter_references(&mut self, block: IrBlockId) -> Result<Vec<bool>, StateFailure> {
        let form = self.form;
        let Some(body) = form.blocks.get(block.index()) else {
            return Ok(Vec::new());
        };
        let mut found = HashMap::new();
        let mut references = Vec::with_capacity(body.parameters.len());
        for ((value, _), role) in body.parameters.iter().zip(&body.parameter_roles) {
            references.push(match role.of {
                IrParameterOf::Content(root) => {
                    matches!(form.analysis.roots.get(root.index()).map(|root| root.key), Some(IrRootKey::Holder(_)))
                }
                IrParameterOf::Delivered => self.reference_named(*value, &mut found)?.is_some(),
            });
        }
        Ok(references)
    }

    /// The roots that hold a binding's storage.
    pub(crate) fn binding_roots(&self) -> Vec<IrRootId> {
        self.form
            .analysis
            .roots
            .iter()
            .enumerate()
            .filter(|(_, root)| matches!(root.key, IrRootKey::Storage(CheckedPlaceRoot::Binding(_))))
            .filter_map(|(index, _)| u32::try_from(index).ok().map(IrRootId))
            .collect()
    }

    /// The binding `root` is the storage or the reference of, `None` for a
    /// constant. A binding's number is its place among the declarations.
    pub(crate) fn root_binding(&self, root: IrRootId) -> Option<BindingId> {
        match self.form.analysis.roots.get(root.index())?.key {
            IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)) | IrRootKey::Holder(binding) => Some(binding),
            IrRootKey::Storage(CheckedPlaceRoot::Constant(_)) => None,
        }
    }

    /// Of `measures`, those the storage `root` names has [MSR-1]: a value's
    /// by its type's row, a run's by a range's.
    pub(crate) fn root_measures(
        &self,
        root: IrRootId,
        measures: &[CheckedMeasure],
    ) -> Result<Vec<CheckedMeasure>, StateFailure> {
        let Some(named) = self.root_named(root)? else {
            return Ok(Vec::new());
        };
        Ok(measures
            .iter()
            .copied()
            .filter(|measure| self.types.step(named, &Step::Measure(*measure), |_| None).is_ok())
            .collect())
    }
}
