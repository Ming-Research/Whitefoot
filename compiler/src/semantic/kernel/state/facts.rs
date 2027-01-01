//! Facts: what holds of values at each point. A match edge's selection, and
//! each fact a source adds on an edge, holds wherever the edge dominates; at
//! a join, a fact some arms end with enters once, under the arms that hold it
//! ([`super::conditions`]); a loop header takes only what holds where the loop
//! is entered, so no fact of a value one iteration computed reaches the next.
//!
//! Each block's entry facts are formed on demand in reverse postorder, up to
//! the block asked for; a fact added in a block drops only the entries of the
//! blocks after it, and a fact added on an edge those from the edge's target
//! on, so a walk in program order that adds facts as it goes forms each
//! entry about once. An entry continues the chain of facts it begins with
//! ([`FactChain`]), so the arms of a join share what held at their fork.
//!
//! Where statements are judged as overlapped [PAR-1], what one of them
//! establishes does not hold in the next: a [`Bridge`] at the point where the
//! next begins gives it the facts from before the first, and one where the
//! last ends gives what follows the facts each of them ends with. Nor does a
//! value one of them writes stand in the next (`State::resume`).

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use super::super::derive::{self, search::Work};
use super::super::number::Num;
use super::super::relation::{Atom, RangeClause, Read, Relation, Root, Version};
use super::conditions::{Alternative, ConditionId, Conditions};
use super::fact_chain::FactChain;
use super::values::{Step, ValueId};
use super::{EdgeId, Point, State, StateFailure};
use crate::ir::{IrBlockId, IrParameterOf, IrRootId, IrRootKey, IrValueId};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::{BindingId, CheckedMeasure, CheckedType};

#[cfg(test)]
pub(crate) mod reference;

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
    Argument {
        call: Point,
        position: usize,
        at: Point,
    },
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
    /// `fact`, which is under no condition of a join itself, holds where the
    /// joins passed were reached as `condition` says.
    Guarded {
        condition: ConditionId,
        fact: Arc<Fact>,
    },
    /// `fact` holds where `guard` holds: a result fact after "when G:"
    /// [OP-17], a routed postcondition where its result holds its variant
    /// [CALL-6], the bound of a measure a relation reads below a payload
    /// [STATE-2], or a join's bound of a part in a payload where the joined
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
        /// What a named step finds the clause by [PRF-2]. Identical clauses
        /// may read different versions.
        name: ClauseName,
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
    /// What a measure's cell states of it: the constant it is, and its bound
    /// by the measure beside it, given where a statement or a relation reads
    /// the measure or a storage row changes it [STATE-2, MSR-1]. It connects
    /// its values as a relation does, and gives a later join no state form
    /// [STATE-4].
    Measured { relation: Relation<ValueId> },
}

/// What a named step's lookups find a range clause by [PRF-2].
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum ClauseName {
    /// Neither lookup finds it: a local invariant's or a postcondition's.
    Unnamed,
    /// The lexical lookup, by the range requirement or the enclosing loop
    /// header's invariant written at this node.
    Lexical(crate::NodePath),
    /// The type lookup [INV-2]: an invariant a value's type carries, as its
    /// type declares it over the binder, held of the part the clause's roots
    /// give at `part`, whose `k`-th subscript is the clause's bound variable
    /// `k`.
    Carried {
        declared: Arc<RangeClause<Read>>,
        part: Read,
    },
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
            Self::Relation(relation) | Self::Bound { relation } | Self::Measured { relation } => {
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
            Self::Clause { roots, .. } => roots
                .iter()
                .filter_map(|(_, _, root)| root.value())
                .collect(),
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
        Relation::Atom(Atom::Compare(atom)) => {
            keys.extend(atom.terms().iter().map(|(key, _)| key.clone()))
        }
        Relation::Atom(Atom::Domain(atom)) => {
            for operand in &atom.operands {
                keys.extend(operand.terms.iter().map(|(key, _)| key.clone()));
            }
        }
        Relation::Atom(Atom::Whole(atom)) => {
            for operand in atom.operands() {
                keys.extend(operand.terms.iter().map(|(key, _)| key.clone()));
            }
        }
    }
}

/// A fact a join gives: one every remaining arm holds, or one under the arms
/// that hold it, each with what it was under there.
enum Joined<'a> {
    Kept(&'a Arc<Fact>),
    Under(&'a Arc<Fact>, Vec<Alternative>),
}

/// The facts of a join of `arms`, each arm's facts at its end, those in
/// `left_out` aside [STATE-4]. What every remaining arm holds under one
/// condition, or under none, stays as it is; the other entries of one fact
/// become one, under the arms that hold each. What the remaining arms
/// continue in common they all hold, so only what each added after it is
/// joined.
fn join(
    block: usize,
    arms: &[FactChain],
    left_out: &[usize],
    conditions: &RefCell<Conditions>,
) -> Result<FactChain, StateFailure> {
    let join = block_id(block)?;
    let remaining = (0..arms.len())
        .filter(|arm| !left_out.contains(arm))
        .collect::<Vec<_>>();
    let Some(first) = remaining.first() else {
        return Ok(FactChain::default());
    };
    let shared = remaining.iter().fold(arms[*first].clone(), |shared, arm| {
        shared.common(&arms[*arm])
    });
    let added = remaining
        .iter()
        .map(|arm| arms[*arm].since(&shared))
        .collect::<Vec<_>>();
    #[cfg(test)]
    counted::add([added.iter().map(Vec::len).sum(), 0, 0]);
    let held = added
        .iter()
        .map(|facts| facts.iter().copied().collect::<HashSet<_>>())
        .collect::<Vec<_>>();
    let mut seen = HashSet::new();
    let mut joined = Vec::new();
    // Where among `joined` the entry of each fact under this join is.
    let mut places: HashMap<&Arc<Fact>, usize> = HashMap::new();
    for entry in added.iter().flatten().copied() {
        if !seen.insert(entry) {
            continue;
        }
        let holding = remaining
            .iter()
            .zip(&held)
            .filter(|(_, held)| held.contains(entry))
            .map(|(arm, _)| *arm)
            .collect::<Vec<_>>();
        if holding.len() == remaining.len() {
            joined.push(Joined::Kept(entry));
            continue;
        }
        let (fact, further) = match entry.as_ref() {
            Fact::Guarded { condition, fact } => (fact, Some(*condition)),
            _ => (entry, None),
        };
        let place = *places.entry(fact).or_insert_with(|| {
            joined.push(Joined::Under(fact, Vec::new()));
            joined.len() - 1
        });
        if let Joined::Under(_, alternatives) = &mut joined[place] {
            alternatives.push((holding, further));
        }
    }
    let mut facts = Vec::with_capacity(joined.len());
    for entry in joined {
        facts.push(match entry {
            Joined::Kept(fact) => Arc::clone(fact),
            Joined::Under(fact, alternatives) => Arc::new(Fact::Guarded {
                condition: conditions.borrow_mut().number(join, alternatives)?,
                fact: Arc::clone(fact),
            }),
        });
    }
    Ok(shared.with(facts))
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
    entries: Vec<FactChain>,
    /// The facts each bridge asked for gives, by its number.
    bridged: HashMap<usize, FactChain>,
    /// The facts formed at the points of each block, by the block and how
    /// many of its bridges apply: whoever asks for what holds at one point
    /// gets one chain.
    within: HashMap<(usize, usize), Within>,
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
    inputs: Vec<FactChain>,
    read_for: Vec<ValueId>,
    read: Vec<Carried>,
    bounds: Vec<Arc<Fact>>,
}

/// The facts at a block's points that continue one chain: its entry's, or a
/// bridge's.
#[derive(Clone, Default)]
struct Within {
    base: FactChain,
    /// What holds with a run of the facts added in the block, by where it
    /// begins and ends among them.
    runs: BTreeMap<(usize, usize), FactChain>,
    /// What holds with others of them, those last asked for: a fact added at
    /// an earlier point after one at a later one.
    apart: Option<(Vec<usize>, FactChain)>,
}

impl Within {
    /// `base` with those of the block's `added` facts at `places`, in order.
    fn at(
        &mut self,
        base: FactChain,
        added: &[(usize, Arc<Fact>)],
        places: Vec<usize>,
    ) -> FactChain {
        if !self.base.is(&base) {
            *self = Self {
                base,
                ..Self::default()
            };
        }
        let (Some(first), Some(last)) = (places.first().copied(), places.last().copied()) else {
            return self.base.clone();
        };
        let take = |from: &FactChain, places: &mut dyn Iterator<Item = usize>| {
            let facts = places
                .map(|place| Arc::clone(&added[place].1))
                .collect::<Vec<_>>();
            #[cfg(test)]
            counted::add([0, facts.len(), 0]);
            from.with(facts)
        };
        if last - first + 1 != places.len() {
            if let Some((known, facts)) = &self.apart
                && *known == places
            {
                return facts.clone();
            }
            let facts = take(&self.base, &mut places.iter().copied());
            self.apart = Some((places, facts.clone()));
            return facts;
        }
        let end = last + 1;
        let known = self.runs.range((first, first)..=(first, end)).next_back();
        let (from, facts) =
            known.map_or((first, &self.base), |((_, known), facts)| (*known, facts));
        if from == end {
            return facts.clone();
        }
        let facts = take(facts, &mut (from..end));
        self.runs.insert((first, end), facts.clone());
        facts
    }
}

/// A reference that the inputs of a block pass to it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PassedReference {
    pub(crate) value: IrValueId,
    /// The root of the variable that holds it, `None` for a delivered value.
    pub(crate) variable: Option<IrRootId>,
}

impl State<'_> {
    /// [`Self::facts_at`] as a list, which tests read.
    #[cfg(test)]
    pub(crate) fn facts(&mut self, point: Point) -> Result<Vec<Fact>, StateFailure> {
        Ok(self.facts_at(point)?.iter().cloned().collect())
    }

    /// The facts that hold before instruction `point.index` of its block.
    pub(crate) fn facts_at(&mut self, point: Point) -> Result<FactChain, StateFailure> {
        let applied = self.bridges.get(point.block.index()).map_or(0, |bridges| {
            bridges
                .iter()
                .filter(|bridge| bridge.index <= point.index)
                .count()
        });
        self.flowing(point, applied)
    }

    /// The facts at `point` where only the first `applied` bridges of its
    /// block apply.
    fn flowing(&mut self, point: Point, applied: usize) -> Result<FactChain, StateFailure> {
        let block = point.block.index();
        let bridge = applied
            .checked_sub(1)
            .and_then(|last| self.bridges.get(block)?.get(last))
            .map(|bridge| (bridge.number, bridge.index));
        let base = match (bridge, self.graph.rank(block)) {
            (Some((number, _)), _) => self.bridged(point.block, number)?,
            (None, Some(position)) => {
                self.facts_through(position)?;
                self.cache
                    .entries
                    .get(position)
                    .cloned()
                    .unwrap_or_default()
            }
            (None, None) => FactChain::default(),
        };
        let Some(added) = self.added.get(block) else {
            return Ok(base);
        };
        let here =
            |index: usize| index <= point.index && bridge.is_none_or(|(_, from)| index > from);
        let places = added
            .iter()
            .enumerate()
            .filter(|(_, (index, _))| here(*index))
            .map(|(place, _)| place)
            .collect::<Vec<_>>();
        if places.is_empty() {
            return Ok(base);
        }
        Ok(self
            .cache
            .within
            .entry((block, applied))
            .or_default()
            .at(base, added, places))
    }

    /// How often what holds at a point may have changed: a fact added, or
    /// what a member of overlapped statements begins or ends with.
    pub(crate) const fn revision(&self) -> usize {
        self.revision
    }

    /// The facts the bridge `number` of `block` gives.
    fn bridged(&mut self, block: IrBlockId, number: usize) -> Result<FactChain, StateFailure> {
        if let Some(known) = self.cache.bridged.get(&number) {
            return Ok(known.clone());
        }
        let from = self.bridges[block.index()]
            .iter()
            .find(|bridge| bridge.number == number)
            .map(|bridge| bridge.from.clone())
            .ok_or_else(|| StateFailure(format!("block {} has no bridge {number}", block.0)))?;
        let mut facts: Option<FactChain> = None;
        for source in from {
            let given = match source {
                Source::At(point) => self.facts_at(point)?,
                Source::Before(block, number) => {
                    let bridges = &self.bridges[block.index()];
                    let applied = bridges
                        .iter()
                        .position(|bridge| bridge.number == number)
                        .ok_or_else(|| {
                            StateFailure(format!("block {} has no bridge {number}", block.0))
                        })?;
                    let index = bridges[applied].index;
                    self.flowing(Point { block, index }, applied)?
                }
            };
            facts = Some(match facts {
                Some(facts) => {
                    let more = given
                        .since(&facts.common(&given))
                        .into_iter()
                        .cloned()
                        .collect::<Vec<_>>();
                    facts.with(more)
                }
                None => given,
            });
        }
        let facts = facts.unwrap_or_default();
        self.cache.bridged.insert(number, facts.clone());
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
        let storage =
            |root: IrRootId| matches!(form.analysis.roots[root.index()].key, IrRootKey::Storage(_));
        self.graph.resume(form, (start, begins), blocks, storage);
    }

    /// Gives what follows overlapped statements at `after` the facts each of
    /// them ends with: `members` are the bridges where those after the first
    /// begin. Statements around these that end or begin at the same point do
    /// so after them.
    pub(crate) fn rejoin(&mut self, members: &[(IrBlockId, usize)], after: Point) {
        self.revision += 1;
        let number = self.bridges.iter().map(Vec::len).sum();
        let mut from = members
            .iter()
            .map(|(block, number)| Source::Before(*block, *number))
            .collect::<Vec<_>>();
        from.push(Source::Before(after.block, number));
        let bridges = &mut self.bridges[after.block.index()];
        let place = bridges
            .iter()
            .take_while(|bridge| bridge.index < after.index)
            .count();
        bridges.insert(
            place,
            Bridge {
                number,
                index: after.index,
                from,
            },
        );
    }

    /// Forms entry facts from here on only of `blocks`, those a walk goes
    /// over; a block outside them has none.
    pub(crate) fn form_within(&mut self, blocks: HashSet<usize>) {
        self.revision += 1;
        let known = self.formed_within.replace(blocks);
        let formed = self.cache.entries.len();
        let anew = known.and_then(|known| {
            let within = self.formed_within.as_ref()?;
            self.graph.order[..formed]
                .iter()
                .position(|block| within.contains(block) && !known.contains(block))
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
                if rank > position
                    || (rank == position && index.is_none_or(|index| bridge.index >= index))
                {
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
            added.push((point.index, Arc::new(fact)));
        }
        if let Some(position) = self.graph.rank(block) {
            self.cache.entries.truncate(position + 1);
            self.unbridge(position, Some(point.index));
        }
    }

    /// Whether `value` was not yet said to be at most `bound` from `point`
    /// on, where `guard`'s value holds its variant, by a relation that reads it
    /// there [STATE-2]; it is from here.
    pub(crate) fn first_bounded(
        &mut self,
        point: Point,
        value: ValueId,
        bound: ValueId,
        guard: Option<(ValueId, u32)>,
    ) -> bool {
        self.bounded.insert((point, value, bound, guard))
    }

    /// Adds a fact that holds on `edge` [STATE-2]: it enters its target
    /// through that arm alone, and a join guards it by the other arms.
    pub(crate) fn add_on_edge(&mut self, edge: EdgeId, fact: Fact) -> Result<(), StateFailure> {
        let target = super::graph::Graph::edge_target(self.form, edge.from.index(), edge.slot)
            .ok_or_else(|| {
                StateFailure(format!("block {} has no edge {}", edge.from.0, edge.slot))
            })?;
        self.revision += 1;
        self.edge_added
            .entry(edge)
            .or_default()
            .push(Arc::new(fact));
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
            .ok_or_else(|| {
                StateFailure(format!("block {} has no edge {}", edge.from.0, edge.slot))
            })?;
        let mut facts = Vec::new();
        let selects = self
            .graph
            .incoming
            .get(target)
            .and_then(|incoming| {
                incoming.iter().find(|candidate| {
                    candidate.from == edge.from.index() && candidate.slot == edge.slot
                })
            })
            .and_then(|candidate| candidate.selects.clone());
        if let Some((scrutinee, selected)) = selects {
            facts.extend(self.selection(scrutinee, selected)?);
        }
        facts.extend(
            self.edge_added
                .get(&edge)
                .into_iter()
                .flatten()
                .map(|fact| fact.as_ref().clone()),
        );
        Ok(facts)
    }

    /// The selection a match edge makes of its scrutinee; none of a `Bool`
    /// where the fact sources publish, which add what the edge states of it
    /// [STATE-2].
    fn selection(
        &mut self,
        scrutinee: IrValueId,
        selected: Selected,
    ) -> Result<Option<Fact>, StateFailure> {
        let value = self.class(scrutinee)?;
        let published = self.sourced && self.type_of(value) == Some(CheckedType::Bool);
        Ok((!published).then_some(Fact::Selection { value, selected }))
    }

    /// How many block entries the state has formed, counting each forming
    /// again.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "the corpus recording counts block entries formed")
    )]
    pub(crate) const fn entry_builds(&self) -> usize {
        self.cache.builds
    }

    /// The derivation's work on the bounds of every join so far [STATE-4].
    pub(crate) fn join_work(&self) -> Work {
        self.cache.work
    }

    /// The facts at the start of every reachable block, by block.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the state's validation, which only tests run, reads every block's entry facts"
        )
    )]
    pub(super) fn entry_facts(&mut self) -> Result<Vec<FactChain>, StateFailure> {
        self.facts_through(usize::MAX)?;
        let mut entries = vec![FactChain::default(); self.form.blocks.len()];
        for (position, block) in self.graph.order.iter().enumerate() {
            entries[*block].clone_from(&self.cache.entries[position]);
        }
        Ok(entries)
    }

    /// Forms the facts at the start of each block in reverse postorder,
    /// through the block at `last`.
    fn facts_through(&mut self, last: usize) -> Result<(), StateFailure> {
        while self.cache.entries.len() <= last && self.cache.entries.len() < self.graph.order.len()
        {
            let position = self.cache.entries.len();
            let block = self.graph.order[position];
            if self
                .formed_within
                .as_ref()
                .is_some_and(|within| !within.contains(&block))
            {
                self.cache.entries.push(FactChain::default());
                continue;
            }
            let edges = self.graph.arms(block);
            let mut arms = Vec::with_capacity(edges.len());
            for edge in &edges {
                let facts = self.facts_at(self.end(block_id(edge.from)?))?;
                let mut more = Vec::new();
                if let Some((scrutinee, selected)) = &edge.selects {
                    more.extend(self.selection(*scrutinee, selected.clone())?.map(Arc::new));
                }
                let id = EdgeId {
                    from: block_id(edge.from)?,
                    slot: edge.slot,
                };
                more.extend(self.edge_added.get(&id).into_iter().flatten().cloned());
                arms.push(facts.with(more));
            }
            let here = match arms.len() {
                0 => FactChain::default(),
                1 => arms.pop().unwrap_or_default(),
                _ => {
                    if self.graph.is_header(block) {
                        join(block, &arms, &[], &self.conditions)?
                    } else {
                        self.leave_out(block, &arms)?;
                        let here = join(
                            block,
                            &arms,
                            self.left_out(block_id(block)?),
                            &self.conditions,
                        )?;
                        here.with(self.bounds_of(block, arms)?)
                    }
                }
            };
            self.cache.entries.push(here);
            self.cache.builds += 1;
        }
        Ok(())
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
    fn leave_out(&mut self, block: usize, arms: &[FactChain]) -> Result<(), StateFailure> {
        if self
            .cache
            .bounds
            .get(&block)
            .is_some_and(|computed| computed.inputs == arms)
            || self
                .contradicted
                .as_ref()
                .is_some_and(|known| !known.joins.contains(&block))
        {
            return Ok(());
        }
        let (contradictory, work) =
            derive::join::contradictory_inputs(self, block_id(block)?, arms)?;
        self.cache.work = derive::add(self.cache.work, work);
        #[cfg(test)]
        if self.selected.contains(&block) {
            let known = self.left_out.get(&block).map_or(&[][..], Vec::as_slice);
            self.left_out_late += contradictory
                .iter()
                .filter(|arm| !known.contains(arm))
                .count();
        }
        if !contradictory.is_empty() {
            self.left_out.insert(block, contradictory);
        }
        Ok(())
    }

    /// The bounds the join at `block` records [STATE-4], computed again only
    /// where its inputs' facts or the carried forms it read changed; the
    /// forms it carries replace those it carried before.
    fn bounds_of(
        &mut self,
        block: usize,
        arms: Vec<FactChain>,
    ) -> Result<Vec<Arc<Fact>>, StateFailure> {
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
        let bounds = joined.facts.into_iter().map(Arc::new).collect::<Vec<_>>();
        self.cache.bounds.insert(
            block,
            Computed {
                inputs: arms,
                read_for: joined.read_for,
                read: joined.read,
                bounds: bounds.clone(),
            },
        );
        Ok(bounds)
    }

    /// Makes `forms` the forms the join at `block` carries.
    fn carry(&mut self, block: usize, forms: Vec<Carried>) {
        if let Some(before) = self.cache.carried.remove(&block) {
            for value in before
                .iter()
                .flat_map(|form| form.form.iter().map(|(value, _)| *value))
            {
                if let Some(joins) = self.cache.naming.get_mut(&value) {
                    joins.retain(|join| *join != block);
                }
            }
        }
        for value in forms
            .iter()
            .flat_map(|form| form.form.iter().map(|(value, _)| *value))
        {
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
            index: self
                .form
                .blocks
                .get(block.index())
                .map_or(0, |body| body.instructions.len()),
        }
    }

    /// The values of the parameters of `block`: at a join, the values its
    /// inputs pass along their edges.
    pub(crate) fn parameter_values(
        &mut self,
        block: IrBlockId,
    ) -> Result<Vec<ValueId>, StateFailure> {
        let parameters = self
            .form
            .blocks
            .get(block.index())
            .map(|body| {
                body.parameters
                    .iter()
                    .map(|(value, _)| *value)
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        parameters
            .into_iter()
            .map(|value| self.class(value))
            .collect()
    }

    /// Each parameter of `block` that is a reference: the content of a
    /// reference variable, or a delivered value formed as one.
    pub(crate) fn parameter_references(
        &mut self,
        block: IrBlockId,
    ) -> Result<Vec<Option<PassedReference>>, StateFailure> {
        let form = self.form;
        let Some(body) = form.blocks.get(block.index()) else {
            return Ok(Vec::new());
        };
        let mut found = HashMap::new();
        let mut references = Vec::with_capacity(body.parameters.len());
        for ((value, _), role) in body.parameters.iter().zip(&body.parameter_roles) {
            references.push(match role.of {
                IrParameterOf::Content(root) => {
                    let holder = matches!(
                        form.analysis.roots.get(root.index()).map(|root| root.key),
                        Some(IrRootKey::Holder(_))
                    );
                    holder.then_some(PassedReference {
                        value: *value,
                        variable: Some(root),
                    })
                }
                IrParameterOf::Delivered => {
                    self.reference_named(*value, &mut found)?
                        .map(|_| PassedReference {
                            value: *value,
                            variable: None,
                        })
                }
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
            .filter(|(_, root)| {
                matches!(root.key, IrRootKey::Storage(CheckedPlaceRoot::Binding(_)))
            })
            .filter_map(|(index, _)| u32::try_from(index).ok().map(IrRootId))
            .collect()
    }

    /// The binding `root` is the storage or the reference of, `None` for a
    /// constant. A binding's number is its place among the declarations.
    pub(crate) fn root_binding(&self, root: IrRootId) -> Option<BindingId> {
        match self.form.analysis.roots.get(root.index())?.key {
            IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)) | IrRootKey::Holder(binding) => {
                Some(binding)
            }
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
            .filter(|measure| {
                self.types
                    .step(named, &Step::Measure(*measure), |_| None)
                    .is_ok()
            })
            .collect())
    }
}

/// How many facts of `copy` are not those of `held`, but copies of them.
#[cfg(test)]
fn chain_apart(held: Option<&FactChain>, copy: &FactChain) -> usize {
    copy.len() - held.map_or(0, |held| copy.common(held).len())
}

/// [`chain_apart`] of facts in a list.
#[cfg(test)]
fn list_apart<'l>(
    held: impl IntoIterator<Item = &'l Arc<Fact>>,
    copy: impl IntoIterator<Item = &'l Arc<Fact>>,
) -> usize {
    let mut held = held.into_iter();
    copy.into_iter()
        .filter(|fact| !held.next().is_some_and(|held| Arc::ptr_eq(held, fact)))
        .count()
}

#[cfg(test)]
impl Within {
    fn facts_apart(&self, copy: &Self) -> usize {
        let runs = copy
            .runs
            .iter()
            .map(|(run, facts)| chain_apart(self.runs.get(run), facts))
            .sum::<usize>();
        let others = copy
            .apart
            .iter()
            .map(|(_, facts)| chain_apart(self.apart.as_ref().map(|(_, facts)| facts), facts));
        chain_apart(Some(&self.base), &copy.base) + runs + others.sum::<usize>()
    }
}

#[cfg(test)]
impl Cache {
    fn facts_apart(&self, copy: &Self) -> usize {
        let entries = copy
            .entries
            .iter()
            .enumerate()
            .map(|(at, facts)| chain_apart(self.entries.get(at), facts));
        let bridged = copy
            .bridged
            .iter()
            .map(|(number, facts)| chain_apart(self.bridged.get(number), facts));
        let none = Within::default();
        let within = copy
            .within
            .iter()
            .map(|(at, within)| self.within.get(at).unwrap_or(&none).facts_apart(within));
        let joins = copy.bounds.iter().map(|(block, computed)| {
            let held = self.bounds.get(block);
            let inputs = computed.inputs.iter().enumerate();
            let inputs = inputs
                .map(|(arm, facts)| chain_apart(held.and_then(|held| held.inputs.get(arm)), facts));
            inputs.sum::<usize>()
                + list_apart(
                    held.into_iter().flat_map(|held| &held.bounds),
                    &computed.bounds,
                )
        });
        entries.chain(bridged).chain(within).chain(joins).sum()
    }
}

#[cfg(test)]
impl State<'_> {
    /// Counts the facts `copy`, a copy of this state, holds a copy of,
    /// wherever a state holds facts.
    pub(crate) fn count_copied_facts(&self, copy: &Self) {
        fn added(block: &[(usize, Arc<Fact>)]) -> impl Iterator<Item = &Arc<Fact>> {
            block.iter().map(|(_, fact)| fact)
        }
        let blocks = self
            .added
            .iter()
            .zip(&copy.added)
            .map(|(held, facts)| list_apart(added(held), added(facts)));
        let edges = copy.edge_added.iter().map(|(edge, facts)| {
            list_apart(self.edge_added.get(edge).into_iter().flatten(), facts)
        });
        let lists = blocks.chain(edges).sum::<usize>();
        let judged = chain_apart(Some(&self.judged.facts), &copy.judged.facts);
        counted::add([0, 0, self.cache.facts_apart(&copy.cache) + judged + lists]);
    }
}

/// The work of forming the facts of points, which the growth tests read and
/// the permission's recording prints.
#[cfg(test)]
pub(crate) mod counted {
    use std::cell::Cell;

    thread_local! {
        static WORK: Cell<[usize; 3]> = const { Cell::new([0; 3]) };
    }

    pub(super) fn add(more: [usize; 3]) {
        WORK.with(|work| work.set(std::array::from_fn(|at| work.get()[at] + more[at])));
    }

    /// The counts since they were last taken.
    pub(crate) fn so_far() -> [usize; 3] {
        WORK.with(Cell::get)
    }

    /// The facts the arms of joins added after what they share, the facts
    /// added in blocks that a chain was extended by, and the facts copied for
    /// a state of its own, since they were last taken.
    pub(crate) fn take() -> [usize; 3] {
        WORK.with(|work| work.replace([0; 3]))
    }
}
