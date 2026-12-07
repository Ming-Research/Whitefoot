//! Facts: what holds of values at each point. A match edge's selection holds
//! wherever the edge dominates; at a join, a fact some arms end with enters
//! once, guarded by the arms that lack it; a loop header takes only what
//! holds where the loop is entered, so no fact of a value one iteration
//! computed reaches the next.

use std::collections::{HashMap, HashSet};

use super::super::derive::number::Num;
use super::super::derive::{self, search::Work};
use super::super::relation::Relation;
use super::values::{Step, ValueId};
use super::{Point, State, StateFailure};
use crate::ir::{IrBlockId, IrRootId, IrRootKey};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::CheckedMeasure;

/// What a match edge selects of its scrutinee.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Selected {
    /// An enum or `Bool` variant, by number.
    Tag(u32),
    /// One integer value.
    Integer(i128),
    /// Any integer but these.
    Other(Vec<i128>),
}

/// One fact about values.
#[derive(Clone, Debug, Eq, PartialEq)]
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
    /// A bound a join records, with no condition [STATE-4]. It gives a later
    /// join no state form; a bound the join also carries does, as a
    /// [`Carried`] form.
    Bound { relation: Relation<ValueId> },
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
                relation_values(relation, &mut values);
                values
            }
            Self::Guarded { fact, .. } => fact.values(),
        }
    }
}

fn relation_values(relation: &Relation<ValueId>, values: &mut Vec<ValueId>) {
    use super::super::relation::Atom;
    match relation {
        Relation::True | Relation::False => {}
        Relation::Not(inner) => relation_values(inner, values),
        Relation::And(parts) | Relation::Or(parts) => {
            for part in parts {
                relation_values(part, values);
            }
        }
        Relation::Atom(Atom::Compare(atom)) => values.extend(atom.terms().iter().map(|(key, _)| *key)),
        Relation::Atom(Atom::Domain(atom)) => {
            for operand in &atom.operands {
                values.extend(operand.terms.iter().map(|(key, _)| *key));
            }
        }
    }
}

/// The facts of a join of `arms`, each arm's facts at its end: one entry per
/// fact, guarded by the arms that lack it.
fn join(block: usize, arms: &[Vec<Fact>]) -> Result<Vec<Fact>, StateFailure> {
    let join = IrBlockId(u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?);
    let mut joined = Vec::new();
    let mut seen: Vec<&Fact> = Vec::new();
    for arm in arms {
        for fact in arm {
            if seen.contains(&fact) {
                continue;
            }
            seen.push(fact);
            let excluded = arms
                .iter()
                .enumerate()
                .filter(|(_, facts)| !facts.contains(fact))
                .map(|(position, _)| position)
                .collect::<Vec<_>>();
            joined.push(if excluded.is_empty() {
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

/// The facts at the start and end of each block computed so far, in
/// reverse postorder; the bounds each join recorded, with what they were
/// computed from; and the forms each join carries, by join and by each value
/// they name.
#[derive(Default)]
pub(crate) struct Cache {
    entries: Vec<Vec<Fact>>,
    ends: Vec<Vec<Fact>>,
    bounds: HashMap<usize, Computed>,
    carried: HashMap<usize, Vec<Carried>>,
    naming: HashMap<ValueId, Vec<usize>>,
    /// The derivation's work on every join's bounds so far.
    pub(crate) work: Work,
}

/// A join's bounds and what they were computed from: the facts its inputs
/// end with, the values whose carried forms it read, and those forms.
struct Computed {
    inputs: Vec<Vec<Fact>>,
    read_for: Vec<ValueId>,
    read: Vec<Carried>,
    bounds: Vec<Fact>,
}

impl State<'_> {
    /// The facts that hold before instruction `point.index` of its block.
    pub(crate) fn facts(&mut self, point: Point) -> Result<Vec<Fact>, StateFailure> {
        let position = self.graph.rank_of(point.block.index());
        self.facts_through(position)?;
        let mut facts = self.cache.entries.get(position).cloned().unwrap_or_default();
        for (at, fact) in &self.added {
            if at.block == point.block && at.index <= point.index && !facts.contains(fact) {
                facts.push(fact.clone());
            }
        }
        Ok(facts)
    }

    /// Adds a fact that holds from `point` on, as a later fact source does:
    /// the facts of the blocks before its block stay as they are.
    pub(crate) fn add(&mut self, point: Point, fact: Fact) {
        self.added.push((point, fact));
        let position = self.graph.rank_of(point.block.index());
        self.cache.entries.truncate(position);
        self.cache.ends.truncate(position);
    }

    /// The derivation's work on the bounds of every join so far [STATE-4].
    pub(crate) fn join_work(&self) -> Work {
        self.cache.work
    }

    /// The facts at the start of every reachable block, by block.
    pub(super) fn entry_facts(&mut self) -> Result<Vec<Vec<Fact>>, StateFailure> {
        self.facts_through(usize::MAX)?;
        let mut entries = vec![Vec::new(); self.form.blocks.len()];
        for (position, block) in self.graph.order.iter().enumerate() {
            entries[*block].clone_from(&self.cache.entries[position]);
        }
        Ok(entries)
    }

    /// Computes the facts at the start and end of each block in reverse
    /// postorder, through the block at `last`.
    fn facts_through(&mut self, last: usize) -> Result<(), StateFailure> {
        while self.cache.entries.len() <= last && self.cache.entries.len() < self.graph.order.len() {
            let position = self.cache.entries.len();
            let block = self.graph.order[position];
            let edges = self.graph.arms(block);
            let mut arms = Vec::with_capacity(edges.len());
            for edge in &edges {
                let from = self.graph.rank_of(edge.from);
                let mut facts = self.cache.ends.get(from).cloned().unwrap_or_default();
                if let Some((scrutinee, selected)) = &edge.selects {
                    let value = self.class(*scrutinee)?;
                    let fact = Fact::Selection {
                        value,
                        selected: selected.clone(),
                    };
                    if !facts.contains(&fact) {
                        facts.push(fact);
                    }
                }
                arms.push(facts);
            }
            let here = match arms.len() {
                0 => Vec::new(),
                1 => arms.pop().unwrap_or_default(),
                _ => {
                    let mut here = join(block, &arms)?;
                    if !self.graph.is_header(block) {
                        here.extend(self.bounds_of(block, arms)?);
                    }
                    here
                }
            };
            let mut end = here.clone();
            for (at, fact) in &self.added {
                if at.block.index() == block && !end.contains(fact) {
                    end.push(fact.clone());
                }
            }
            self.cache.entries.push(here);
            self.cache.ends.push(end);
        }
        Ok(())
    }

    /// The bounds the join at `block` records [STATE-4], computed again only
    /// where its inputs' facts or the carried forms it read changed; the
    /// forms it carries replace those it carried before.
    fn bounds_of(&mut self, block: usize, arms: Vec<Vec<Fact>>) -> Result<Vec<Fact>, StateFailure> {
        let join = IrBlockId(u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?);
        if let Some(computed) = self.cache.bounds.get(&block)
            && computed.inputs == arms
            && self.carried_at(&computed.read_for, self.fork(join)) == computed.read
        {
            return Ok(computed.bounds.clone());
        }
        let joined = derive::join::bounds(self, join, &arms)?;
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
        joins.sort_by_key(|join| self.graph.rank_of(*join));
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
