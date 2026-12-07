//! Facts: what holds of values at each point. A match edge's selection holds
//! wherever the edge dominates; at a join, a fact some arms end with enters
//! once, guarded by the arms that lack it; a loop header takes only what
//! holds where the loop is entered, so no fact of a value one iteration
//! computed reaches the next.

use std::collections::HashMap;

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
    /// A bound a join records, with no condition [STATE-4]. `offered` where
    /// a later join takes it as a state form: a state form's bound no weaker
    /// than the fact it came from.
    Bound { relation: Relation<ValueId>, offered: bool },
}

impl Fact {
    /// The values the fact names, its guard's fact's included.
    pub(crate) fn values(&self) -> Vec<ValueId> {
        match self {
            Self::Selection { value, .. } => vec![*value],
            Self::Relation(relation) | Self::Bound { relation, .. } => {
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
/// reverse postorder, and the bounds each join recorded with the facts of
/// the inputs they were computed from.
#[derive(Default)]
pub(crate) struct Cache {
    entries: Vec<Vec<Fact>>,
    ends: Vec<Vec<Fact>>,
    bounds: HashMap<usize, (Vec<Vec<Fact>>, Vec<Fact>)>,
    /// The derivation's work on every join's bounds so far.
    pub(crate) work: Work,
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
    /// where its inputs' facts changed.
    fn bounds_of(&mut self, block: usize, arms: Vec<Vec<Fact>>) -> Result<Vec<Fact>, StateFailure> {
        if let Some((inputs, bounds)) = self.cache.bounds.get(&block)
            && *inputs == arms
        {
            return Ok(bounds.clone());
        }
        let join = IrBlockId(u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?);
        let (bounds, work) = derive::join::bounds(self, join, &arms)?;
        self.cache.work = derive::add(self.cache.work, work);
        self.cache.bounds.insert(block, (arms, bounds.clone()));
        Ok(bounds)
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
