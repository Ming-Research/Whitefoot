//! Facts: what holds of values at each point. A match edge's selection holds
//! wherever the edge dominates; at a join, a fact some arms end with enters
//! once, guarded by the arms that lack it; a loop header takes only what
//! holds where the loop is entered, so no fact of a value one iteration
//! computed reaches the next.

use super::super::relation::Relation;
use super::values::ValueId;
use super::{Point, State, StateFailure};
use crate::ir::IrBlockId;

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
    /// `excluded`, numbered as the join's incoming edges that are not
    /// backedges.
    Guarded {
        join: IrBlockId,
        excluded: Vec<usize>,
        fact: Box<Fact>,
    },
}

impl Fact {
    /// The values the fact names, its guard's fact's included.
    pub(crate) fn values(&self) -> Vec<ValueId> {
        match self {
            Self::Selection { value, .. } => vec![*value],
            Self::Relation(relation) => {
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

impl State<'_> {
    /// The facts that hold before instruction `point.index` of its block.
    pub(crate) fn facts(&mut self, point: Point) -> Result<Vec<Fact>, StateFailure> {
        self.entry_facts()?;
        let block = point.block.index();
        let mut facts = self
            .fact_entries
            .as_ref()
            .and_then(|entries| entries.get(block))
            .cloned()
            .unwrap_or_default();
        for (at, fact) in &self.added {
            if at.block == point.block && at.index <= point.index && !facts.contains(fact) {
                facts.push(fact.clone());
            }
        }
        Ok(facts)
    }

    /// Adds a fact that holds from `point` on, as a later fact source does.
    pub(crate) fn add(&mut self, point: Point, fact: Fact) {
        self.added.push((point, fact));
        self.fact_entries = None;
    }

    /// The facts at the start of every block, in reverse postorder.
    pub(super) fn entry_facts(&mut self) -> Result<(), StateFailure> {
        if self.fact_entries.is_some() {
            return Ok(());
        }
        let count = self.form.blocks.len();
        let mut entries: Vec<Vec<Fact>> = vec![Vec::new(); count];
        let mut ends: Vec<Vec<Fact>> = vec![Vec::new(); count];
        for position in 0..self.graph.order.len() {
            let block = self.graph.order[position];
            let edges = self.graph.arms(block);
            let mut arms = Vec::with_capacity(edges.len());
            for edge in &edges {
                let mut facts = ends[edge.from].clone();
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
                _ => join(block, &arms)?,
            };
            let mut end = here.clone();
            for (at, fact) in &self.added {
                if at.block.index() == block && !end.contains(fact) {
                    end.push(fact.clone());
                }
            }
            entries[block] = here;
            ends[block] = end;
        }
        self.fact_entries = Some(entries);
        Ok(())
    }
}
