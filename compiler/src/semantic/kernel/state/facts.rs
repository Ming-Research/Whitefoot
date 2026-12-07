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

use super::super::relation::{Atom, RangeClause, Read, Relation, Root};
use super::values::ValueId;
use super::{EdgeId, Point, State, StateFailure};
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

/// An affine sum over values whose coefficients and constant are each
/// `c0 + c1 * j` for one integer `j`: one side of a family's relation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct FamilySum {
    /// Each value with its coefficient's `c0` and `c1`.
    pub(crate) terms: Vec<(ValueId, i128, i128)>,
    pub(crate) constant: (i128, i128),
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
    /// `fact` holds where `guard` holds: a result fact after "when G:"
    /// [OP-17], or a routed postcondition where its result holds its variant
    /// [CALL-6]. The derivation judges the guard wherever the fact is read.
    When { guard: Box<Fact>, fact: Box<Fact> },
    /// For each integer `j >= 0`, `then <= 0` where `when <= 0`: a result
    /// fact "for each integer j >= 0" [OP-17], which the derivation
    /// instantiates at each `j` a literal of the problem compares it with.
    Family { when: FamilySum, then: FamilySum },
    /// A range clause [REL-1] that holds from `at` on: its reads are read at
    /// `at`, a root in `roots` standing for its value there.
    Clause {
        clause: RangeClause<Read>,
        at: Point,
        roots: Vec<(Root, ValueId)>,
    },
}

impl Fact {
    /// The values the fact names, its guard's fact's included.
    pub(crate) fn values(&self) -> Vec<ValueId> {
        match self {
            Self::Selection { value, .. } => vec![*value],
            Self::Relation(relation) => {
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
            Self::Clause { roots, .. } => roots.iter().map(|(_, value)| *value).collect(),
        }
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
        Relation::Atom(Atom::Compare(atom)) => keys.extend(atom.terms().iter().map(|(key, _)| key.clone())),
        Relation::Atom(Atom::Domain(atom)) => {
            for operand in &atom.operands {
                keys.extend(operand.terms.iter().map(|(key, _)| key.clone()));
            }
        }
    }
}

/// The facts of a join of `arms`, each arm's facts at its end: one entry per
/// fact, guarded by the arms that lack it.
fn join(block: usize, arms: &[Vec<Fact>]) -> Result<Vec<Fact>, StateFailure> {
    let join = block_id(block)?;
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

fn block_id(block: usize) -> Result<IrBlockId, StateFailure> {
    Ok(IrBlockId(
        u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?,
    ))
}

impl State<'_> {
    /// The facts that hold before instruction `point.index` of its block.
    pub(crate) fn facts(&mut self, point: Point) -> Result<Vec<Fact>, StateFailure> {
        let block = point.block.index();
        let mut facts = match self.graph.rank(block) {
            Some(rank) => {
                self.entries_through(rank + 1)?;
                self.fact_entries.get(block).cloned().unwrap_or_default()
            }
            None => Vec::new(),
        };
        if let Some(added) = self.added.get(block) {
            for (index, fact) in added {
                if *index <= point.index && !facts.contains(fact) {
                    facts.push(fact.clone());
                }
            }
        }
        Ok(facts)
    }

    /// Adds a fact that holds from `point` on, as a later fact source does.
    /// The block's own entry does not read it, so only the entries after the
    /// block are formed again.
    pub(crate) fn add(&mut self, point: Point, fact: Fact) {
        let block = point.block.index();
        if let Some(added) = self.added.get_mut(block) {
            added.push((point.index, fact));
        }
        if let Some(rank) = self.graph.rank(block) {
            self.facts_upto = self.facts_upto.min(rank + 1);
        }
    }

    /// Adds a fact that holds on `edge` [STATE-2]: it enters its target
    /// through that arm alone, and a join guards it by the other arms.
    pub(crate) fn add_on_edge(&mut self, edge: EdgeId, fact: Fact) -> Result<(), StateFailure> {
        let target = super::graph::Graph::edge_target(self.form, edge.from.index(), edge.slot)
            .ok_or_else(|| StateFailure(format!("block {} has no edge {}", edge.from.0, edge.slot)))?;
        self.edge_added.entry(edge).or_default().push(fact);
        if let Some(rank) = self.graph.rank(target) {
            self.facts_upto = self.facts_upto.min(rank);
        }
        Ok(())
    }

    /// How many block entries the state has formed, counting each forming
    /// again.
    pub(crate) const fn entry_builds(&self) -> usize {
        self.entry_builds
    }

    /// The facts at the start of every reachable block.
    pub(super) fn entry_facts(&mut self) -> Result<(), StateFailure> {
        self.entries_through(self.graph.order.len())
    }

    /// Forms the entry and end facts of the first `count` blocks of the
    /// reverse postorder that are not formed yet.
    fn entries_through(&mut self, count: usize) -> Result<(), StateFailure> {
        let count = count.min(self.graph.order.len());
        while self.facts_upto < count {
            let position = self.facts_upto;
            let block = self.graph.order[position];
            let edges = self.graph.arms(block);
            let mut arms = Vec::with_capacity(edges.len());
            for edge in &edges {
                let formed = self.graph.rank(edge.from).is_some_and(|rank| rank < position);
                let mut facts = if formed {
                    self.fact_ends[edge.from].clone()
                } else {
                    Vec::new()
                };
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
                _ => join(block, &arms)?,
            };
            let mut end = here.clone();
            if let Some(added) = self.added.get(block) {
                for (_, fact) in added {
                    if !end.contains(fact) {
                        end.push(fact.clone());
                    }
                }
            }
            self.fact_entries[block] = here;
            self.fact_ends[block] = end;
            self.facts_upto += 1;
            self.entry_builds += 1;
        }
        Ok(())
    }
}
