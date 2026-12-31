//! What holds at a point as [STATE-2] and [STATE-4] say it, in whole lists: at
//! a join every arm's list is gone through, and a fact some arms lack is under
//! that join and what it was under before, once for each path it holds on.
//! The arms left out and the bounds recorded are the state's.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::super::conditions::ConditionId;
use super::super::fact_chain::FactChain;
use super::super::{EdgeId, Point, State, StateFailure};
use super::{Fact, Source, block_id};
use crate::ir::IrBlockId;

/// A fact, and the joins it is under, the last passed first, each with the
/// arms it holds on.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Listed {
    pub(crate) fact: Fact,
    pub(crate) under: Vec<(IrBlockId, Vec<usize>)>,
}

pub(crate) struct Lists<'s, 'f> {
    state: &'s mut State<'f>,
    entries: HashMap<usize, Vec<Listed>>,
}

fn include(list: &mut Vec<Listed>, more: impl IntoIterator<Item = Listed>) {
    for listed in more {
        if !list.contains(&listed) {
            list.push(listed);
        }
    }
}

fn plain(fact: Fact) -> Listed {
    Listed {
        fact,
        under: Vec::new(),
    }
}

fn shared(fact: &Arc<Fact>) -> Listed {
    plain(fact.as_ref().clone())
}

impl<'s, 'f> Lists<'s, 'f> {
    pub(crate) fn new(state: &'s mut State<'f>) -> Self {
        Self {
            state,
            entries: HashMap::new(),
        }
    }

    /// What holds before instruction `point.index` of its block, where the
    /// state formed the facts there.
    pub(crate) fn at(&mut self, point: Point) -> Result<Vec<Listed>, StateFailure> {
        let bridges = &self.state.bridges[point.block.index()];
        let applied = bridges
            .iter()
            .filter(|bridge| bridge.index <= point.index)
            .count();
        self.flowing(point, applied)
    }

    fn flowing(&mut self, point: Point, applied: usize) -> Result<Vec<Listed>, StateFailure> {
        let block = point.block.index();
        let bridge = applied
            .checked_sub(1)
            .map(|last| self.state.bridges[block][last].clone());
        let mut list = Vec::new();
        match &bridge {
            Some(bridge) => {
                for source in &bridge.from {
                    let given = match *source {
                        Source::At(point) => self.at(point)?,
                        Source::Before(block, number) => {
                            let bridges = &self.state.bridges[block.index()];
                            let applied = bridges
                                .iter()
                                .take_while(|bridge| bridge.number != number)
                                .count();
                            let index = bridges[applied].index;
                            self.flowing(Point { block, index }, applied)?
                        }
                    };
                    include(&mut list, given);
                }
            }
            None => list = self.entry(block)?,
        }
        for (index, fact) in &self.state.added[block] {
            if *index <= point.index && bridge.as_ref().is_none_or(|bridge| *index > bridge.index) {
                include(&mut list, [plain(fact.as_ref().clone())]);
            }
        }
        Ok(list)
    }

    fn entry(&mut self, block: usize) -> Result<Vec<Listed>, StateFailure> {
        if let Some(known) = self.entries.get(&block) {
            return Ok(known.clone());
        }
        let mut arms = Vec::new();
        if self.state.graph.rank(block).is_some() {
            for edge in self.state.graph.arms(block) {
                let from = block_id(edge.from)?;
                let mut list = self.at(self.state.end(from))?;
                if let Some((scrutinee, selected)) = edge.selects {
                    include(
                        &mut list,
                        self.state.selection(scrutinee, selected)?.map(plain),
                    );
                }
                let added = self.state.edge_added.get(&EdgeId {
                    from,
                    slot: edge.slot,
                });
                include(&mut list, added.into_iter().flatten().map(shared));
                arms.push(list);
            }
        }
        let list = match arms.len() {
            0 => Vec::new(),
            1 => arms.remove(0),
            _ if self.state.graph.is_header(block) => joined(block_id(block)?, &arms, &[]),
            _ => {
                let join = block_id(block)?;
                let mut list = joined(join, &arms, self.state.left_out(join));
                let computed = self.state.cache.bounds.get(&block);
                include(
                    &mut list,
                    computed
                        .into_iter()
                        .flat_map(|computed| &computed.bounds)
                        .map(shared),
                );
                list
            }
        };
        self.entries.insert(block, list.clone());
        Ok(list)
    }
}

fn joined(join: IrBlockId, arms: &[Vec<Listed>], left_out: &[usize]) -> Vec<Listed> {
    let remaining = (0..arms.len())
        .filter(|arm| !left_out.contains(arm))
        .collect::<Vec<_>>();
    let mut seen = HashSet::new();
    let mut list = Vec::new();
    for listed in remaining.iter().flat_map(|arm| &arms[*arm]) {
        if !seen.insert(listed) {
            continue;
        }
        let holding = remaining
            .iter()
            .copied()
            .filter(|arm| arms[*arm].contains(listed))
            .collect::<Vec<_>>();
        let mut listed = listed.clone();
        if holding.len() < remaining.len() {
            listed.under.insert(0, (join, holding));
        }
        list.push(listed);
    }
    list
}

/// The facts of `chain`, each once for each path of its condition.
pub(crate) fn by_paths(state: &State<'_>, chain: &FactChain) -> Result<Vec<Listed>, StateFailure> {
    fn paths(
        state: &State<'_>,
        condition: ConditionId,
        passed: &mut Vec<(IrBlockId, Vec<usize>)>,
        out: &mut Vec<Vec<(IrBlockId, Vec<usize>)>>,
    ) -> Result<(), StateFailure> {
        let condition = state.condition(condition)?;
        for (arms, further) in &condition.alternatives {
            passed.push((condition.join, arms.clone()));
            match further {
                Some(further) => paths(state, *further, passed, out)?,
                None => out.push(passed.clone()),
            }
            passed.pop();
        }
        Ok(())
    }
    let mut list = Vec::new();
    for fact in chain {
        match fact {
            Fact::Guarded { condition, fact } => {
                let mut under = Vec::new();
                paths(state, *condition, &mut Vec::new(), &mut under)?;
                list.extend(under.into_iter().map(|under| Listed {
                    fact: fact.as_ref().clone(),
                    under,
                }));
            }
            fact => list.push(plain(fact.clone())),
        }
    }
    Ok(list)
}
