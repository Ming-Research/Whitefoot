//! What must have been taken for a fact to hold after the joins it passed
//! [STATE-4]: at a join, the arms it holds on, each with what the fact was
//! under where that arm ends. A fact has one condition at a join however many
//! paths reach it, and equal conditions have one number, so a fact that holds
//! on some arms of many joins in a row is one entry whose condition shares
//! those of the joins before.

use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;

use super::facts::Fact;
use super::{State, StateFailure};
use crate::ir::IrBlockId;

/// A condition's number in the state that formed it and in that state's
/// copies. What a condition names was numbered before it.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct ConditionId(u32);

/// The join was reached by an arm of one of the alternatives, and what that
/// alternative names besides held where the arm ends.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct JoinCondition {
    pub(crate) join: IrBlockId,
    /// Arms numbered as `Graph::arms` orders the join's, sorted, as the
    /// alternatives are.
    pub(crate) alternatives: Vec<Alternative>,
}

pub(crate) type Alternative = (Vec<usize>, Option<ConditionId>);

/// The conditions formed so far, by number. They are only added to, so the
/// copies of a state share them.
#[derive(Default)]
pub(super) struct Conditions {
    formed: Vec<Rc<JoinCondition>>,
    numbers: HashMap<Rc<JoinCondition>, ConditionId>,
}

impl Conditions {
    /// The condition that `join` was reached by one of `alternatives`.
    pub(super) fn number(
        &mut self,
        join: IrBlockId,
        mut alternatives: Vec<Alternative>,
    ) -> Result<ConditionId, StateFailure> {
        alternatives.sort_unstable();
        let condition = Rc::new(JoinCondition { join, alternatives });
        if let Some(known) = self.numbers.get(&condition) {
            return Ok(*known);
        }
        let number = u32::try_from(self.formed.len())
            .map_err(|_| StateFailure("too many conditions".to_owned()))?;
        self.formed.push(Rc::clone(&condition));
        self.numbers.insert(condition, ConditionId(number));
        Ok(ConditionId(number))
    }
}

impl State<'_> {
    pub(crate) fn condition(
        &self,
        condition: ConditionId,
    ) -> Result<Rc<JoinCondition>, StateFailure> {
        let conditions = self.conditions.borrow();
        let formed = conditions.formed.get(condition.0 as usize);
        formed
            .cloned()
            .ok_or_else(|| StateFailure(format!("{condition:?} is another state's")))
    }

    /// `fact` where the join at `join` was reached by one of `arms`.
    pub(crate) fn on_arms(
        &self,
        join: IrBlockId,
        arms: Vec<usize>,
        fact: Fact,
    ) -> Result<Fact, StateFailure> {
        let (fact, further) = match fact {
            Fact::Guarded { condition, fact } => (fact, Some(condition)),
            fact => (Arc::new(fact), None),
        };
        let condition = self
            .conditions
            .borrow_mut()
            .number(join, vec![(arms, further)])?;
        Ok(Fact::Guarded { condition, fact })
    }
}

/// The alternatives of conditions read while problems are formed and settled,
/// which the growth tests read.
#[cfg(test)]
pub(crate) mod counted {
    use std::cell::Cell;

    thread_local! {
        static READ: Cell<usize> = const { Cell::new(0) };
    }

    pub(crate) fn add(more: usize) {
        READ.with(|read| read.set(read.get() + more));
    }

    /// How many were read since this was last asked.
    pub(crate) fn take() -> usize {
        READ.with(Cell::take)
    }
}
