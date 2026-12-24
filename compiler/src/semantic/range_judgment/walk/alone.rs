//! [RANGE-5] what one execution of a certified loop's body establishes.
//!
//! The certificate's executions start at the loop's entry, where a header
//! invariant of the loop need not hold: it holds at an iteration because the
//! iterations before it completed. An invariant the body states may rest on
//! one, and so may an operand interval ordinary entailment read. In a loop
//! with a header invariant, each is therefore proved again in the execution's
//! own state before the walk assumes it. What a call ensures and what a partial
//! operation yields rest on what they require, so there each requirement is
//! proved again first. The walk then holds no value outside its type, which
//! would contradict the state and separate every pair of accesses.

use std::collections::{BTreeMap, BTreeSet};

use super::super::super::model::CheckedLoopInvariant;
use super::*;

/// Whether the walk is one execution of a certified loop's body.
#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Alone {
    /// Every invariant holds where it is stated.
    No,
    /// Only what this walk proves holds.
    Proved,
    /// A dry walk that learns what a loop inside writes assumes nothing, so
    /// it reaches every write.
    Nothing,
}

/// What proving facts again came to in the executions of one certificate.
#[derive(Default)]
pub(super) struct Again {
    /// Header invariants of loops inside that this execution does not prove.
    /// A loop around one is walked again only with fewer facts, so none of
    /// them is asked for again.
    pub(super) dropped: BTreeSet<NodePath>,
    /// Every body invariant some execution does not prove, in source order.
    pub(super) unproved: BTreeSet<NodePath>,
    /// Every call some execution does not prove the requirements of.
    pub(super) calls: BTreeSet<NodePath>,
    /// Every operation some execution does not prove defined, so that it
    /// yields an unknown there.
    pub(super) operations: BTreeSet<NodePath>,
    /// The first invariant or step whose proof reached a structural ceiling [RANGE-3].
    pub(super) ceiling: Option<(NodePath, &'static str)>,
    /// What this checker lacks to decide some fact it left unproved.
    pub(super) limit: Option<UnsupportedSemanticFeature>,
}

/// One loop as its walk begins.
pub(super) struct Inner<'loop_> {
    pub(super) entry: &'loop_ State,
    pub(super) modified: &'loop_ Modified,
    pub(super) id: CheckedLoopId,
    /// A counted loop's binder and its endpoints.
    pub(super) counted: Option<(BindingId, &'loop_ Linear, &'loop_ Linear)>,
    pub(super) body: &'loop_ [CheckedStatement],
}

/// One walk of a loop's body from its header.
pub(super) struct Round {
    pub(super) header: State,
    /// How many conditions every state of the loop shares.
    pub(super) fork: usize,
    /// A counted loop's binder at the header.
    pub(super) index: Option<Linear>,
    /// The state on each backedge, a counted loop's binder advanced.
    pub(super) backedges: Vec<State>,
    pub(super) breaks: Vec<State>,
}

/// How much a walk had recorded when a round began.
pub(super) struct Recorded {
    accesses: usize,
    unplaced: usize,
    breaks: BTreeMap<u32, usize>,
    continues: BTreeMap<u32, usize>,
    gives: Vec<usize>,
}

fn lengths(states: &BTreeMap<u32, Vec<State>>) -> BTreeMap<u32, usize> {
    states
        .iter()
        .map(|(id, states)| (*id, states.len()))
        .collect()
}

fn shorten(states: &mut BTreeMap<u32, Vec<State>>, lengths: &BTreeMap<u32, usize>) {
    states.retain(|id, _| lengths.contains_key(id));
    for (id, length) in lengths {
        if let Some(states) = states.get_mut(id) {
            states.truncate(*length);
        }
    }
}

impl Walker<'_> {
    /// Walks a loop's body once from a header that assumes `affine` and
    /// `invariants`.
    pub(super) fn round(
        &mut self,
        inner: &Inner<'_>,
        affine: &[CheckedLoopInvariant],
        invariants: &[CheckedRangeClause],
    ) -> Round {
        #[cfg(test)]
        if self.alone == Alone::Proved {
            tests::count(inner.id);
        }
        let mut header = self.header(inner.entry, inner.modified);
        let index = inner.counted.map(|_| self.world.opaque(None));
        if let (Some((binder, low, _)), Some(index)) = (inner.counted, &index) {
            header.values.insert(binder, Value::Int(index.clone()));
            header
                .conds
                .push(literal(index.clone(), Relation::GreaterEqual, low.clone()));
        }
        self.assume_affine(&mut header, affine);
        let fork = header.conds.len();
        let mut added = Vec::with_capacity(invariants.len());
        for clause in invariants {
            let mut scratch = header.clone();
            let frame = self.binding_frame(&mut scratch, clause, &header);
            added.push(self.add_fact(clause.clone(), frame));
        }
        header.facts.extend(added);
        let mut state = header.clone();
        if let (Some((_, _, high)), Some(index)) = (inner.counted, &index) {
            state
                .conds
                .push(literal(index.clone(), Relation::Less, high.clone()));
        }
        let outside = self.breaks.remove(&inner.id.0);
        let end = self.block(state, inner.body);
        let mut backedges = self.continues.remove(&inner.id.0).unwrap_or_default();
        backedges.extend(end);
        if let (Some((binder, ..)), Some(index)) = (inner.counted, &index) {
            for end in &mut backedges {
                let next = index
                    .plus_constant(1)
                    .unwrap_or_else(|| self.world.opaque(None));
                end.values.insert(binder, Value::Int(next));
            }
        }
        let breaks = self.breaks.remove(&inner.id.0).unwrap_or_default();
        if let Some(outside) = outside {
            self.breaks.insert(inner.id.0, outside);
        }
        Round {
            header,
            fork,
            index,
            backedges,
            breaks,
        }
    }

    /// Walks a loop and answers with the header invariants its walk assumed:
    /// all of them, or, in one execution of a certified loop's body, those
    /// that execution proves.
    pub(super) fn walk_loop(
        &mut self,
        inner: &Inner<'_>,
        affine: &[CheckedLoopInvariant],
        invariants: Vec<CheckedRangeClause>,
    ) -> (Round, Vec<CheckedLoopInvariant>, Vec<CheckedRangeClause>) {
        if self.records_apart(inner.id) {
            return self.walk_recorded_apart(inner, affine, invariants);
        }
        self.walk_settled(inner, affine, invariants)
    }

    /// As [`Self::walk_loop`], recording whatever the walk accesses.
    pub(super) fn walk_settled(
        &mut self,
        inner: &Inner<'_>,
        affine: &[CheckedLoopInvariant],
        invariants: Vec<CheckedRangeClause>,
    ) -> (Round, Vec<CheckedLoopInvariant>, Vec<CheckedRangeClause>) {
        match self.alone {
            Alone::No => {
                let round = self.round(inner, affine, &invariants);
                (round, affine.to_vec(), invariants)
            }
            Alone::Nothing => (self.round(inner, &[], &[]), Vec::new(), Vec::new()),
            Alone::Proved => self.settle(inner, affine.to_vec(), invariants),
        }
    }

    /// Finds the largest set of a loop's header invariants whose members each
    /// hold at the loop's entry and, with the set assumed at the header, on
    /// every backedge. The round that confirms the set is the loop's walk; a
    /// round some member fails leaves no record.
    fn settle(
        &mut self,
        inner: &Inner<'_>,
        mut affine: Vec<CheckedLoopInvariant>,
        mut invariants: Vec<CheckedRangeClause>,
    ) -> (Round, Vec<CheckedLoopInvariant>, Vec<CheckedRangeClause>) {
        let looped = self.cite.clone();
        let mut first = inner.entry.clone();
        if let Some((binder, low, _)) = inner.counted {
            first.values.insert(binder, Value::Int(low.clone()));
        }
        affine.retain(|invariant| {
            !self.again.dropped.contains(&invariant.relation.node_path)
                && self.affine_holds(&first, invariant)
        });
        invariants.retain(|clause| {
            !self.again.dropped.contains(&clause.node) && self.clause_holds(&first, clause)
        });
        loop {
            self.cite = looped.clone();
            let recorded = self.recorded();
            let round = self.round(inner, &affine, &invariants);
            let assumed = affine.len() + invariants.len();
            let ends = &round.backedges;
            affine.retain(|invariant| ends.iter().all(|end| self.affine_holds(end, invariant)));
            invariants.retain(|clause| ends.iter().all(|end| self.clause_holds(end, clause)));
            if affine.len() + invariants.len() == assumed {
                return (round, affine, invariants);
            }
            self.forget_since(&recorded);
        }
    }

    pub(super) fn recorded(&self) -> Recorded {
        let recording = self.recording.as_ref();
        Recorded {
            accesses: recording.map_or(0, |recording| recording.accesses.len()),
            unplaced: recording.map_or(0, |recording| recording.unplaced.len()),
            breaks: lengths(&self.breaks),
            continues: lengths(&self.continues),
            gives: self.gives.iter().map(Vec::len).collect(),
        }
    }

    fn forget_since(&mut self, recorded: &Recorded) {
        if let Some(recording) = &mut self.recording {
            recording.accesses.truncate(recorded.accesses);
            recording.unplaced.truncate(recorded.unplaced);
        }
        self.leave_since(recorded);
    }

    /// Forgets the states a walk left its loops and values with, and keeps
    /// the accesses it recorded.
    pub(super) fn leave_since(&mut self, recorded: &Recorded) {
        shorten(&mut self.breaks, &recorded.breaks);
        shorten(&mut self.continues, &recorded.continues);
        for (sink, length) in self.gives.iter_mut().zip(&recorded.gives) {
            sink.truncate(*length);
        }
    }

    /// Whether [RANGE-3]'s derivation proves each goal of the fact at `node`
    /// in this execution's state.
    pub(super) fn proves(
        &mut self,
        node: &NodePath,
        state: &State,
        goals: &[Literal],
        written: &[(FactId, Vec<Linear>, Vec<Linear>)],
    ) -> bool {
        let failures: Vec<_> = goals.iter().map(|goal| vec![negated(goal)]).collect();
        self.excludes(node, state, &failures, written)
    }

    /// Whether [RANGE-3]'s derivation contradicts each of `failures`, the
    /// ways the fact at `node` could fail, in this execution's state.
    fn excludes(
        &mut self,
        node: &NodePath,
        state: &State,
        failures: &[Vec<Literal>],
        written: &[(FactId, Vec<Linear>, Vec<Linear>)],
    ) -> bool {
        for failure in failures {
            let (units, choices) = state.premises(&self.world);
            let mut query = Query {
                units,
                choices,
                ..Query::default()
            };
            query.units.extend(failure.iter().cloned());
            let verdict = facts::judge(
                &mut self.world,
                &self.facts,
                &state.facts,
                &state.guarded,
                written,
                query,
            );
            match verdict {
                Ok(Verdict::Refuted) => {}
                Ok(_) => return false,
                Err(capacity) => {
                    self.reached(node, capacity);
                    return false;
                }
            }
        }
        true
    }

    /// Whether the walk may use what the operation at `node` yields beyond a
    /// value of its type: in one execution of a certified loop's body, only
    /// where that execution excludes each of `failures`, the ways the
    /// operation is undefined.
    pub(super) fn defined(
        &mut self,
        node: &NodePath,
        state: &State,
        failures: Result<Vec<Vec<Literal>>, GoalFailure>,
    ) -> bool {
        match self.alone {
            Alone::No => return true,
            Alone::Nothing => return false,
            Alone::Proved => {}
        }
        let held = match failures {
            Ok(failures) => self.excludes(node, state, &failures, &[]),
            Err(failure) => {
                if failure == GoalFailure::Arithmetic {
                    self.reached(node, Capacity::Arithmetic);
                }
                false
            }
        };
        if !held {
            self.again.operations.insert(node.clone());
        }
        held
    }

    /// As [`Self::defined`], for an operation whose exact result `value` has
    /// to lie in `ty`.
    pub(super) fn in_domain(
        &mut self,
        node: &NodePath,
        state: &State,
        value: &Value,
        ty: CheckedType,
    ) -> bool {
        let failures = ordinary::range_goals(value, ty)
            .map(|goals| goals.iter().map(|goal| vec![negated(goal)]).collect())
            .ok_or(GoalFailure::Unrepresentable);
        self.defined(node, state, failures)
    }

    fn reached(&mut self, node: &NodePath, capacity: Capacity) {
        if capacity == Capacity::Arithmetic {
            self.again
                .limit
                .get_or_insert(UnsupportedSemanticFeature::RangeArithmetic);
        } else {
            self.again
                .ceiling
                .get_or_insert_with(|| (node.clone(), capacity.describe()));
        }
    }

    /// Whether this execution proves an affine invariant where it is owed.
    pub(super) fn stated_holds(
        &mut self,
        node: &NodePath,
        state: &State,
        goals: Result<&[Literal], GoalFailure>,
        written: &[(FactId, Vec<Linear>, Vec<Linear>)],
    ) -> bool {
        let held = self.goals_hold(node, state, goals, written);
        if !held {
            self.again.unproved.insert(node.clone());
        }
        held
    }

    /// Whether this execution proves each goal formed for the fact at `node`.
    /// One that could not be formed is not proved.
    pub(super) fn goals_hold(
        &mut self,
        node: &NodePath,
        state: &State,
        goals: Result<&[Literal], GoalFailure>,
        written: &[(FactId, Vec<Linear>, Vec<Linear>)],
    ) -> bool {
        match goals {
            Ok(goals) => self.proves(node, state, goals, written),
            Err(failure) => {
                if failure == GoalFailure::Arithmetic {
                    self.reached(node, Capacity::Arithmetic);
                }
                false
            }
        }
    }

    fn affine_holds(&mut self, state: &State, invariant: &CheckedLoopInvariant) -> bool {
        let node = &invariant.relation.node_path;
        let mut scratch = state.clone();
        let goals = self.affine_relation(&mut scratch, &invariant.relation);
        let held = self.stated_holds(node, &scratch, goals.as_deref().map_err(|it| *it), &[]);
        if !held {
            self.again.dropped.insert(node.clone());
        }
        held
    }

    fn clause_holds(&mut self, state: &State, clause: &CheckedRangeClause) -> bool {
        let mut scratch = state.clone();
        let frame = self.binding_frame(&mut scratch, clause, state);
        let held = self.framed_holds(&clause.node, state, clause, &frame);
        if !held {
            self.again.unproved.insert(clause.node.clone());
            self.again.dropped.insert(clause.node.clone());
        }
        held
    }

    /// Whether this execution proves a range clause owed at `node`.
    pub(super) fn framed_holds(
        &mut self,
        node: &NodePath,
        state: &State,
        clause: &CheckedRangeClause,
        frame: &Frame,
    ) -> bool {
        let prior = self.issues.len();
        let held = match self.holds(state, clause, frame) {
            Ok(left) => left.is_none(),
            Err(capacity) => {
                self.reached(node, capacity);
                false
            }
        };
        // A clause this checker cannot decide is one it does not prove here:
        // it is owed nothing, so it matters only if the certificate fails.
        for issue in self.issues.drain(prior..) {
            if let RangeIssue::Unsupported { feature, .. } = issue {
                self.again.limit.get_or_insert(feature);
            }
        }
        held
    }
}

#[cfg(test)]
pub(super) mod tests {
    use std::cell::{Cell, RefCell};
    use std::collections::BTreeMap;

    use crate::SemanticOutcome;
    use crate::semantic::model::CheckedLoopId;
    use crate::semantic::tests::with_semantics;

    thread_local! {
        /// For each execution of a certificate, how often each loop inside
        /// was walked from a header.
        static WALKS: RefCell<Vec<BTreeMap<u32, usize>>> = const { RefCell::new(Vec::new()) };
        /// The same for each execution walked to ask a certificate which
        /// layers it holds beside.
        static ASKED: RefCell<Vec<BTreeMap<u32, usize>>> = const { RefCell::new(Vec::new()) };
        static ASKING: Cell<bool> = const { Cell::new(false) };
    }

    pub(in super::super) fn execution(asking: bool) {
        ASKING.with(|now| now.set(asking));
        let walks = if asking { &ASKED } else { &WALKS };
        walks.with(|walks| walks.borrow_mut().push(BTreeMap::new()));
    }

    pub(super) fn count(id: CheckedLoopId) {
        let walks = if ASKING.with(Cell::get) {
            &ASKED
        } else {
            &WALKS
        };
        walks.with(|walks| {
            if let Some(walks) = walks.borrow_mut().last_mut() {
                *walks.entry(id.0).or_default() += 1;
            }
        });
    }

    /// A certified loop with `depth` loops nested in it, each with one header
    /// invariant: one an execution of the body proves where `kept`, and else
    /// one that rests on the certified loop's own.
    pub(in super::super) fn nest(depth: usize, kept: bool) -> String {
        let mut open = String::new();
        let mut close = String::new();
        for level in 1..=depth {
            let indent = "  ".repeat(level + 1);
            let (bound, next) = if kept {
                (format!("r{level}"), format!("y{level} +wrap 1_u64"))
            } else {
                ("done".to_owned(), "k".to_owned())
            };
            open.push_str(&format!(
                "{indent}let y{level} = 0_u64;\n{indent}for (\n{indent}  r{level} in 0_u64..2_u64,\n{indent}  invariant held{level}: y{level} <= {bound}\n{indent}) {{\n"
            ));
            close = format!("{indent}  set y{level} = {next};\n{indent}}}\n{close}");
        }
        format!(
            "fn trail(count: u64) -> result: u64 pure {{
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {{
    }}
  ) {{
{open}{close}    set done = done +wrap 1_u64;
  }}
  return done;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
        )
    }

    /// The walks of each loop inside in every execution, outermost first.
    fn walks(source: &str) -> Vec<Vec<usize>> {
        counted(source, &WALKS)
    }

    /// As [`walks`], for the executions that ask which layers hold together.
    pub(in super::super) fn asked(source: &str) -> Vec<Vec<usize>> {
        counted(source, &ASKED)
    }

    fn counted(
        source: &str,
        walks: &'static std::thread::LocalKey<RefCell<Vec<BTreeMap<u32, usize>>>>,
    ) -> Vec<Vec<usize>> {
        walks.with(|walks| walks.borrow_mut().clear());
        with_semantics(source.as_bytes(), |outcome| {
            assert!(
                matches!(outcome, SemanticOutcome::Complete(_)),
                "{source}\n{outcome:?}"
            );
        });
        walks.with(|walks| {
            walks
                .borrow()
                .iter()
                .map(|walks| walks.values().copied().collect())
                .collect()
        })
    }

    /// Checking work is linear in the nesting: a body is walked once where
    /// each invariant holds, and once more for each invariant dropped in its
    /// loop or in one around it.
    #[test]
    fn a_loop_inside_a_certificate_is_walked_once_more_per_dropped_invariant() {
        for depth in [2, 4, 6] {
            for kept in [true, false] {
                let expected: Vec<usize> = (1..=depth)
                    .map(|level| if kept { 1 } else { 1 + level })
                    .collect();
                let walks = walks(&nest(depth, kept));
                assert!(!walks.is_empty(), "a certificate has two executions");
                for execution in walks {
                    assert_eq!(execution, expected, "depth {depth}, kept {kept}");
                }
            }
        }
    }
}
