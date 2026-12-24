//! [PAR-1] the permissions of layers that lie in one another, taken together.
//!
//! Each judgment of a pair or a loop reads the grounds of its own layer. A
//! certificate is a ground of every layer it separates two accesses across:
//! its derivation may use a fact that an iteration of a loop inside, or an
//! earlier member of a run inside, establishes, and that layer then keeps its
//! source order. So once each loop has its own verdict, every certified loop
//! that keeps its permission is asked which layers inside it holds beside,
//! loops first and runs once the pairs are judged.
//!
//! The questions one certificate answers are bounded: [`JUDGMENTS`] judgments
//! in all, whatever the nesting, so that a deeper or longer body adds no more
//! walks of it. Past them a layer it might need yields, and of the runs only
//! what it has not answered for.

use std::collections::{BTreeMap, BTreeSet};

use super::super::loop_permission::{LoopDenial, LoopPermission, encloses};
use super::super::model::{CheckedFunction, CheckedLoopId, CheckedStatement};
use super::super::range_judgment::{Answer, Question, WithheldLoop};
use super::push_nested_blocks;
use crate::NodePath;

/// How many times one certificate is judged again for the layers inside it.
pub(crate) const JUDGMENTS: usize = 8;
/// How many of them the loops inside may take, so that some are left for runs.
const LOOP_JUDGMENTS: usize = 5;

/// Asks certified loops of one function which layers they hold beside. An
/// answer names what yields; a loop without one holds beside nothing.
pub(crate) type AskCertificates<'ask> =
    &'ask dyn Fn(&CheckedFunction, Vec<Question>) -> BTreeMap<CheckedLoopId, Answer>;

/// One run of overlapped statements, each member by its statement's node, or
/// one pair no run holds.
#[derive(Clone)]
pub(super) struct OverlappedRun {
    pub(super) members: Vec<NodePath>,
    /// Whether a call of a member before the last tells what it ensures.
    pub(super) ensures: bool,
    pub(super) pair: bool,
}

impl OverlappedRun {
    fn holds<'node>(&self, mut members: impl Iterator<Item = &'node NodePath>) -> bool {
        members.all(|member| self.members.contains(member))
    }
}

/// A certificate that needs, or may need, what a layer inside establishes.
#[derive(Clone)]
pub(super) struct Needed {
    pub(super) certificate: NodePath,
    /// Whether a judgment showed that it does.
    pub(super) judged: bool,
}

/// One certified loop that keeps its permission.
struct Certified {
    id: CheckedLoopId,
    node: NodePath,
    /// Its `apart` clause.
    certificate: NodePath,
    /// The loops inside whose iterations overlap beside it.
    held: Vec<WithheldLoop>,
    /// The runs it was last asked about.
    asked: Vec<OverlappedRun>,
    judgments: usize,
    /// It is asked nothing more: inside it, a statement overlaps an earlier
    /// one whose call tells what it ensures only where a run in `asked` holds
    /// both.
    closed: bool,
}

pub(super) struct Layers<'check> {
    function: &'check CheckedFunction,
    ask: AskCertificates<'check>,
    certified: Vec<Certified>,
    /// Each statement that may not overlap one before it, with the
    /// certificate that needs what those establish.
    begins: BTreeMap<NodePath, Needed>,
}

impl<'check> Layers<'check> {
    /// Takes the permission of each loop a certificate around it does not
    /// hold beside.
    pub(super) fn settle_loops(
        function: &'check CheckedFunction,
        ask: AskCertificates<'check>,
        loops: &mut [LoopPermission],
    ) -> Self {
        let mut layers = Self {
            function,
            ask,
            certified: Vec::new(),
            begins: BTreeMap::new(),
        };
        if function.range_facts.certified.is_empty() {
            return layers;
        }
        let carrying = loops_with_invariants(function);
        let withheld = |loops: &[LoopPermission], around: &NodePath| {
            loops
                .iter()
                .filter(|inner| inner.verdict.is_permitted() && encloses(around, &inner.statement))
                .filter_map(|inner| {
                    let id = carrying.get(&inner.statement)?;
                    Some(WithheldLoop {
                        id: *id,
                        node: inner.statement.clone(),
                    })
                })
                .collect::<Vec<_>>()
        };
        let certified = |loops: &[LoopPermission]| {
            function
                .range_facts
                .certified
                .iter()
                .filter(|certified| {
                    loops.iter().any(|judged| {
                        judged.verdict.is_permitted() && judged.statement == certified.node
                    })
                })
                .filter_map(|certified| {
                    let ranges = function.range_facts.loops.get(&certified.id)?;
                    Some(Certified {
                        id: certified.id,
                        node: certified.node.clone(),
                        certificate: ranges.apart.as_ref()?.node.clone(),
                        held: withheld(loops, &certified.node),
                        asked: Vec::new(),
                        judgments: JUDGMENTS,
                        closed: false,
                    })
                })
                .collect::<Vec<_>>()
        };
        let mut asked = certified(loops);
        // An outer loop's answer is read before those of the loops inside it.
        asked.sort_by(|left, right| left.node.components().cmp(right.node.components()));
        let questions = asked
            .iter()
            .filter(|outer| !outer.held.is_empty())
            .map(|outer| Question {
                certified: outer.id,
                held: Vec::new(),
                loops: outer.held.clone(),
                runs: Vec::new(),
                most: LOOP_JUDGMENTS,
            })
            .collect::<Vec<_>>();
        if questions.is_empty() {
            layers.certified = asked;
            return layers;
        }
        let answers = ask(function, questions);
        let mut left = BTreeMap::new();
        for outer in &asked {
            let permitted = loops
                .iter()
                .any(|judged| judged.verdict.is_permitted() && judged.statement == outer.node);
            // A certificate gives permission only to a loop that keeps it.
            if !permitted || outer.held.is_empty() {
                continue;
            }
            let answer = answers.get(&outer.id);
            left.insert(
                outer.id,
                JUDGMENTS - answer.map_or(0, |answer| answer.judged),
            );
            for layer in &outer.held {
                let judged_so = match answer {
                    Some(answer) => match answer.loops.get(&layer.id) {
                        Some(judged) => *judged,
                        None => continue,
                    },
                    None => false,
                };
                for judged in loops.iter_mut().filter(|judged| {
                    judged.statement == layer.node && judged.verdict.is_permitted()
                }) {
                    judged.deny(LoopDenial::SeparatesOuterIterations {
                        certificate: outer.certificate.clone(),
                        judged: judged_so,
                    });
                }
            }
        }
        layers.certified = certified(loops);
        for outer in &mut layers.certified {
            outer.judgments = left.get(&outer.id).copied().unwrap_or(JUDGMENTS);
        }
        layers
    }

    /// Asks each certified loop about the runs inside it that it has not
    /// answered for: whether some statement now begins a run of its own.
    pub(super) fn settle_runs(&mut self, runs: &[OverlappedRun]) -> bool {
        let mut changed = false;
        let mut questions = Vec::new();
        for outer in self.certified.iter_mut().filter(|outer| !outer.closed) {
            let inside = runs
                .iter()
                .filter(|run| run.ensures)
                .filter(|run| {
                    run.members
                        .first()
                        .is_some_and(|first| encloses(&outer.node, first))
                })
                .cloned()
                .collect::<Vec<_>>();
            let answered = inside.iter().all(|run| {
                outer
                    .asked
                    .iter()
                    .any(|asked| asked.holds(run.members.iter()))
            });
            if answered {
                continue;
            }
            if outer.judgments == 0 {
                outer.closed = true;
                changed = true;
                continue;
            }
            outer.asked = inside;
            questions.push(Question {
                certified: outer.id,
                held: outer.held.clone(),
                loops: Vec::new(),
                runs: outer.asked.iter().map(|run| run.members.clone()).collect(),
                most: outer.judgments,
            });
        }
        if questions.is_empty() {
            return changed;
        }
        let asked = questions
            .iter()
            .map(|question| question.certified)
            .collect::<BTreeSet<_>>();
        let answers = (self.ask)(self.function, questions);
        for outer in self
            .certified
            .iter_mut()
            .filter(|outer| asked.contains(&outer.id))
        {
            let Some(answer) = answers.get(&outer.id) else {
                outer.asked.clear();
                outer.closed = true;
                changed = true;
                continue;
            };
            outer.judgments = outer.judgments.saturating_sub(answer.judged);
            for (member, judged) in &answer.members {
                changed = true;
                self.begins.entry(member.clone()).or_insert_with(|| Needed {
                    certificate: outer.certificate.clone(),
                    judged: *judged,
                });
            }
        }
        changed
    }

    /// The certificate for which `statement` may not overlap `earlier`, the
    /// statements before it in a run or the one before it, given whether a
    /// call of one of them `ensures` something.
    pub(super) fn begins(
        &self,
        earlier: &[CheckedStatement],
        statement: &NodePath,
        ensures: impl FnOnce() -> bool,
    ) -> Option<Needed> {
        if let Some(needed) = self.begins.get(statement) {
            return Some(needed.clone());
        }
        let closed = self
            .closed_around(statement)
            .find(|outer| !outer.answered(earlier, statement))?;
        ensures().then(|| Needed {
            certificate: closed.certificate.clone(),
            judged: false,
        })
    }

    /// Whether `statement` begins a run although it may overlap the statement
    /// before it: a certificate that is asked nothing more answered for the run
    /// it began, and not for that run with `earlier` before it.
    pub(super) fn keeps_run(&self, earlier: &[CheckedStatement], statement: &NodePath) -> bool {
        self.closed_around(statement).any(|outer| {
            !outer.answered(earlier, statement)
                && outer
                    .asked
                    .iter()
                    .any(|run| !run.pair && run.members.first() == Some(statement))
        })
    }

    fn closed_around(&self, statement: &NodePath) -> impl Iterator<Item = &Certified> {
        self.certified
            .iter()
            .filter(move |outer| outer.closed && encloses(&outer.node, statement))
    }
}

impl Certified {
    /// Whether a run it was asked about holds `earlier` and `statement`.
    fn answered(&self, earlier: &[CheckedStatement], statement: &NodePath) -> bool {
        self.asked.iter().any(|run| {
            run.holds(
                earlier
                    .iter()
                    .map(CheckedStatement::statement_path)
                    .chain([statement]),
            )
        })
    }
}

/// Each counted loop with a header invariant, by its node.
fn loops_with_invariants(function: &CheckedFunction) -> BTreeMap<NodePath, CheckedLoopId> {
    let mut found = BTreeMap::new();
    let mut blocks = vec![function.body.as_deref().unwrap_or_default()];
    while let Some(block) = blocks.pop() {
        for statement in block {
            if let CheckedStatement::CountedRange {
                id,
                node_path,
                invariants,
                ..
            } = statement
            {
                let ranges = function.range_facts.loops.get(id);
                if !invariants.is_empty()
                    || ranges.is_some_and(|ranges| !ranges.invariants.is_empty())
                {
                    found.insert(node_path.clone(), *id);
                }
            }
            push_nested_blocks(statement, &mut blocks);
        }
    }
    found
}
