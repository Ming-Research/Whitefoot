//! What lowering asks of the layers that may be overlapped, beside that they
//! may: which writes of a loop accumulate a cell two iterations may both
//! access, so that a split gives each its own [PAR-4], and which references it
//! forms to entries of a map two iterations may both use; and which storage one
//! statement of a run releases that another borrows, so that a group ends
//! between them (`overlap::storage`). And which reads an overlapped execution
//! inside a layer adds to it (`early`) another member may write, so that one
//! of the two is given up.
//!
//! An answer is a disjointness the overlapped execution rests on, as the
//! permission is, so it is derived for the layers that stay permitted, all of
//! them together: each outermost one is walked once more, with the members of
//! every layer inside it judged alone too. An answer noted where a layer was
//! permitted could rest on what a layer inside it, permitted later, takes
//! away. An outermost crossing pair is walked without the runs its statements
//! are in, in place of which it is overlapped, so a layer inside both is asked
//! of twice, and what either walk leaves meeting meets.
//!
//! No answer changes a verdict. What is not derived, or not reached, is a
//! shared cell or a conflict.

use std::cell::{Cell as Counter, OnceCell, RefCell};

use super::super::super::state::sides::Side;
use super::super::super::state::{Point, State, StateFailure};
use super::super::accumulate::Summaries;
use super::super::alone::{Cut, Judged, Layer, Loop, Pause, Start, Walked, copied};
use super::super::members::Tree;
use super::super::{Permissions, apart, judge};
use super::early::Listed;
use super::{Kind, Layers};
use crate::NodePath;
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrRegionId, IrStep};
use crate::semantic::overlap::storage::{
    CallStorageConflict, CallStorageEffects, CallStoragePair, CalleeBoundary, End, EndKind,
    EndsApart, PairSide, StoragePlace, statement_storage, storage_pairs,
};
use crate::semantic::overlap::{AddedConflict, AddedPair, AddedRead, SharedWrite, Site};
use crate::semantic::places::PlaceMap;

/// What is asked of one permitted layer.
struct Question<'l> {
    cut: &'l Cut,
    of: Asked,
    /// Whether a walk of it answered.
    answered: bool,
}

enum Asked {
    /// Which cells of a loop, of this number among the function's, are
    /// shared: the writes found so far; and the references formed to entries
    /// of a map its iterations share.
    Cells {
        number: usize,
        shared: Vec<SharedWrite>,
        entered: Vec<NodePath>,
        early: Vec<Listed>,
        added: Vec<AddedConflict>,
    },
    /// Which ends of the storage of a run's statements meet: the first
    /// conflict found so far of each pair of them.
    Ends {
        members: Vec<IrRegionId>,
        described: Described,
        pairs: Vec<CallStoragePair>,
        early: Vec<Beside>,
        added: Vec<AddedPair>,
    },
}

/// The reads the calls of one of two statements of a run add to it.
struct Beside {
    /// The two, the first before the second, and the one that reads.
    statements: [IrRegionId; 2],
    reader: IrRegionId,
    nodes: [NodePath; 2],
    early: Vec<Listed>,
}

impl Beside {
    fn pair(&self, conflict: AddedConflict) -> AddedPair {
        let [first, second] = self.nodes.clone();
        AddedPair {
            first,
            second,
            conflict,
        }
    }
}

/// Every one of `early`, where nothing says it is apart from a write.
fn unanswered(early: &[Listed]) -> Vec<AddedConflict> {
    let mut reads: Vec<&AddedRead> = Vec::new();
    for listed in early {
        if !reads.contains(&&listed.read) {
            reads.push(&listed.read);
        }
    }
    reads
        .into_iter()
        .map(|read| AddedConflict {
            read: read.clone(),
            write: None,
        })
        .collect()
}

/// The statements of a run, each with what it borrows and releases.
struct Described {
    sites: Vec<Site>,
    storage: Vec<CallStorageEffects>,
}

impl Described {
    /// The boundaries between them where `answers` says which ends of the two
    /// at these positions are apart.
    fn pairs<A: EndsApart>(&self, answers: impl Fn(usize, usize) -> A) -> Vec<CallStoragePair> {
        storage_pairs(&self.sites, |first, second| {
            self.storage[first].conflict(&answers(first, second), &self.storage[second])
        })
    }
}

/// One answer for every two ends, noting whether it was asked for one.
struct Always<'a> {
    apart: bool,
    asked: &'a Counter<bool>,
}

impl EndsApart for Always<'_> {
    fn apart(&self, _: PairSide, _: &StoragePlace, _: &StoragePlace) -> bool {
        self.asked.set(true);
        self.apart
    }
}

/// The answers of a state a run was judged in, for two of its statements.
struct InState<'v, 's, 'f> {
    tree: &'v Tree<'f>,
    state: &'v RefCell<&'s mut State<'f>>,
    /// The two, the first before the second.
    statements: [IrRegionId; 2],
    /// How many ends the state names no place for.
    unplaced: &'v Counter<usize>,
    failure: &'v RefCell<Option<StateFailure>>,
}

impl EndsApart for InState<'_, '_, '_> {
    fn apart(&self, releasing: PairSide, released: &StoragePlace, borrowed: &StoragePlace) -> bool {
        let ends = match releasing {
            PairSide::First => [released, borrowed],
            PairSide::Second => [borrowed, released],
        };
        self.disjoint(ends.map(|place| &place.end))
            .unwrap_or_else(|failure| {
                self.failure.borrow_mut().get_or_insert(failure);
                false
            })
    }
}

impl InState<'_, '_, '_> {
    /// Whether the ends, one of each statement, are apart.
    fn disjoint(&self, ends: [&End; 2]) -> Result<bool, StateFailure> {
        let mut state = self.state.borrow_mut();
        let state = &mut **state;
        let [first, second] = self.statements;
        let (one, other) = (
            places(self.tree, state, first, ends[0])?,
            places(self.tree, state, second, ends[1])?,
        );
        let (Some(one), Some(other)) = (one, other) else {
            self.unplaced.set(self.unplaced.get() + 1);
            return Ok(false);
        };
        for left in &one {
            for right in &other {
                if !judge::disjoint(self.tree, state, (first, second), (left, right))? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
}

/// The places `end` of `statement` names, each at the instruction it is an end
/// of; none where the statement has no such instruction or one names a place
/// that is not known.
fn places(
    tree: &Tree<'_>,
    state: &mut State<'_>,
    statement: IrRegionId,
    end: &End,
) -> Result<Option<Vec<(Point, Side)>>, StateFailure> {
    let form = state.form();
    let mut found = Vec::new();
    for at in tree.statement(statement).iter().copied() {
        let IrInstruction::Analysis(instruction) =
            &form.blocks[at.block.index()].instructions[at.index]
        else {
            continue;
        };
        if tree.origin(at) != end.node {
            continue;
        }
        let side = match (end.kind, instruction) {
            (EndKind::Argument(position), IrAnalysisInstruction::Call { call, .. }) => {
                match call.arguments.get(position) {
                    Some(argument) if argument.reference.is_some() => {
                        state.argument_side(call, position, &[], at)?
                    }
                    Some(argument) => state.value_side(argument.value, false)?,
                    None => None,
                }
            }
            (EndKind::Formation, IrAnalysisInstruction::Borrow { place, .. })
            | (EndKind::Displaced, IrAnalysisInstruction::Write { place, .. }) => {
                state.place_side(*place, at)?
            }
            (EndKind::OwnerSlot(loaded), IrAnalysisInstruction::Borrow { place, .. }) => {
                let steps = form.analysis.places[place.index()].steps.iter().enumerate();
                let slot = steps
                    .filter(|(_, step)| **step == IrStep::Deref)
                    .nth(loaded);
                match slot {
                    Some((keep, _)) => state.above_side(*place, at, keep)?,
                    None => None,
                }
            }
            (EndKind::EnteredMap, IrAnalysisInstruction::Borrow { place, .. }) => {
                let steps = &form.analysis.places[place.index()].steps;
                match steps
                    .iter()
                    .rposition(|step| matches!(step, IrStep::Index { .. }))
                {
                    Some(keep) => state.above_side(*place, at, keep)?,
                    None => None,
                }
            }
            (EndKind::MovedOwner, IrAnalysisInstruction::Take { place, .. }) => {
                state.above_side(*place, at, 0)?
            }
            _ => continue,
        };
        match side {
            Some(side) => found.push((at, side)),
            None => return Ok(None),
        }
    }
    Ok((!found.is_empty()).then_some(found))
}

impl<'f> Layers<'_, 'f> {
    /// Gives `permissions` the answers for the layers that stay permitted.
    /// `rows` are the callees' boundaries, by function id.
    pub(super) fn answer(
        &self,
        rows: &[CalleeBoundary],
        summaries: &mut Summaries<'_, '_>,
        permissions: &mut Permissions,
    ) {
        let layers = self.granted.iter().chain(&self.crossed).collect::<Vec<_>>();
        let places = OnceCell::new();
        let mut questions = layers
            .iter()
            .filter_map(|cut| self.question(cut, (&places, rows), permissions))
            .collect::<Vec<_>>();
        let mut unplaced = 0;
        if self
            .ask(&layers, &mut questions, &mut unplaced, summaries)
            .is_err()
        {
            for question in &mut questions {
                question.answered = false;
            }
        }
        permissions.unplaced = unplaced;
        for question in questions {
            match question.of {
                Asked::Cells {
                    number,
                    shared,
                    entered,
                    added,
                    ..
                } if question.answered => {
                    permissions.loops[number].shared = shared;
                    permissions.loops[number].entered = entered;
                    permissions.loops[number].added = added;
                }
                Asked::Ends { pairs, added, .. } if question.answered => {
                    permissions.storage.extend(pairs);
                    permissions.added.extend(added);
                }
                Asked::Ends {
                    described, early, ..
                } => {
                    for beside in &early {
                        permissions.added.extend(
                            unanswered(&beside.early)
                                .into_iter()
                                .map(|conflict| beside.pair(conflict)),
                        );
                    }
                    let asked = Counter::new(false);
                    permissions.storage.extend(described.pairs(|_, _| Always {
                        apart: false,
                        asked: &asked,
                    }));
                }
                // Every accumulating write is shared where nothing says
                // otherwise.
                Asked::Cells { number, early, .. } => {
                    permissions.loops[number].added = unanswered(&early);
                }
            }
        }
        let nodes = |pair: &CallStoragePair| {
            (
                pair.first.components.clone(),
                pair.second.components.clone(),
            )
        };
        permissions.storage.sort_by_key(nodes);
        permissions.added.sort_by_key(|pair| {
            (
                pair.first.components.clone(),
                pair.second.components.clone(),
            )
        });
    }

    /// What is to be asked of the layer `cut`; none where nothing is, a run
    /// with no two ends and no added read to compare having its boundaries
    /// given to `permissions` here.
    fn question<'l>(
        &self,
        cut: &'l Cut,
        (places, rows): (&OnceCell<PlaceMap>, &[CalleeBoundary]),
        permissions: &mut Permissions,
    ) -> Option<Question<'l>> {
        let of = match &cut.layer {
            Layer::Loop(counted) => {
                let number = self.items.iter().find_map(|item| match item.kind {
                    Kind::Loop(region, _) if region == counted.region => Some(item.number),
                    _ => None,
                })?;
                let early = self.listed_in_loop(counted.region, permissions);
                if permissions.loops[number].cells.is_empty()
                    && permissions.loops[number].entered.is_empty()
                    && early.is_empty()
                {
                    return None;
                }
                Asked::Cells {
                    number,
                    shared: Vec::new(),
                    entered: Vec::new(),
                    early,
                    added: Vec::new(),
                }
            }
            Layer::Run(members) => {
                let places =
                    places.get_or_init(|| PlaceMap::for_function(self.alone.read.function));
                let statements = members
                    .iter()
                    .map(|member| self.alone.tree.checked(*member))
                    .collect::<Option<Vec<_>>>()?;
                let described = Described {
                    sites: statements
                        .iter()
                        .map(|statement| Site::of(statement, rows))
                        .collect(),
                    storage: statements
                        .iter()
                        .map(|statement| statement_storage(places, rows, statement))
                        .collect(),
                };
                let asked = Counter::new(false);
                let pairs = described.pairs(|_, _| Always {
                    apart: true,
                    asked: &asked,
                });
                let early = self.listed_beside(members, &described.sites);
                if !asked.get() && early.is_empty() {
                    permissions.storage.extend(pairs);
                    return None;
                }
                Asked::Ends {
                    members: members.clone(),
                    described,
                    pairs: Vec::new(),
                    early,
                    added: Vec::new(),
                }
            }
        };
        Some(Question {
            cut,
            of,
            answered: false,
        })
    }

    /// The reads the calls in each two of the statements `members`, the first
    /// of them a call, add to them.
    fn listed_beside(&self, members: &[IrRegionId], sites: &[Site]) -> Vec<Beside> {
        let tree = self.alone.tree;
        let mut beside = Vec::new();
        for (index, first) in sites.iter().enumerate() {
            if first.call.is_none() {
                continue;
            }
            for (later, second) in sites.iter().enumerate().skip(index + 1) {
                for reader in [members[index], members[later]] {
                    let early = self.listed_calls(tree.statement(reader));
                    if !early.is_empty() {
                        beside.push(Beside {
                            statements: [members[index], members[later]],
                            reader,
                            nodes: [first.statement.clone(), second.statement.clone()],
                            early,
                        });
                    }
                }
            }
        }
        beside
    }

    /// Answers `questions` over one walk of each outermost of `layers` that
    /// has one inside it or is asked of itself.
    fn ask(
        &self,
        layers: &[&Cut],
        questions: &mut [Question<'_>],
        unplaced: &mut usize,
        summaries: &mut Summaries<'_, '_>,
    ) -> Result<(), StateFailure> {
        let alone = self.alone;
        let outermost = layers
            .iter()
            .copied()
            .filter(|cut| {
                !layers
                    .iter()
                    .any(|outer| self.cut_inside(&outer.layer, cut))
            })
            .collect::<Vec<_>>();
        let of =
            |outer: &Cut, cut: &Cut| cut.layer == outer.layer || self.cut_inside(&outer.layer, cut);
        let pauses = outermost
            .iter()
            .enumerate()
            .filter(|(_, outer)| questions.iter().any(|question| of(outer, question.cut)))
            .filter_map(|(item, outer)| {
                Some(Pause {
                    at: alone.tree.begins(outer.layer.statements()[0])?,
                    item,
                })
            })
            .collect::<Vec<_>>();
        if pauses.is_empty() {
            return Ok(());
        }
        let function = alone.fresh()?;
        let whole = Walked {
            start: &function,
            around: &[],
            cuts: &[],
            withheld: &[],
        };
        alone.sweep(whole, None, &pauses, &mut |state, unformed, item| {
            let outer = outermost[item];
            let start = Start {
                state: copied(state),
                unformed: unformed.to_vec(),
            };
            let mut cuts = layers
                .iter()
                .copied()
                .filter(|cut| of(outer, cut))
                .collect::<Vec<_>>();
            // Each after those around it.
            cuts.sort_by_key(|cut| {
                (
                    cut.layer.statements()[0].0,
                    matches!(cut.layer, Layer::Loop(_)),
                )
            });
            let walked = Walked {
                start: &start,
                around: &[],
                cuts: &cuts,
                withheld: &[],
            };
            alone.view(walked, outer.layer.statements(), |judged| {
                for question in questions
                    .iter_mut()
                    .filter(|question| of(outer, question.cut))
                {
                    self.answer_in(judged, question, unplaced, summaries)?;
                }
                Ok(())
            })?;
            Ok(())
        })
    }

    /// Answers `question` in the state `judged`, beside what another walk
    /// answered.
    fn answer_in(
        &self,
        judged: &mut Judged<'_, '_, 'f>,
        question: &mut Question<'_>,
        unplaced: &mut usize,
        summaries: &mut Summaries<'_, '_>,
    ) -> Result<(), StateFailure> {
        match (&mut question.of, &question.cut.layer) {
            (
                Asked::Cells {
                    shared,
                    entered,
                    early,
                    added,
                    ..
                },
                Layer::Loop(counted),
            ) => {
                let early = early
                    .iter()
                    .map(|listed| listed.early(judged.state))
                    .collect::<Result<Vec<_>, _>>()?
                    .into_iter()
                    .flatten()
                    .collect::<Vec<_>>();
                let answered = self.cells(judged, *counted, &early, summaries)?;
                for write in answered.shared {
                    if !shared.contains(&write) {
                        shared.push(write);
                    }
                }
                for conflict in answered.added {
                    if !added.iter().any(|known| known.read == conflict.read) {
                        added.push(conflict);
                    }
                }
                let tree = self.alone.tree;
                let formed = if counted.certified {
                    judge::formed(tree, judged.state, counted.region)
                } else {
                    judge::entered(tree, judged.state, counted.region)?
                };
                for node in formed {
                    if !entered.contains(&node) {
                        entered.push(node);
                    }
                }
            }
            (
                Asked::Ends {
                    members,
                    described,
                    pairs,
                    early,
                    added,
                },
                _,
            ) => {
                for beside in early.iter() {
                    let [first, second] = beside.statements;
                    let reads = beside
                        .early
                        .iter()
                        .map(|listed| listed.early(judged.state))
                        .collect::<Result<Vec<_>, _>>()?
                        .into_iter()
                        .flatten()
                        .collect::<Vec<_>>();
                    for conflict in judge::early_beside(
                        self.alone.tree,
                        judged.state,
                        (first, second),
                        beside.reader,
                        &reads,
                    )? {
                        let pair = beside.pair(conflict);
                        if !added.iter().any(|known| {
                            known.first == pair.first
                                && known.second == pair.second
                                && known.conflict.read == pair.conflict.read
                        }) {
                            added.push(pair);
                        }
                    }
                }
                let (missing, failure) = (Counter::new(0), RefCell::new(None));
                let state = RefCell::new(&mut *judged.state);
                let found = described.pairs(|first, second| InState {
                    tree: self.alone.tree,
                    state: &state,
                    statements: [members[first], members[second]],
                    unplaced: &missing,
                    failure: &failure,
                });
                if let Some(failure) = failure.into_inner() {
                    return Err(failure);
                }
                *unplaced += missing.get();
                if question.answered {
                    for (pair, again) in pairs.iter_mut().zip(found) {
                        let earlier: Option<CallStorageConflict> = pair.conflict.take();
                        pair.conflict = earlier.or(again.conflict);
                    }
                } else {
                    *pairs = found;
                }
            }
            (Asked::Cells { .. }, Layer::Run(_)) => {
                return Err(StateFailure("a run accumulates no cell".to_owned()));
            }
        }
        question.answered = true;
        Ok(())
    }

    /// The writes of the loop `counted` that accumulate a shared cell, and the
    /// reads of `early` that another iteration may write.
    fn cells(
        &self,
        judged: &mut Judged<'_, '_, 'f>,
        Loop {
            id,
            region,
            certified,
        }: Loop,
        early: &[judge::Early],
        summaries: &mut Summaries<'_, '_>,
    ) -> Result<apart::Answered, StateFailure> {
        let alone = self.alone;
        if !certified {
            return Ok(apart::Answered {
                shared: judge::shared(alone.tree, judged.state, region, summaries)?,
                added: if early.is_empty() {
                    Vec::new()
                } else {
                    judge::early(alone.tree, judged.state, region, early, summaries)?
                },
            });
        }
        apart::shared(alone.read, alone.tree, (region, id), judged, early)?.ok_or_else(|| {
            StateFailure(
                "the certificate a permission rests on does not hold with every layer cut"
                    .to_owned(),
            )
        })
    }
}
