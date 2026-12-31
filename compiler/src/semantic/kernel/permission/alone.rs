//! What members of overlapped execution establish themselves [PAR-1, PAR-2]:
//! the state members are judged alone in, and whether what a permission rests
//! on is derived there.
//!
//! In order a loop's header invariants hold at an iteration because the
//! iterations before it completed, and a statement reads what the statement
//! before it established; overlapped, they may not have. A [`Layer`] is
//! members that may be overlapped: the iterations of a counted loop, or a run
//! of adjacent statements. A [`Cut`] of a state judges the members of a layer
//! alone: no header invariant of the loop is a fact of its body, a statement
//! of the run after the first begins with the facts from before the first,
//! and every fact that rests on an obligation of such a member holds only
//! where that obligation is derived without them too. After a layer has
//! ended its members have all completed, so there the loop's invariants hold
//! again, as far as the members around it derive them themselves, and so does
//! what each statement of the run ended with.
//!
//! A member is walked from the state before its layer, copied where the walk
//! of what is around it stands there, so nothing a member before establishes
//! was ever a fact of the copy, nor chose a value in it.
//!
//! The values a statement of a run writes are not those the next one has
//! either: an obligation may read a place without an access, a length to
//! bound a subscript or what a callee requires, so no conflict refuses it.
//! Where the walk ends with a layer's members each begins with the values from
//! before the first. Where it goes on after them, for a separation a layer
//! around them rests on, what follows reads what each of them wrote, so there
//! they have the values they have in order; their obligations were judged
//! without, and a member whose obligations and accesses need no other member
//! computes the same overlapped as in order.
//!
//! What a copy holds is what the walk of the whole function in order does, or
//! less, or the same of the values from before a layer. So where that walk
//! found the facts not contradictory no walk of a member asks again, however
//! many layers are around it: not to ask leaves a state weaker and never
//! wrong. A function where few statements are inside several members is not
//! walked for that first: each walk of a member then asks itself.
//!
//! An obligation of a member that cannot be judged is not proved, so its
//! layer has no permission.

use std::cell::OnceCell;
use std::collections::HashSet;
use std::rc::Rc;
use std::sync::Arc;

use super::super::derive::{Outcome, Shortcuts};
use super::super::sources::derivation::One;
use super::super::sources::obligations::{self, OwnKind, RecordKind};
use super::super::sources::own::{Own, OwnSlot};
use super::super::sources::{self, Context, Gap, Slot, Unsupported, Vacuity, Walk};
use super::super::state::{Contradicted, Point, State, StateFailure};
use super::members::{Extent, Tree};
use super::{Read, Resting};
use crate::NodePath;
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrProof, IrRegionId};
use crate::semantic::RelationPlace;
use crate::semantic::model::CheckedLoopId;
use crate::semantic::obligations::ObligationRecord;

/// A counted loop of the function.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Loop {
    pub(super) id: CheckedLoopId,
    pub(super) region: IrRegionId,
    /// Whether its separation certificate holds, which its permission then
    /// rests on [PAR-3].
    pub(super) certified: bool,
}

/// Members that may be overlapped.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Layer {
    /// The iterations of a counted loop [PAR-2].
    Loop(Loop),
    /// Adjacent statements, two or more [PAR-1].
    Run(Vec<IrRegionId>),
}

impl Layer {
    /// The statements the layer is of.
    pub(super) fn statements(&self) -> &[IrRegionId] {
        match self {
            Self::Loop(counted) => std::slice::from_ref(&counted.region),
            Self::Run(members) => members,
        }
    }
}

/// A layer whose members are judged alone.
#[derive(Clone, Debug)]
pub(super) struct Cut {
    pub(super) layer: Layer,
    /// The header invariants of its loop that hold once the loop has ended:
    /// those the members around it derive themselves.
    pub(super) kept_after: Vec<NodePath>,
}

/// The state before some members, as the walk of what is before them left it.
#[derive(Clone)]
pub(super) struct Start<'f> {
    pub(super) state: State<'f>,
    /// Each fact a source could not form before them, with why.
    pub(super) unformed: Vec<Gap>,
}

/// What a state is walked with.
#[derive(Clone, Copy)]
pub(super) struct Walked<'a, 'f> {
    pub(super) start: &'a Start<'f>,
    /// The cuts `start` has already, from the outside in.
    pub(super) around: &'a [&'a Cut],
    /// The further cuts, each after those around it.
    pub(super) cuts: &'a [&'a Cut],
    /// The invariants of loops inside the members of `around` known not to be
    /// derived by them.
    pub(super) withheld: &'a [NodePath],
}

/// The state once some members were walked alone, and what the walk answered.
pub(super) struct Judged<'v, 'c, 'f> {
    pub(super) state: &'v mut State<'f>,
    pub(super) walk: &'v Walk<'c>,
    /// The invariants of loops inside them that the members do not derive
    /// themselves, by the node each is written at: no facts of the state.
    pub(super) withheld: &'v [NodePath],
    /// Each fact a source could not form, with why.
    pub(super) unformed: &'v [Gap],
}

/// A point the walk stops before, with what is asked there.
#[derive(Clone, Copy, Debug)]
pub(super) struct Pause {
    pub(super) at: Point,
    pub(super) item: usize,
}

/// One function whose members are judged alone.
#[derive(Clone, Copy)]
pub(super) struct Alone<'a, 'f> {
    pub(super) read: Read<'f>,
    pub(super) tree: &'a Tree<'f>,
    pub(super) found: &'a Found,
}

/// What the walks of one function's members share, each found once.
#[derive(Default)]
pub(super) struct Found {
    /// Where the walk of the whole function in order found the facts
    /// contradictory, where it was walked for that.
    pub(super) contradicted: OnceCell<Rc<Contradicted>>,
    /// The checker's own records of the function.
    own: OnceCell<Arc<Own>>,
}

impl<'f> Alone<'_, 'f> {
    /// A state no walk went over.
    pub(super) fn fresh(&self) -> Result<Start<'f>, StateFailure> {
        let mut state = self.read.state()?;
        if let Some(known) = self.found.contradicted.get() {
            state.contradictory_only_in(Rc::clone(known));
        }
        Ok(Start {
            state,
            unformed: Vec::new(),
        })
    }

    /// The checker's own records of the function.
    fn own(&self, state: &State<'_>) -> Result<Arc<Own>, StateFailure> {
        if let Some(own) = self.found.own.get() {
            return Ok(Arc::clone(own));
        }
        let own = Own::of(state, &self.context_of(sources::Alone::default()))?;
        Ok(Arc::clone(self.found.own.get_or_init(|| own)))
    }

    /// Walks the whole function in order, for where its facts are
    /// contradictory.
    pub(super) fn in_order(&self) -> Result<Contradicted, StateFailure> {
        let mut state = self.read.state()?;
        let context = self.context_of(sources::Alone {
            own: self.own(&state)?,
            ..sources::Alone::default()
        });
        if let Some(extent) = self.tree.whole(&state) {
            let mut walk = Walk::partial(&mut state, &context);
            go_over(
                &mut walk,
                &mut state,
                &mut One::new(Shortcuts::On),
                (&extent, &[]),
                &mut |_, _, _| Ok(()),
            )?;
        }
        Ok(state.contradicted())
    }

    /// What the walk of `walked` reads.
    fn context(
        &self,
        state: &State<'_>,
        walked: &Walked<'_, 'f>,
        withheld: &[NodePath],
    ) -> Result<Context<'f>, StateFailure> {
        let mut alone = sources::Alone {
            withheld: withheld.to_vec(),
            own: self.own(state)?,
            ..sources::Alone::default()
        };
        for cut in walked.around.iter().chain(walked.cuts) {
            match &cut.layer {
                Layer::Loop(counted) => alone.headers.extend(state.counted_header(counted.region)?),
                Layer::Run(members) => alone.later.extend(&members[1..]),
            }
            alone.kept_after.extend(cut.kept_after.iter().cloned());
        }
        Ok(self.context_of(alone))
    }

    fn context_of(&self, alone: sources::Alone) -> Context<'f> {
        Context {
            function: self.read.function,
            contracts: self.read.contracts,
            names: self.read.names,
            taken: None,
            vacuity: Vacuity::Unasked,
            alone: Some(alone),
        }
    }

    /// Gives `state` the facts the members of `cut` begin and end with, and
    /// the values they begin with where `over`, the statements to be walked,
    /// are those members and no more.
    fn cut(
        &self,
        state: &mut State<'f>,
        cut: &Cut,
        over: Option<&[IrRegionId]>,
    ) -> Result<(), StateFailure> {
        let Layer::Run(members) = &cut.layer else {
            return Ok(());
        };
        let begins = |member: &IrRegionId| {
            self.tree.begins(*member).ok_or_else(|| {
                StateFailure(format!(
                    "the statement of region {} has nothing to walk",
                    member.0
                ))
            })
        };
        let start = begins(&members[0])?;
        let mut bridges = Vec::new();
        for member in &members[1..] {
            let at = begins(member)?;
            bridges.push((at.block, state.withhold(start, at)));
            if over == Some(members.as_slice())
                && let Some(extent) = self.tree.extent(state, &[*member])
            {
                state.resume(start, at, &extent.blocks());
            }
        }
        if let Some(after) = self
            .tree
            .extent(state, members)
            .and_then(|extent| extent.after)
        {
            state.rejoin(&bridges, after);
        }
        Ok(())
    }

    /// Walks the statements of `over` from `walked` and hands the state to
    /// `judge`; with what it gives, the invariants withheld.
    ///
    /// An invariant of a loop inside the members that they do not derive
    /// themselves is no fact, and what was derived with it is judged again,
    /// until each one kept is derived with those kept: at most one more walk
    /// for each such invariant. One withheld is not judged again, so why one
    /// could not be judged is kept from every walk.
    pub(super) fn view<R>(
        &self,
        walked: Walked<'_, 'f>,
        over: &[IrRegionId],
        judge: impl FnOnce(&mut Judged<'_, '_, 'f>) -> Result<R, StateFailure>,
    ) -> Result<(R, Vec<NodePath>), StateFailure> {
        let (mut withheld, mut unformed) =
            (walked.withheld.to_vec(), walked.start.unformed.clone());
        loop {
            let mut state = copied(&walked.start.state);
            for cut in walked.cuts {
                self.cut(&mut state, cut, Some(over))?;
            }
            let Some(extent) = self.tree.extent(&state, over) else {
                return Err(StateFailure(
                    "members with nothing to walk are judged alone".to_owned(),
                ));
            };
            state.form_within(extent.blocks());
            let context = self.context(&state, &walked, &withheld)?;
            let mut walk = Walk::partial(&mut state, &context);
            let mut derivation = One::new(Shortcuts::On);
            go_over(
                &mut walk,
                &mut state,
                &mut derivation,
                (&extent, &[]),
                &mut |_, _, _| Ok(()),
            )?;
            unformed.append(&mut walk.sources.unformed);
            if !walk.sources.underived.is_empty() {
                withheld.append(&mut walk.sources.underived);
                continue;
            }
            let given = judge(&mut Judged {
                state: &mut state,
                walk: &walk,
                withheld: &withheld,
                unformed: &unformed,
            })?;
            return Ok((given, withheld));
        }
    }

    /// Walks the statements `over`, or the whole function with none, from
    /// `walked`, whose withheld invariants are all that its members do not
    /// derive, and hands each of `pauses` the state before it.
    pub(super) fn sweep(
        &self,
        walked: Walked<'_, 'f>,
        over: Option<&[IrRegionId]>,
        pauses: &[Pause],
        at: At<'_, 'f>,
    ) -> Result<(), StateFailure> {
        let mut state = copied(&walked.start.state);
        for cut in walked.cuts {
            self.cut(&mut state, cut, over)?;
        }
        let extent = match over {
            Some(over) => self.tree.extent(&state, over),
            None => self.tree.whole(&state),
        };
        let Some(extent) = extent else {
            return Ok(());
        };
        if over.is_some() {
            state.form_within(extent.blocks());
        }
        let context = self.context(&state, &walked, walked.withheld)?;
        let mut walk = Walk::partial(&mut state, &context);
        let mut derivation = One::new(Shortcuts::On);
        let before = &walked.start.unformed;
        go_over(
            &mut walk,
            &mut state,
            &mut derivation,
            (&extent, pauses),
            &mut |state, unformed, item| {
                let unformed = before.iter().chain(unformed).cloned().collect::<Vec<_>>();
                at(state, &unformed, item)
            },
        )
    }

    /// Statements walked one after another, each from the facts and values
    /// before the first, for as long as `judge` accepts one: how many were
    /// accepted.
    /// `judge` is asked of each once it was walked, with those before it.
    pub(super) fn run(
        &self,
        walked: Walked<'_, 'f>,
        statements: &[IrRegionId],
        judge: &mut dyn FnMut(&mut Judged<'_, '_, 'f>, usize) -> Result<bool, StateFailure>,
    ) -> Result<(usize, Vec<NodePath>), StateFailure> {
        let Some(start) = statements
            .first()
            .and_then(|first| self.tree.begins(*first))
        else {
            return Ok((0, walked.withheld.to_vec()));
        };
        let mut withheld = walked.withheld.to_vec();
        'again: loop {
            let mut state = copied(&walked.start.state);
            let mut context = self.context(&state, &walked, &withheld)?;
            if let Some(alone) = &mut context.alone {
                alone.later.extend(&statements[1..]);
            }
            let mut unformed = walked.start.unformed.clone();
            let mut walk = Walk::partial(&mut state, &context);
            let mut derivation = One::new(Shortcuts::On);
            let mut blocks = HashSet::new();
            for (position, statement) in statements.iter().enumerate() {
                let known = withheld.clone();
                let (Some(extent), Some(begins)) = (
                    self.tree.extent(&state, &[*statement]),
                    self.tree.begins(*statement),
                ) else {
                    return Ok((position, known));
                };
                if position > 0 {
                    state.withhold(start, begins);
                    state.resume(start, begins, &extent.blocks());
                }
                blocks.extend(extent.blocks());
                state.form_within(blocks.clone());
                go_over(
                    &mut walk,
                    &mut state,
                    &mut derivation,
                    (&extent, &[]),
                    &mut |_, _, _| Ok(()),
                )?;
                unformed.append(&mut walk.sources.unformed);
                if !walk.sources.underived.is_empty() {
                    withheld.append(&mut walk.sources.underived);
                    continue 'again;
                }
                if position == 0 {
                    continue;
                }
                let accepted = judge(
                    &mut Judged {
                        state: &mut state,
                        walk: &walk,
                        withheld: &withheld,
                        unformed: &unformed,
                    },
                    position,
                )?;
                if !accepted {
                    return Ok((position, known));
                }
            }
            return Ok((statements.len(), withheld));
        }
    }

    /// Whether `site` is written in one of `statements`.
    fn inside(&self, statements: &[IrRegionId], site: &NodePath) -> bool {
        statements
            .iter()
            .filter_map(|statement| self.tree.node(*statement))
            .any(|statement| site.components().starts_with(statement.components()))
    }

    /// The node each header invariant of the loop `id` of `region` is written
    /// at.
    pub(super) fn invariants(&self, region: IrRegionId, id: CheckedLoopId) -> Vec<NodePath> {
        let function = self.read.function;
        let Some(node) = self.tree.node(region) else {
            return Vec::new();
        };
        let recorded = function
            .obligations
            .iter()
            .filter(|record| {
                obligations::kind(function, record) == RecordKind::HeaderInvariant
                    && record.site.components().starts_with(node.components())
                    && !self.inside(self.tree.body(region), &record.site)
            })
            .map(|record| record.site.clone());
        let own = function
            .range_facts
            .loops
            .get(&id)
            .into_iter()
            .flat_map(|counted| counted.invariants.iter().cloned());
        recorded.chain(own).collect()
    }

    /// The first obligation of the member whose statements are `statements`
    /// that `judged` does not derive, its certificates and local invariants
    /// apart: each record's, each goal posed with no record, and each invariant of a loop inside it
    /// that was withheld; those at `settled` are judged elsewhere. A fact that
    /// a source could not form leaves the state weaker, so what is derived
    /// without it stands.
    pub(super) fn obligation(
        &self,
        judged: &mut Judged<'_, '_, 'f>,
        statements: &[IrRegionId],
        settled: &[NodePath],
    ) -> Result<Option<Resting>, StateFailure> {
        let function = self.read.function;
        let Some(extent) = self.tree.extent(judged.state, statements) else {
            return Ok(None);
        };
        let origins = statements
            .iter()
            .flat_map(|statement| self.tree.statement(*statement))
            .map(|point| (*point, self.tree.origin(*point)))
            .collect::<Vec<_>>();
        let reached = |site: &NodePath| {
            origins
                .iter()
                .any(|(_, origin)| origin.components().starts_with(site.components()))
        };
        let posed = origins
            .iter()
            .filter_map(|(point, _)| match self.instruction(*point) {
                Some(IrInstruction::Analysis(IrAnalysisInstruction::Proof(
                    IrProof::Obligation { record },
                ))) => usize::try_from(*record).ok(),
                _ => None,
            })
            .collect::<HashSet<_>>();
        let walk = judged.walk;
        for (number, record) in function.obligations.iter().enumerate() {
            if !self.inside(statements, &record.site) || settled.contains(&record.site) {
                continue;
            }
            let kind = obligations::kind(function, record);
            if of_local_invariant(kind) {
                continue;
            }
            if kind.separation() {
                if let Some(resting) = self.paths_apart(walk, &origins, record)? {
                    return Ok(Some(resting));
                }
                continue;
            }
            let stopped = walk.unanswered(number);
            let proved = match &walk.sources.answers[number] {
                Slot::One(answer) => answer.outcome == Outcome::Proved,
                Slot::Inputs(inputs) => {
                    stopped.is_none()
                        && inputs
                            .iter()
                            .all(|(_, answer)| answer.outcome == Outcome::Proved)
                }
                // The specification's exchange owes no invariant [REL-3, OP-11], and whether a test
                // is redundant is no obligation of the execution [OP-5].
                Slot::Unowed | Slot::Condition(_) => true,
                // One no path reaches is not owed.
                Slot::Unanswered => match stopped {
                    None => !posed.contains(&number),
                    Some(Unsupported::NoInstruction) => !reached(&record.site),
                    Some(_) => false,
                },
                Slot::Exits(_) => false,
            };
            if !proved {
                return Ok(Some(Resting::Obligation {
                    at: record.site.clone(),
                    what: record_name(kind).into(),
                }));
            }
        }
        for (record, slot) in walk.sources.own_slots() {
            let OwnSlot::Judged(own_goal) = slot else {
                continue;
            };
            // A local invariant's reads are of its proof.
            if own_goal.answer.outcome == Outcome::Proved || own_goal.kind == OwnKind::LocalReads {
                continue;
            }
            let inside = match &own_goal.owed {
                Some(owed) => self.inside(statements, &owed.site),
                None => extent.holds(own_goal.point),
            };
            if inside {
                // The clause of a callee or of a type is not of this
                // function, so the construct that owes it is named.
                let at = match &own_goal.owed {
                    Some(owed)
                        if !matches!(
                            own_goal.kind,
                            OwnKind::RangeRequirement
                                | OwnKind::SuppliedRequirement
                                | OwnKind::CarriedInvariant
                        ) =>
                    {
                        owed.clause.clone()
                    }
                    _ => record.site.clone(),
                };
                return Ok(Some(Resting::Obligation {
                    at,
                    what: own_name(own_goal.kind).into(),
                }));
            }
        }
        // One the walk went over and did not answer is not derived either. A
        // member that owes
        // what an atomic statement does is never judged alone.
        let unanswered = walk.sources.unanswered_own().find(|(record, _)| {
            extent.holds(record.key.point)
                && self.inside(statements, &record.site)
                && !settled.contains(&record.key.clause)
                && record.kind != OwnKind::LocalReads
                && record
                    .key
                    .carried
                    .as_ref()
                    .is_none_or(|(_, atomic)| atomic.is_none())
        });
        if let Some((record, _)) = unanswered {
            return Ok(Some(Resting::Obligation {
                at: record.site.clone(),
                what: own_name(record.kind).into(),
            }));
        }
        if let Some(site) = judged
            .withheld
            .iter()
            .find(|site| self.inside(statements, site))
        {
            return Ok(Some(Resting::Obligation {
                at: site.clone(),
                what: record_name(RecordKind::HeaderInvariant).into(),
            }));
        }
        let unjudged = walk
            .sources
            .unjudged
            .iter()
            .find(|(point, _)| extent.holds(*point));
        Ok(unjudged.map(|(_, why)| Resting::Unjudged(unjudged_for(why).into())))
    }

    fn instruction(&self, point: Point) -> Option<&'f IrInstruction> {
        self.read.form.blocks[point.block.index()]
            .instructions
            .get(point.index)
    }

    /// What the separation `record` asks rests on: none where no path of
    /// `origins` reaches its event, or where `walk`, which judges the member,
    /// proves it [EFF-5, REF-2, OP-11].
    fn paths_apart(
        &self,
        walk: &Walk<'_>,
        origins: &[(Point, NodePath)],
        record: &ObligationRecord,
    ) -> Result<Option<Resting>, StateFailure> {
        let Some(separation) = sources::separations::question(self.read.function, record) else {
            return Err(StateFailure(format!(
                "the separation at {:?} is not the function's",
                record.site
            )));
        };
        if !origins.iter().any(|(_, origin)| {
            origin
                .components()
                .starts_with(separation.site.components())
        }) || sources::separations::proved(walk, record)
        {
            return Ok(None);
        }
        Ok(Some(Resting::Paths {
            at: record.site.clone(),
            first: separation.left_spelling.clone(),
            second: separation.right_spelling.clone(),
        }))
    }
}

/// A copy of `state` for a walk of its own.
pub(super) fn copied<'f>(state: &State<'f>) -> State<'f> {
    #[cfg(test)]
    counted::add(0, state.value_count());
    let copy = state.clone();
    #[cfg(test)]
    state.count_copied_facts(&copy);
    copy
}

/// What a walk hands over where it stops: the state, each fact a source could
/// not form so far, and what is asked there.
type At<'w, 'f> = &'w mut dyn FnMut(&State<'f>, &[Gap], usize) -> Result<(), StateFailure>;

/// Walks the instructions of `extent`, stopping before each of `pauses`.
fn go_over<'f>(
    walk: &mut Walk<'_>,
    state: &mut State<'f>,
    derivation: &mut One,
    (extent, pauses): (&Extent, &[Pause]),
    at: At<'_, 'f>,
) -> Result<(), StateFailure> {
    for part in &extent.parts {
        if part.opens {
            walk.enter(state, derivation, part.block)?;
        }
        let mut here = pauses
            .iter()
            .filter(|pause| {
                pause.at.block.index() == part.block && pause.at.index <= part.indices.end
            })
            .collect::<Vec<_>>();
        here.sort_by_key(|pause| pause.at.index);
        let mut from = part.indices.start;
        for pause in here {
            if pause.at.index > from {
                walk.steps(state, derivation, part.block, from..pause.at.index)?;
                from = pause.at.index;
            }
            at(state, &walk.sources.unformed, pause.item)?;
        }
        walk.steps(state, derivation, part.block, from..part.indices.end)?;
        if part.closes {
            walk.leave(state, derivation, part.block)?;
        }
        #[cfg(test)]
        counted::add(part.indices.len(), 0);
    }
    Ok(())
}

/// Whether a record is a local invariant's or is of its proof: erased before
/// lowering, it guards no step of the member and is no obligation of it
/// [PAR-1]. The relation is a fact of the member only where the member derives
/// it alone (`invariant::local`).
const fn of_local_invariant(kind: RecordKind) -> bool {
    matches!(
        kind,
        RecordKind::LocalInvariant | RecordKind::RelationBounds(RelationPlace::LocalInvariant)
    )
}

/// What a record's obligation is, for the permission report.
const fn record_name(kind: RecordKind) -> &'static str {
    match kind {
        RecordKind::Bounds | RecordKind::RelationBounds(_) => "the bound of a subscript",
        RecordKind::IntegerDomain | RecordKind::ConversionDomain => "the domain of an operation",
        RecordKind::RangeFormation(_) | RecordKind::RangeEndpoints => "the bounds of a range",
        RecordKind::CallRequirement | RecordKind::CarriedRequirement => "a requirement of a call",
        RecordKind::Postcondition | RecordKind::CarriedPostcondition => "a postcondition",
        RecordKind::Construction | RecordKind::AtomicExit => "an invariant of a type",
        RecordKind::HeaderInvariant => "an invariant of an inner loop",
        RecordKind::LocalInvariant => "a local invariant",
        RecordKind::CallSeparation
        | RecordKind::ExchangeSeparation
        | RecordKind::ReferencePreservation => "a separation",
        RecordKind::Condition => "a condition",
    }
}

/// What the obligation of one of the checker's own records is.
const fn own_name(kind: OwnKind) -> &'static str {
    match kind {
        OwnKind::RequirementReads
        | OwnKind::PostconditionReads
        | OwnKind::HeaderReads
        | OwnKind::LocalReads => record_name(RecordKind::Bounds),
        OwnKind::IntegerDomain | OwnKind::ConversionDomain => {
            record_name(RecordKind::IntegerDomain)
        }
        OwnKind::CallRequirement | OwnKind::RangeRequirement | OwnKind::SuppliedRequirement => {
            record_name(RecordKind::CallRequirement)
        }
        OwnKind::CarriedInvariant => record_name(RecordKind::Construction),
        OwnKind::RangeEndpoints => record_name(RecordKind::RangeEndpoints),
        OwnKind::RangeHeaderInvariant => record_name(RecordKind::HeaderInvariant),
        OwnKind::RangePostcondition | OwnKind::SuppliedPostcondition => {
            record_name(RecordKind::Postcondition)
        }
    }
}

/// Why the walk gave a record no answer, as the report says it.
const fn unjudged_for(why: &Unsupported) -> &'static str {
    match why {
        Unsupported::NoValue(_) => "a read names no value",
        Unsupported::NoInstruction => "no instruction reaches the construct that owes a goal",
        Unsupported::NoContract | Unsupported::Unformed(_) => "a clause has no formed relation",
        Unsupported::Unreached => "no block the walk reaches holds the construct that owes a goal",
        Unsupported::RangeClause => "a range clause has no form in the derivation",
        Unsupported::Certificate(_) => "a certificate is not judged",
        Unsupported::UnresolvedPlace(_) => "a place a separation compares is not named",
    }
}

/// The work of the walks of members judged alone, which the growth tests read.
#[cfg(test)]
pub(crate) mod counted {
    use std::cell::Cell;

    thread_local! {
        static WORK: Cell<[usize; 2]> = const { Cell::new([0; 2]) };
    }

    /// Counts `instructions` more walked and `values` more copied.
    pub(in crate::semantic::kernel::permission) fn add(instructions: usize, values: usize) {
        WORK.with(|work| {
            let [walked, copied] = work.get();
            work.set([walked + instructions, copied + values]);
        });
    }

    /// The counts since they were last taken.
    pub(crate) fn so_far() -> [usize; 2] {
        WORK.with(Cell::get)
    }

    /// The instructions walked and the values copied since they were last
    /// taken.
    pub(crate) fn take() -> [usize; 2] {
        WORK.with(Cell::take)
    }
}
