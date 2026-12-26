//! The pairs of places the structural checker leaves to a proof, and the
//! questions they become [EFF-5, OP-11, REF-2, OP-10, HOLD-1, SHARE-2].
//!
//! A judgment of two sets of places keeps the sets and its rule
//! ([`OpenPairs`]) and lists no path. Once a body is checked,
//! [`Checker::separations`] publishes each judgment once, in its rule's
//! terms, which the new checker answers over the places its own state gives.
//! The active flow takes one question for each pair of paths, so the same
//! call lists those pairs, and only those, in the order in which a
//! comparison of listed paths meets them, each with the judgments it belongs
//! to. That part serves the active flow alone and goes with it.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::super::goal::{GoalExpression, GoalProjection};
use super::super::model::{
    BindingId, CheckedArgumentWindow, CheckedCallAccess, CheckedCallSeparation,
    CheckedCallSeparationPositions, CheckedCallStep, CheckedHeldProtectionUse,
    CheckedPreservation, CheckedReferenceEvent, CheckedReferenceHolder,
    CheckedReferencePreservationUse, CheckedSeparation, CheckedSeparationJudgment,
    CheckedSeparationOccasion, EventNames, NamedBinding,
};
use super::super::place_graph::Side;
use super::super::places::compare::{
    BelowWindow, Comparison, Known, Meeting, below_window, separable_by_position,
};
use super::super::places::sets::{OrderedPath, counted};
use super::super::places::{
    CapturedTerm, CapturedValue, Listing, PlaceRoot, PlaceStep, Places, ResolvedPlace,
};
use super::references::InvalidationEvent;
use super::{CheckStop, Checker, LocalBinding, TypeContext};
use crate::{DeclarationId, NodePath, RuleSet, SemanticCompilerFailure};

/// The bindings in scope where a place is rendered.
pub(super) trait BindingNames {
    fn named(&self, binding: BindingId) -> Option<NamedBinding>;
}

impl BindingNames for HashMap<DeclarationId, LocalBinding> {
    fn named(&self, binding: BindingId) -> Option<NamedBinding> {
        self.values()
            .find(|local| local.binding == binding)
            .map(|local| NamedBinding {
                declaration: local.declaration,
                ty: local.ty,
                mode: local.mode,
            })
    }
}

impl BindingNames for EventNames {
    fn named(&self, binding: BindingId) -> Option<NamedBinding> {
        self.0.get(&binding).copied()
    }
}

impl TypeContext<'_> {
    /// Keeps the names of what `places` are rooted at and captured.
    pub(super) fn event_names<'p>(
        &self,
        places: impl IntoIterator<Item = &'p Places>,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> EventNames {
        let mut pending = Vec::new();
        let mut captured = HashSet::new();
        for places in places {
            for root in places.roots() {
                pending.extend(root_binding(root));
            }
            captured.extend(places.steps().into_iter().flat_map(PlaceStep::captured));
        }
        let mut met = HashSet::new();
        let mut terms = captured
            .into_iter()
            .map(|value| value.term)
            .collect::<Vec<_>>();
        while let Some(term) = terms.pop() {
            if !met.insert(term) {
                continue;
            }
            match term {
                CapturedTerm::Binding(binding) | CapturedTerm::Superseded(binding) => {
                    pending.push(binding);
                }
                CapturedTerm::Place(id) | CapturedTerm::SupersededPlace(id) => {
                    let place = self.captured_places.get(id);
                    pending.extend(root_binding(place.root));
                    terms.extend(
                        place
                            .path
                            .iter()
                            .flat_map(|step| step.captured())
                            .map(|value| value.term),
                    );
                }
                CapturedTerm::Literal(_) | CapturedTerm::Const(_) | CapturedTerm::Opaque => {}
            }
        }
        EventNames(
            pending
                .into_iter()
                .filter_map(|binding| Some((binding, bindings.named(binding)?)))
                .collect(),
        )
    }
}

const fn root_binding(root: PlaceRoot) -> Option<BindingId> {
    match root {
        PlaceRoot::Binding(binding) => Some(binding),
        PlaceRoot::Constant(_) => None,
    }
}

/// How an event leaves a reference to a proof.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum PreservationRule {
    /// A write, move or release that may lie above the reference [REF-2].
    Prefix {
        include_equal: bool,
        /// The offsets whose spelling the event ended, each with the place in
        /// `event`'s order of the first write that did. The paths of one event
        /// act in that order.
        superseded: Vec<(CapturedTerm, Vec<u32>)>,
        /// Every place the event wrote, those that can end no reference too.
        event: Places,
    },
    /// A move of a window's boundary [OP-10].
    WindowBound,
}

/// An event that may end references, where its preservations are proved.
pub(super) struct EventSite<'p> {
    pub(super) path: &'p NodePath,
    pub(super) event: CheckedReferenceEvent,
}

/// What one event leaves to prove for a reference to stay valid, asked only
/// where the reference is used.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Preservation {
    pub(super) site: NodePath,
    pub(super) happened: CheckedReferenceEvent,
    /// What held the reference when the event reached it: a variable is not
    /// the one used where the reference was copied since. The values an
    /// argument's offsets read are asked about in the same way.
    pub(super) holder: CheckedReferenceHolder,
    pub(super) event: &'static str,
    /// What makes a use the event leaves unproved valid again.
    pub(super) repair: &'static str,
    pub(super) rule: PreservationRule,
    /// The written places that may end a reference, or the window.
    pub(super) written: Places,
    /// The reference's paths when the event reached it.
    pub(super) reference: Places,
    /// What the reference then followed without naming it [SHARE-2].
    pub(super) anchors: Places,
    pub(super) names: EventNames,
}

/// One side of a comparison of a call's entries.
#[derive(Clone, Debug)]
pub(super) struct ComparedEntry {
    /// The entry in the call's own terms.
    pub(super) stated: CheckedCallAccess,
    pub(super) place: Places,
    pub(super) contract_indices: Vec<(CapturedValue, GoalExpression)>,
    pub(super) argument: usize,
    /// A key set the argument depends on [SHARE-2].
    pub(super) key_set: bool,
}

/// The rule of one judgment that left pairs of places open.
#[derive(Clone, Debug)]
pub(super) enum OpenRule {
    /// One entry of a call's row beside each later one it may meet [EFF-5].
    Call {
        exchange: bool,
        left: ComparedEntry,
        rights: Vec<ComparedEntry>,
    },
    /// A demanded preservation of a reference at a use [REF-2].
    Preserved {
        preservation: Rc<Preservation>,
        used: NodePath,
        binder: String,
    },
    /// A write beside each protected region of one observation [HOLD-1].
    Held {
        write: Places,
        regions: Vec<Places>,
        unstable: Rc<HashSet<CapturedValue>>,
        held: CheckedHeldProtectionUse,
    },
    /// The handle places of two targets of one statement [SHARE-2].
    Atomic {
        prior: Places,
        later: Places,
        target: NodePath,
    },
}

/// One judgment that left pairs of places open.
#[derive(Clone, Debug)]
pub(super) struct OpenPairs {
    /// Where the proof is asked.
    pub(super) site: NodePath,
    pub(super) rule: OpenRule,
    pub(super) names: EventNames,
}

impl OpenPairs {
    /// The judgment in its rule's terms.
    fn judgment(&self) -> CheckedSeparation {
        let judgment = match &self.rule {
            OpenRule::Call {
                exchange,
                left,
                rights,
            } => CheckedSeparationJudgment::Call {
                exchange: *exchange,
                left: left.stated.clone(),
                rights: rights.iter().map(|right| right.stated.clone()).collect(),
                names: self.names.clone(),
            },
            OpenRule::Preserved { preservation, .. } => CheckedSeparationJudgment::Preserved {
                event: preservation.happened.clone(),
                holder: preservation.holder,
                happened: preservation.event,
                bound: match preservation.rule {
                    PreservationRule::Prefix { include_equal, .. } => {
                        CheckedPreservation::Prefix { include_equal }
                    }
                    PreservationRule::WindowBound => CheckedPreservation::WindowBound,
                },
            },
            OpenRule::Held { .. } => CheckedSeparationJudgment::Held,
            OpenRule::Atomic { .. } => CheckedSeparationJudgment::AtomicTargets,
        };
        CheckedSeparation {
            site: self.site.clone(),
            judgment,
        }
    }
}

/// Which positions of two entries of a call a proof can answer: under the
/// draft's rules, where the new checker names every value the call read,
/// each whose values were evaluated, and otherwise each whose values the
/// active proof families name.
const fn answerable(rules: RuleSet) -> &'static dyn Fn(CheckedCallSeparationPositions) -> bool {
    match rules {
        RuleSet::Draft => &CheckedCallSeparationPositions::captures_its_values,
        RuleSet::Active => &CheckedCallSeparationPositions::names_its_values,
    }
}

/// Whether a position of a call's entries is a question a proof can answer.
pub(super) fn call_comparison(
    exchange: bool,
    rules: RuleSet,
) -> (Comparison<'static>, fn(Meeting) -> bool) {
    let comparison = Comparison {
        admits: answerable(rules),
        ..Comparison::of(Known::CallEntry)
    };
    if exchange {
        (comparison, |meeting| !meeting.exchange_safe())
    } else {
        (comparison, |_| true)
    }
}

/// [HOLD-1] a step as the complete block reads it: a captured value that may
/// change in the block names none, and a cover ends the path, since only its
/// containing owned cover is stable across the block's states.
pub(super) fn block_step(unstable: &HashSet<CapturedValue>, step: PlaceStep) -> Option<PlaceStep> {
    let stable = |value: CapturedValue| {
        if unstable.contains(&value) {
            CapturedValue::unknown()
        } else {
            value
        }
    };
    Some(match step {
        PlaceStep::Descendant(_) => return None,
        PlaceStep::Index(value) => PlaceStep::Index(stable(value)),
        PlaceStep::Entries(value) => PlaceStep::Entries(stable(value)),
        PlaceStep::Page(value) => PlaceStep::Page(stable(value)),
        PlaceStep::Range(range) => PlaceStep::Range(super::super::places::CapturedRange {
            start: stable(range.start),
            end: stable(range.end),
            all: range.all,
        }),
        other => other,
    })
}

/// [HOLD-1] whether a proof may still separate a met region and write.
pub(super) const fn held_open(meeting: Meeting) -> bool {
    !meeting.reaches_support() && meeting.admitted() && !meeting.beside_part()
}

/// [SHARE-2] the comparison of two targets' handle places.
pub(super) fn atomic_comparison() -> Comparison<'static> {
    Comparison {
        admits: &|position| {
            !super::control::atomic::one_value_where_the_statement_begins(&position)
        },
        ..Comparison::of(Known::OneState)
    }
}

type Positions = (Vec<CheckedCallSeparationPositions>, Option<ResolvedPlace>);

/// The positions a proof of a call's pair can answer, and the window one of
/// them reads.
fn named_positions(
    left: &ResolvedPlace,
    right: &ResolvedPlace,
    rules: RuleSet,
) -> Option<Positions> {
    let (mut positions, window) = separable_by_position(left, right)?;
    let answerable = answerable(rules);
    positions.retain(|position| answerable(*position));
    // The window is read only by a position beside its part.
    let window = window.filter(|_| {
        positions.iter().any(|position| {
            matches!(
                position,
                CheckedCallSeparationPositions::Live(_)
                    | CheckedCallSeparationPositions::RangeWithinLength(_)
            )
        })
    });
    (!positions.is_empty()).then_some((positions, window))
}

/// The window whose part or measure a call's row entry writes, as a place
/// below the argument, where only steps without an offset lead to it.
fn argument_window(event: &CheckedReferenceEvent) -> Option<CheckedArgumentWindow> {
    let CheckedReferenceEvent::Call(CheckedCallAccess::Below {
        argument,
        steps: Some(steps),
    }) = event
    else {
        return None;
    };
    let below = steps
        .iter()
        .take_while(|step| !matches!(step, CheckedCallStep::Part(_) | CheckedCallStep::Measure(_)))
        .map(|step| match *step {
            CheckedCallStep::Field(field) => Some(GoalProjection::Field(field)),
            CheckedCallStep::Deref => Some(GoalProjection::Deref),
            CheckedCallStep::Payload { variant, field } => {
                Some(GoalProjection::Payload { variant, field })
            }
            _ => None,
        })
        .collect::<Option<_>>()?;
    Some(CheckedArgumentWindow {
        argument: *argument,
        below,
    })
}

/// The pairs of one outer set with each of several others: for each place of
/// the outer set the others in their order, each with its number.
fn beside_each(
    others: impl Iterator<Item = Vec<(OrderedPath, OrderedPath)>>,
    outer: Side,
) -> Vec<(usize, OrderedPath, OrderedPath)> {
    let mut pairs = others
        .enumerate()
        .flat_map(|(at, pairs)| pairs.into_iter().map(move |pair| (at, pair)))
        .collect::<Vec<_>>();
    // The pairs with one other set are already in the outer set's order.
    if pairs.last().is_some_and(|(at, _)| *at > 0) {
        fn order((left, right): &(OrderedPath, OrderedPath), outer: Side) -> &[u32] {
            match outer {
                Side::Left => &left.order,
                Side::Right => &right.order,
            }
        }
        pairs.sort_by(|(at, one), (after, other)| {
            (order(one, outer), at).cmp(&(order(other, outer), after))
        });
    }
    pairs
        .into_iter()
        .map(|(at, (left, right))| (at, left, right))
        .collect()
}

impl Checker<'_, '_> {
    /// A body's judgments left to a proof, each once, and the active flow's
    /// questions for them, one for each pair of paths. A preservation of one
    /// reference is asked once at each use: a question that repeats an
    /// earlier one is that question, which then belongs to both judgments.
    pub(super) fn separations(
        &self,
        open: &[OpenPairs],
    ) -> Result<(Vec<CheckedSeparation>, Vec<CheckedCallSeparation>), CheckStop> {
        counted::records(open.len());
        let mut judgments = Vec::<CheckedSeparation>::new();
        let mut at_site = HashMap::<&NodePath, Vec<u32>>::new();
        let mut questions = Vec::new();
        let mut belongs = Vec::<Vec<u32>>::new();
        let mut asked = HashMap::<(String, String), Vec<usize>>::new();
        for pairs in open {
            let judgment = pairs.judgment();
            let known = at_site.entry(&pairs.site).or_default();
            let number = match known
                .iter()
                .find(|known| judgments.get(**known as usize) == Some(&judgment))
            {
                Some(known) => *known,
                None => {
                    let number = u32::try_from(judgments.len())
                        .map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
                    known.push(number);
                    judgments.push(judgment);
                    number
                }
            };
            let mut found = Vec::new();
            self.types.questions(pairs, &mut found)?;
            for question in found {
                if question.reference_use.is_some() {
                    let same = asked
                        .entry((
                            question.left_spelling.clone(),
                            question.right_spelling.clone(),
                        ))
                        .or_default();
                    if let Some(at) = same.iter().find(|at| questions.get(**at) == Some(&question)) {
                        if let Some(belongs) = belongs.get_mut(*at)
                            && !belongs.contains(&number)
                        {
                            belongs.push(number);
                        }
                        continue;
                    }
                    same.push(questions.len());
                }
                questions.push(question);
                belongs.push(vec![number]);
            }
        }
        for (question, belongs) in questions.iter_mut().zip(belongs) {
            question.judgments = belongs;
        }
        Ok((judgments, questions))
    }
}

impl TypeContext<'_> {
    fn questions(
        &self,
        pairs: &OpenPairs,
        questions: &mut Vec<CheckedCallSeparation>,
    ) -> Result<(), CheckStop> {
        let question = |occasion, (positions, window): Positions, left: String, right: String| {
            CheckedCallSeparation {
                site: pairs.site.clone(),
                occasion,
                reference_use: None,
                held_use: None,
                positions,
                contract_indices: Vec::new(),
                window,
                argument_window: None,
                left_spelling: left,
                right_spelling: right,
                one_argument: false,
                judgments: Vec::new(),
            }
        };
        let spelled = |place: &ResolvedPlace| self.render_resolved_place(place, &pairs.names);
        match &pairs.rule {
            OpenRule::Call {
                exchange,
                left,
                rights,
            } => {
                let rules = self.declarations.rule_set();
                let (comparison, met) = call_comparison(*exchange, rules);
                let open = |meeting: Meeting| met(meeting) && meeting.admitted();
                let found = rights.iter().map(|right| {
                    left.place.pairs(
                        &right.place,
                        &comparison,
                        Side::Left,
                        open,
                        false,
                        Listing::Questions,
                    )
                });
                for (at, one, other) in beside_each(found, Side::Left) {
                    let (mut one, mut other) = (one.path.place.clone(), other.path.place.clone());
                    let Some(positions) = named_positions(&one, &other, rules) else {
                        continue;
                    };
                    // [OWN-7] positions below different range frames are
                    // relative to those frames. Name the range pair the
                    // proof actually compares, rather than descendant runs
                    // whose endpoints can already satisfy the printed repair.
                    if matches!(
                        positions.0.first(),
                        Some(CheckedCallSeparationPositions::Ranges(..))
                    ) && let Some(depth) =
                        one.path
                            .iter()
                            .zip(&other.path)
                            .position(|(first, second)| {
                                matches!(
                                    (first, second),
                                    (PlaceStep::Range(_), PlaceStep::Range(_))
                                ) && first != second
                            })
                    {
                        one.path.truncate(depth + 1);
                        other.path.truncate(depth + 1);
                    }
                    let occasion = if *exchange {
                        CheckedSeparationOccasion::Exchange
                    } else {
                        CheckedSeparationOccasion::Call
                    };
                    questions.push(CheckedCallSeparation {
                        contract_indices: left
                            .contract_indices
                            .iter()
                            .chain(&rights[at].contract_indices)
                            .cloned()
                            .collect(),
                        // Merging row entries separates no key set from a
                        // write, so that repair is not offered for one.
                        one_argument: left.argument == rights[at].argument
                            && !left.key_set
                            && !rights[at].key_set,
                        ..question(occasion, positions, spelled(&one)?, spelled(&other)?)
                    });
                }
            }
            OpenRule::Preserved {
                preservation,
                used,
                binder,
            } => {
                for (event, occasion, positions, argument_window, left, right) in
                    self.preserved(preservation)?
                {
                    questions.push(CheckedCallSeparation {
                        argument_window,
                        site: preservation.site.clone(),
                        reference_use: Some(CheckedReferencePreservationUse {
                            site: used.clone(),
                            value: matches!(preservation.holder, CheckedReferenceHolder::Offsets(_)),
                            binder: binder.clone(),
                            event,
                            repair: preservation.repair,
                        }),
                        ..question(occasion, positions, left, right)
                    });
                }
            }
            OpenRule::Held {
                write,
                regions,
                unstable,
                held,
            } => {
                let reading = |step| block_step(unstable, step);
                let comparison = Comparison {
                    reading: Some(&reading),
                    support: true,
                    ..Comparison::of(Known::Block)
                };
                let found = regions.iter().map(|region| {
                    region.pairs(
                        write,
                        &comparison,
                        Side::Right,
                        held_open,
                        false,
                        Listing::Questions,
                    )
                });
                let read = |place: &ResolvedPlace| ResolvedPlace {
                    path: place.path.iter().map_while(|step| reading(*step)).collect(),
                    ..place.clone()
                };
                for (_, region, write) in beside_each(found, Side::Right) {
                    let (region, write) = (&region.path.place, &write.path.place);
                    let Some(positions) = separable_by_position(&read(region), &read(write)) else {
                        continue;
                    };
                    questions.push(CheckedCallSeparation {
                        held_use: Some(held.clone()),
                        ..question(
                            CheckedSeparationOccasion::Call,
                            positions,
                            spelled(region)?,
                            spelled(write)?,
                        )
                    });
                }
            }
            OpenRule::Atomic {
                prior,
                later,
                target,
            } => {
                for (one, other) in prior.pairs(
                    later,
                    &atomic_comparison(),
                    Side::Left,
                    Meeting::admitted,
                    false,
                    Listing::Questions,
                ) {
                    let (one, other) = (&one.path.place, &other.path.place);
                    let Some(positions) = separable_by_position(one, other) else {
                        continue;
                    };
                    questions.push(question(
                        CheckedSeparationOccasion::AtomicTargets(target.clone()),
                        positions,
                        spelled(one)?,
                        spelled(other)?,
                    ));
                }
            }
        }
        Ok(())
    }

    /// What one event asks of a reference, for each path it leaves open.
    #[allow(clippy::type_complexity)]
    fn preserved(
        &self,
        preservation: &Preservation,
    ) -> Result<
        Vec<(
            &'static str,
            CheckedSeparationOccasion,
            Positions,
            Option<CheckedArgumentWindow>,
            String,
            String,
        )>,
        CheckStop,
    > {
        let names = &preservation.names;
        let mut found = Vec::new();
        match &preservation.rule {
            PreservationRule::Prefix {
                include_equal,
                superseded,
                event: all,
            } => {
                // [SHARE-2] a written place meets the key sets the reference
                // follows before its paths.
                let followed = [&preservation.anchors, &preservation.reference];
                let met = followed.into_iter().map(|followed| {
                    preservation.written.pairs(
                        followed,
                        &Comparison::prefix(Known::OneState),
                        Side::Left,
                        |meeting| meeting.may_be_prefix(*include_equal) && meeting.admitted(),
                        false,
                        Listing::Questions,
                    )
                });
                for (at, written, followed) in beside_each(met, Side::Left) {
                    let mut path = followed.path.place.clone();
                    let event = if at == 0 {
                        // An anchor ends one step inside its set.
                        if matches!(path.path.last(), Some(PlaceStep::Index(_))) {
                            path.path.pop();
                        }
                        InvalidationEvent::KeySetEnded.phrase()
                    } else {
                        preservation.event
                    };
                    let order = if *all == preservation.written {
                        None
                    } else {
                        all.order_of(&written.path.place)
                    };
                    let order = order.as_deref().unwrap_or(&written.order);
                    for (term, first) in superseded {
                        if first.as_slice() <= order {
                            path.supersede_term(*term);
                        }
                    }
                    let written = &written.path.place;
                    if let Some(positions) = separable_by_position(written, &path) {
                        found.push((
                            event,
                            CheckedSeparationOccasion::Call,
                            positions,
                            None,
                            self.render_resolved_place(written, names)?,
                            self.render_resolved_place(&path, names)?,
                        ));
                    }
                }
            }
            PreservationRule::WindowBound => {
                for (window, reference) in preservation.written.pairs(
                    &preservation.reference,
                    &Comparison::WINDOW,
                    Side::Left,
                    |meeting| {
                        meeting.may_be_prefix(false) && meeting.below() == BelowWindow::Bounded
                    },
                    false,
                    Listing::Questions,
                ) {
                    let path = &reference.path.place;
                    let Some(depth) = window.path.place.step_below(path) else {
                        continue;
                    };
                    if let Ok(position) = below_window(path.path.get(depth).copied()) {
                        let handed = &window.path.place;
                        let mut window = path.clone();
                        window.path.truncate(depth);
                        // Several paths of either side need no care here. A
                        // call handed another window left this one as it was,
                        // or that window's own path meets the reference too.
                        // A write of an index's source supersedes it in every
                        // reference [REF-1], so two that still read one source
                        // hold one value here.
                        let same = handed.root == window.root
                            && handed.same_storage_while(&window, true);
                        let argument_window = same
                            .then(|| argument_window(&preservation.happened))
                            .flatten();
                        found.push((
                            preservation.event,
                            CheckedSeparationOccasion::WindowBound,
                            (vec![position], Some(window.clone())),
                            argument_window,
                            self.render_resolved_place(path, names)?,
                            self.render_resolved_place(&window, names)?,
                        ));
                    }
                }
            }
        }
        Ok(found)
    }
}
