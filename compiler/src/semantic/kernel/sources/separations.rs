//! The judgments of places the structural checker leaves to a proof
//! [EFF-5, OP-11, REF-2, OP-10], each answered once over the places the
//! state gives its two sides; and whether a function names each place its
//! callee's contract reads [EFF-5], which asks for one value and no proof.
//!
//! A judgment is answered where its places met: before the call or the write that reads or writes
//! them, or, for what a call leaves of a window, after the call, where what it ensures holds. One
//! it does not prove keeps one pair of places that is open, the first its walk met, which its
//! rejection names. The records of a judgment, one for each pair of paths the front end lists, take
//! its answer once the walk is over: a record is proved where each of its judgments is.

use std::cell::RefCell;

use super::contracts::{Binder, started};
use super::derivation::Derivation;
use super::obligations;
use super::{Answer, Claim, Goal, Slot, Unsupported, Walk, payloads};
use crate::diagnostic_repairs::SeparationForm;
use crate::ir::{
    IrAnalysisCall, IrAnalysisInstruction, IrInstruction, IrPlaceId, IrRootId, IrRootKey,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::goal::{GoalDatum, GoalExpression, GoalOperation, GoalProjection};
use crate::semantic::kernel::derive::Outcome;
use crate::semantic::kernel::meeting::{self, Answers, Failing, Found, Question};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{
    Application, DomainSide, Read, Root, SelectedRow, Shared, Step as ReadStep, Sum, Version,
};
use crate::semantic::kernel::state::exact::ExactForms;
use crate::semantic::kernel::state::sides::Side;
use crate::semantic::kernel::state::values::{Step, ValueId};
use crate::semantic::kernel::state::{Point, State, StateFailure};
use crate::semantic::model::{
    CheckedCallAccess, CheckedCallOffset, CheckedCallSeparation, CheckedCallStep,
    CheckedConversionMode, CheckedFunction, CheckedIntegerOperation, CheckedNamedPlace,
    CheckedNumericType, CheckedPreservation, CheckedReferenceEvent, CheckedReferenceHolder,
    CheckedSeparationJudgment, CheckedType, CheckedValue, IntegerType,
};
use crate::semantic::obligations::ObligationFamily;
use crate::semantic::obligations::{ObligationRecord, ObligationSubject};
use crate::semantic::place_render::PlaceSelector;
use crate::semantic::places::{CapturedTerm, CapturedValue, WindowPart};

/// What each judgment of the function came to, by its number; `None` for one
/// no reachable point answers.
pub(crate) type Judged = Vec<Option<Result<Settled, Unsupported>>>;

/// A judgment's answer, and where it is not proved what its rejection names.
#[derive(Clone, Debug)]
pub(crate) struct Settled {
    pub(crate) answer: Answer,
    pub(crate) open: Option<Unsettled>,
}

/// What a rejection of a judgment names.
#[derive(Clone, Debug)]
pub(crate) enum Unsettled {
    /// One pair of places that is open.
    Pair(OpenPair),
    /// One place the function names no path at or above.
    Unnamed(OpenPlace),
}

/// A pair of places a judgment does not prove to stand as its rule asks.
#[derive(Clone, Debug)]
pub(crate) struct OpenPair {
    pub(crate) left: OpenPlace,
    pub(crate) right: OpenPlace,
    /// What of the two is not proved.
    pub(crate) form: SeparationForm,
    /// Whether one argument of the call reaches both.
    pub(crate) one_argument: bool,
    /// Whether this pair includes an offset evaluated by a borrowed argument.
    pub(crate) borrow_offset: bool,
    /// Whether the right one is a key set the reference follows [SHARE-2].
    pub(crate) key_sets: bool,
}

/// A place as its text is made of: its root, and its steps with the text of
/// each value they select by.
#[derive(Clone, Debug)]
pub(crate) struct OpenPlace {
    pub(crate) root: CheckedPlaceRoot,
    pub(crate) steps: Vec<PlaceSelector>,
}

/// Two accesses a judgment compares.
struct Compared {
    question: Question,
    left: Side,
    right: Side,
    one_argument: bool,
    borrow_offset: bool,
}

/// A judgment as posed over the state: what it asks, and the two sides of
/// each pair of accesses it compares.
struct Posed {
    pairs: Vec<Compared>,
    /// Where what it compares is read.
    at: Point,
}

/// The call a judgment is about: where it was made, and where it returned.
struct Made<'f> {
    call: &'f IrAnalysisCall,
    before: Point,
    after: Point,
}

/// Answers the judgment `number` at `point`, its proof instruction's.
pub(crate) fn judge(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    point: Point,
    number: u32,
) -> Result<(), StateFailure> {
    let Some(separation) = walk.context.function.separations.get(number as usize) else {
        return Err(StateFailure(format!(
            "separation {number} is not the function's"
        )));
    };
    let decided = match &separation.judgment {
        CheckedSeparationJudgment::Named { read, named, .. } => {
            passed_on(walk, state, point, read, named)?
        }
        judgment => match posed(state, point, judgment)? {
            None => None,
            Some(posed) => {
                let (outcome, open) = decide(walk, state, derivation, point, &posed)?;
                Some((outcome, open.map(Unsettled::Pair)))
            }
        },
    };
    let answered = match decided {
        None => Err(Unsupported::UnresolvedPlace(separation.site.clone())),
        Some((outcome, open)) => {
            let goal = Goal {
                claim: Claim::Separation(number),
                assuming: Vec::new(),
            };
            Ok(Settled {
                answer: walk.answer(state, derivation, point, goal, outcome, None)?,
                open,
            })
        }
    };
    match walk.separations.get_mut(number as usize) {
        Some(slot) => *slot = Some(answered),
        None => return Err(StateFailure(format!("separation {number} has no slot"))),
    }
    Ok(())
}

/// Whether every pair of `posed` stands as its question asks, under the
/// facts at `point`, and the first pair met that does not, where the answer
/// is no proof.
fn decide(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    point: Point,
    posed: &Posed,
) -> Result<(Outcome, Option<OpenPair>), StateFailure> {
    let mut answers = Answers::default();
    let mut ceiling = None;
    let mut found = Found::default();
    let mut open = None;
    for pair in &posed.pairs {
        let mut ask = |state: &mut State<'_>, condition| {
            let (answer, over) = answers.get((condition, (0, 0)), &[], |((condition, _), _)| {
                derivation.meeting(state, point, condition).map(Some)
            })?;
            ceiling = ceiling.or(over);
            Ok(answer)
        };
        let (stands, failing) = meeting::found(
            state,
            pair.question,
            (&pair.left, &pair.right),
            posed.at,
            &mut ask,
        )?;
        found = found.or(stands);
        open = open.or(failing.map(|failing| (pair, failing)));
    }
    // Every goal is proved in a contradictory state [STATE-1], one that rests
    // on no condition too.
    if found.open && derivation.contradictory(state, point)? {
        return Ok((Outcome::Proved, None));
    }
    let outcome = match (found.open, ceiling.filter(|_| found.over)) {
        (false, _) => Outcome::Proved,
        (true, _) if found.surely => Outcome::Refuted,
        (true, Some(ceiling)) => Outcome::OverCeiling(ceiling),
        (true, None) => Outcome::Open {
            undecided: Vec::new(),
        },
    };
    let open = match open {
        Some((pair, failing)) => {
            // A contract read's position may be a value only the callee's
            // clauses read, which has their text over the arguments.
            payloads::name_called_reads(
                walk,
                state,
                posed.at,
                Some((posed.at.block.index(), posed.at.index)),
            )?;
            Some(open_pair(walk, state, posed.at, pair, failing)?)
        }
        None => None,
    };
    Ok((outcome, open))
}

/// `failing` with each value its places select by spelled at `at`.
fn open_pair(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    at: Point,
    pair: &Compared,
    failing: Failing,
) -> Result<OpenPair, StateFailure> {
    let Failing {
        places: [left, right],
        form,
        shown,
    } = failing;
    let shown = shown.unwrap_or(usize::MAX);
    Ok(OpenPair {
        left: open_place(walk, state, at, left, shown)?,
        right: open_place(walk, state, at, right, shown)?,
        form,
        one_argument: pair.one_argument,
        borrow_offset: pair.borrow_offset,
        key_sets: matches!(pair.question, Question::Prefix { key_sets: true, .. }),
    })
}

/// The place at the first `shown` of `steps` below `root`, with each value it
/// selects by spelled at `at`.
fn open_place(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    at: Point,
    (root, steps): (IrRootId, Vec<Step>),
    shown: usize,
) -> Result<OpenPlace, StateFailure> {
    let root = match state.form().analysis.roots[root.index()].key {
        IrRootKey::Storage(root) => root,
        IrRootKey::Holder(binding) => CheckedPlaceRoot::Binding(binding),
    };
    let mut selectors = Vec::with_capacity(steps.len());
    for step in steps.into_iter().take(shown) {
        let mut text = |value| payloads::spell(walk, state, at, value);
        let selector = match step {
            Step::Field(field) => PlaceSelector::Field(field),
            Step::Payload { variant, field } => PlaceSelector::Payload { variant, field },
            Step::Deref => PlaceSelector::Deref,
            Step::Index(value) | Step::Key(value) => PlaceSelector::Index(text(value)?),
            Step::Entries(set) => PlaceSelector::Entries(text(set)?),
            Step::Page(value) => PlaceSelector::Page(text(value)?),
            Step::Range { start, end } => PlaceSelector::Range(text(start)?, text(end)?),
            Step::All => PlaceSelector::All,
            Step::Part { part, .. } => PlaceSelector::Part(part),
            Step::Measure(measure) => PlaceSelector::Measure(measure),
            // What lies below unknown steps, or the number of a variant,
            // has no type to name a further step by.
            Step::Tail(_) => {
                selectors.push(PlaceSelector::Descendant(None));
                break;
            }
            Step::Tag => break,
        };
        selectors.push(selector);
    }
    Ok(OpenPlace {
        root,
        steps: selectors,
    })
}

/// How far a path of a contract read follows the places a function names.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Followed {
    /// A named place is at or above it, or it is below no reference parameter.
    Named,
    /// The places of the set numbered `named` agree with its first `depth` steps.
    Open { depth: usize, named: usize },
    /// It goes through steps no value of the state fixes.
    Unknown,
}

/// Whether each place `read` reads at the call, below a reference parameter of
/// the function, lies at or below one of `named` [EFF-5], with the first that
/// does not; `None` where a place is not known.
///
/// Two positions are one where they hold the same value [OWN-7, STATE-3],
/// however the program computes it ([`State::exact_form`]): no fact is asked.
fn passed_on(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    read: &CheckedCallAccess,
    named: &[CheckedNamedPlace],
) -> Result<Option<(Outcome, Option<Unsettled>)>, StateFailure> {
    let function = walk.context.function;
    let made = next_call(state, point)?;
    let Some(read) = accessed(state, &made, read, true)?.flatten() else {
        return Ok(None);
    };
    let Some(entry) = payloads::entry_point(state) else {
        return Ok(None);
    };
    let own = Supplier::Entry {
        function,
        at: entry,
    };
    let mut roots = Vec::new();
    for parameter in &function.parameters {
        if parameter.mode.is_reference() {
            let Some((root, _)) = state.parameter_place(parameter.binding, &[])? else {
                return Ok(None);
            };
            roots.push(root);
        }
    }
    let mut places = Vec::with_capacity(named.len());
    for place in named {
        let parameter = function
            .parameters
            .get(place.parameter as usize)
            .ok_or_else(|| StateFailure("a named place is of no parameter".to_owned()))?;
        let Some(steps) = &place.steps else {
            return Ok(None);
        };
        let Some(below) = below(state, &own, steps)? else {
            return Ok(None);
        };
        let Some(place) = state.parameter_place(parameter.binding, &below)? else {
            return Ok(None);
        };
        places.push(place);
    }
    // What a position holds is one value however the program computes it.
    let mut forms = ExactForms::new();
    let positions = places
        .iter()
        .flat_map(|(_, steps)| steps)
        .chain(&state.places().steps_along(read.node))
        .flat_map(Step::values)
        .collect::<Vec<_>>();
    for position in positions {
        state.exact_form(position, &mut forms)?;
    }
    let formed = |step: Step| step.with(&|value| forms[&value]);
    for (_, steps) in &mut places {
        for step in steps {
            *step = formed(*step);
        }
    }
    // The sets of named places some path agrees with so far, each once.
    let sets = RefCell::new(Vec::<Vec<usize>>::new());
    let open = |depth: usize, set: Vec<usize>| {
        if set.iter().any(|at| places[*at].1.len() == depth) {
            return Followed::Named;
        }
        let mut sets = sets.borrow_mut();
        let named = sets
            .iter()
            .position(|known| *known == set)
            .unwrap_or_else(|| {
                sets.push(set);
                sets.len() - 1
            });
        Followed::Open { depth, named }
    };
    let at_root = |root: IrRootId| {
        if !roots.contains(&root) {
            return Followed::Named;
        }
        open(
            0,
            (0..places.len())
                .filter(|at| places[*at].0 == root)
                .collect(),
        )
    };
    let one_below = |above: Followed, step: Step| match above {
        Followed::Open { .. } if matches!(step, Step::Tail(_)) => Followed::Unknown,
        Followed::Open { depth, named } => {
            let step = formed(step);
            let set = sets.borrow()[named]
                .iter()
                .copied()
                .filter(|at| {
                    let steps = &places[*at].1;
                    steps
                        .get(depth)
                        .is_some_and(|named| selects_it(*named, step, steps.len() == depth + 1))
                })
                .collect();
            open(depth + 1, set)
        }
        settled => settled,
    };
    let graph = state.places();
    let ends = graph.ends(read.node, &at_root, &one_below);
    let unnamed = graph.first_ending(read.node, &at_root, &one_below, &|end| {
        matches!(end, Followed::Open { .. })
    });
    let Some(unnamed) = unnamed else {
        return Ok((!ends.contains(&Followed::Unknown)).then_some((Outcome::Proved, None)));
    };
    // A position only the callee's clauses read has their text.
    let at = made.before;
    payloads::name_called_reads(walk, state, at, Some((at.block.index(), at.index)))?;
    let place = open_place(walk, state, at, (unnamed.root, unnamed.steps), usize::MAX)?;
    Ok(Some((
        Outcome::Open {
            undecided: Vec::new(),
        },
        Some(Unsettled::Unnamed(place)),
    )))
}

/// Whether the step `named` of a named place selects what `step` does, or, as
/// its `last`, all of it: a path that ends at the filled part names every page
/// [EFF-2], and a measure is named by the word that supports it [EFF-1].
fn selects_it(named: Step, step: Step, last: bool) -> bool {
    match (named, step) {
        (Step::Part { part: one, .. }, Step::Part { part: other, .. }) => one == other,
        (Step::Measure(one), Step::Measure(other)) => one.support_word() == other.support_word(),
        (
            Step::Part {
                part: WindowPart::Filled,
                ..
            },
            Step::Page(_),
        ) => last,
        _ => named == step,
    }
}

/// The argument whose places `access` goes through, which another entry of
/// the callee's row may share with it; none for key sets, which no entry of
/// the row names.
const fn through(access: &CheckedCallAccess) -> Option<u32> {
    match access {
        CheckedCallAccess::Below { argument, .. } | CheckedCallAccess::Value { argument } => {
            Some(*argument)
        }
        CheckedCallAccess::Offsets { .. }
        | CheckedCallAccess::KeyBytes { .. }
        | CheckedCallAccess::KeySets { .. } => None,
    }
}

/// `judgment` over the state at `point`; `None` where a place it compares is
/// not known.
fn posed(
    state: &mut State<'_>,
    point: Point,
    judgment: &CheckedSeparationJudgment,
) -> Result<Option<Posed>, StateFailure> {
    let mut pairs = Vec::new();
    match judgment {
        CheckedSeparationJudgment::Named { .. } => Err(StateFailure(
            "the names of a place are no pair of places".to_owned(),
        )),
        CheckedSeparationJudgment::Call {
            exchange,
            left: first,
            rights,
            ..
        } => {
            let made = next_call(state, point)?;
            let question = if *exchange {
                Question::Exchange
            } else {
                Question::Overlap
            };
            // Where a side names no place, nothing of it is compared.
            let left = match accessed(state, &made, first, true)? {
                None => return Ok(None),
                Some(None) => {
                    return Ok(Some(Posed {
                        pairs,
                        at: made.before,
                    }));
                }
                Some(Some(left)) => left,
            };
            for access in rights {
                match accessed(state, &made, access, true)? {
                    None => return Ok(None),
                    Some(None) => {}
                    Some(Some(right)) => pairs.push(Compared {
                        question,
                        left: left.clone(),
                        right,
                        one_argument: through(first).is_some() && through(first) == through(access),
                        borrow_offset: matches!(first, CheckedCallAccess::Offsets { .. })
                            || matches!(access, CheckedCallAccess::Offsets { .. }),
                    }),
                }
            }
            Ok(Some(Posed {
                pairs,
                at: made.before,
            }))
        }
        CheckedSeparationJudgment::Preserved {
            event,
            holder,
            bound: CheckedPreservation::Prefix { include_equal },
            ..
        } => {
            let written = match event {
                CheckedReferenceEvent::Call(access) => {
                    let made = next_call(state, point)?;
                    accessed(state, &made, access, false)?.flatten()
                }
                CheckedReferenceEvent::Target => {
                    state.place_side(next_write(state, point)?, point)?
                }
            };
            let (Some(written), Some((named, sets))) = (written, held(state, point, *holder)?)
            else {
                return Ok(None);
            };
            let asked = |key_sets, right| Compared {
                question: Question::Prefix {
                    include_equal: *include_equal,
                    key_sets,
                },
                left: written.clone(),
                right,
                one_argument: false,
                borrow_offset: false,
            };
            pairs.extend(sets.map(|sets| asked(true, sets)));
            pairs.push(asked(false, named));
            Ok(Some(Posed { pairs, at: point }))
        }
        CheckedSeparationJudgment::Preserved {
            event,
            holder,
            bound: CheckedPreservation::WindowBound,
            ..
        } => {
            let CheckedReferenceEvent::Call(CheckedCallAccess::Below {
                argument,
                steps: Some(steps),
            }) = event
            else {
                return Ok(None);
            };
            let made = returned_call(state, point)?;
            // The window is what the row entry's part or measure is of.
            let window = steps
                .iter()
                .take_while(|step| {
                    !matches!(step, CheckedCallStep::Part(_) | CheckedCallStep::Measure(_))
                })
                .collect::<Vec<_>>();
            let Some(below) = below(state, &Supplier::Call(&made), window)? else {
                return Ok(None);
            };
            let position = *argument as usize;
            let (Some(written), Some((named, _))) = (
                state.argument_side(made.call, position, &below, made.before)?,
                held(state, made.after, *holder)?,
            ) else {
                return Ok(None);
            };
            let length = state.argument_length(made.call, position, &below, made.after)?;
            pairs.push(Compared {
                question: Question::WindowBound { length },
                left: written,
                right: named,
                one_argument: false,
                borrow_offset: false,
            });
            Ok(Some(Posed {
                pairs,
                at: made.after,
            }))
        }
    }
}

/// The places the reference `holder` holds at `point` names, and the key sets
/// it follows, if any, or the places offsets read; `None` where one is not
/// known.
fn held(
    state: &mut State<'_>,
    point: Point,
    holder: CheckedReferenceHolder,
) -> Result<Option<(Side, Option<Side>)>, StateFailure> {
    let (named, sets) = match holder {
        CheckedReferenceHolder::Variable(holder) => (
            state.holder_side(holder, point)?,
            state.holder_key_sets(holder, point)?,
        ),
        CheckedReferenceHolder::Argument(position) => {
            let made = next_call(state, point)?;
            let access = CheckedCallAccess::Below {
                argument: position,
                steps: Some(Vec::new()),
            };
            let sets = CheckedCallAccess::KeySets { argument: position };
            (
                accessed(state, &made, &access, true)?.flatten(),
                accessed(state, &made, &sets, true)?,
            )
        }
        CheckedReferenceHolder::Key(position) => {
            let made = next_call(state, point)?;
            let access = CheckedCallAccess::KeyBytes { argument: position };
            (accessed(state, &made, &access, true)?.flatten(), Some(None))
        }
        CheckedReferenceHolder::Offsets(position) => {
            let made = next_call(state, point)?;
            let Some(argument) = made.call.arguments.get(position as usize) else {
                return Err(StateFailure(format!("the call has no argument {position}")));
            };
            (state.offset_reads_side(argument.value)?, Some(None))
        }
    };
    Ok(named.zip(sets))
}

/// The place `access` of the call reads or writes: no side where it names
/// none, and `None` where one is not known.
fn accessed(
    state: &mut State<'_>,
    made: &Made<'_>,
    access: &CheckedCallAccess,
    with_subscripts: bool,
) -> Result<Option<Option<Side>>, StateFailure> {
    let call = made.call;
    let argument = |position: u32| {
        call.arguments
            .get(position as usize)
            .map(|argument| argument.value)
            .ok_or_else(|| StateFailure(format!("the call has no argument {position}")))
    };
    Ok(match access {
        CheckedCallAccess::Below { argument, steps } => {
            let Some(steps) = steps else {
                return Ok(None);
            };
            let Some(below) = below(state, &Supplier::Call(made), steps)? else {
                return Ok(None);
            };
            state
                .argument_side(made.call, *argument as usize, &below, made.before)?
                .map(Some)
        }
        CheckedCallAccess::Value { argument: position } => state
            .value_side(argument(*position)?, with_subscripts)?
            .map(Some),
        CheckedCallAccess::Offsets { argument: position } => {
            state.offset_reads_side(argument(*position)?)?.map(Some)
        }
        CheckedCallAccess::KeyBytes { argument: position } => {
            state.key_bytes_side(argument(*position)?)?.map(Some)
        }
        CheckedCallAccess::KeySets { argument: position } => {
            state.argument_key_sets(argument(*position)?)?
        }
    })
}

/// What gives the offsets of a place below a callable's parameter their
/// values.
enum Supplier<'f> {
    /// A call of the callable, before it.
    Call(&'f Made<'f>),
    /// The callable itself, at its entry.
    Entry {
        function: &'f CheckedFunction,
        at: Point,
    },
}

impl Supplier<'_> {
    /// Whether the parameter at `position` is a reference.
    fn referent(&self, position: u32) -> Option<bool> {
        let position = position as usize;
        match self {
            Self::Call(made) => Some(made.call.arguments.get(position)?.reference.is_some()),
            Self::Entry { function, .. } => {
                Some(function.parameters.get(position)?.mode.is_reference())
            }
        }
    }

    const fn binder(&self) -> Binder<'_> {
        match self {
            Self::Call(made) => Binder::Call {
                call: made.call,
                before: made.before,
                after: made.after,
                results: None,
            },
            Self::Entry { at, .. } => Binder::Body {
                at: *at,
                results: None,
            },
        }
    }
}

/// The values `supplier` gives the offsets of `steps`; `None` where one has
/// none.
fn below<'s>(
    state: &mut State<'_>,
    supplier: &Supplier<'_>,
    steps: impl IntoIterator<Item = &'s CheckedCallStep>,
) -> Result<Option<Vec<Step>>, StateFailure> {
    let mut below = Vec::new();
    for step in steps {
        let step = match step {
            CheckedCallStep::Field(field) => Some(Step::Field(*field)),
            CheckedCallStep::Deref => Some(Step::Deref),
            CheckedCallStep::Payload { variant, field } => Some(Step::Payload {
                variant: *variant,
                field: *field,
            }),
            CheckedCallStep::Index(offset) => supplied(state, supplier, offset)?.map(Step::Index),
            CheckedCallStep::Page(offset) => supplied(state, supplier, offset)?.map(Step::Page),
            CheckedCallStep::Range { start, end } => supplied(state, supplier, start)?
                .zip(supplied(state, supplier, end)?)
                .map(|(start, end)| Step::Range { start, end }),
            CheckedCallStep::Part(part) => Some(Step::Part {
                part: *part,
                length: None,
            }),
            CheckedCallStep::Measure(measure) => Some(Step::Measure(*measure)),
        };
        let Some(step) = step else {
            return Ok(None);
        };
        below.push(step);
    }
    Ok(Some(below))
}

/// A read, at the state a requirement reads, of `steps` below `root`.
const fn at_entry(root: Root, steps: Vec<ReadStep>) -> Read {
    Read {
        root,
        steps,
        version: Version::Entry,
        domain: DomainSide::ProvedBefore,
    }
}

/// The value `supplier` gives `offset`.
fn supplied(
    state: &mut State<'_>,
    supplier: &Supplier<'_>,
    offset: &CheckedCallOffset,
) -> Result<Option<ValueId>, StateFailure> {
    let binder = supplier.binder();
    match offset {
        CheckedCallOffset::Argument(position) => match supplier {
            Supplier::Call(made) => match made.call.arguments.get(*position as usize) {
                Some(argument) => state.class(argument.value).map(Some),
                None => Ok(None),
            },
            Supplier::Entry { .. } => {
                binder.resolve(state, &at_entry(Root::Parameter(*position), Vec::new()))
            }
        },
        CheckedCallOffset::Computed { goal, captures } => {
            let Some(sum) = computed(supplier, goal, captures) else {
                return Ok(None);
            };
            let (reads, constant) = sum.parts();
            let mut terms = Vec::with_capacity(reads.len());
            for (read, coefficient) in reads {
                let Some(term) = binder.resolve(state, read)? else {
                    return Ok(None);
                };
                terms.push((term, coefficient.clone()));
            }
            // The offset is the exact integer the contract writes: nothing
            // proves here that it, or a part of the sum, is a `u64`, and a
            // sum is held to no type's range. A subscript of one of its
            // reads is a `u64` where that read is defined, and no other
            // offset names it [REL-1].
            state.sum(&terms, constant).map(Some)
        }
    }
}

/// An offset of a contract as an affine sum of reads at the entry it is of.
fn computed(
    supplier: &Supplier<'_>,
    goal: &GoalExpression,
    captures: &[(CapturedValue, GoalExpression)],
) -> Option<Sum<Read>> {
    match goal {
        GoalExpression::Datum(GoalDatum::Literal(CheckedValue::Integer { ty, bits })) => {
            Some(Sum::constant(Num::from(
                crate::semantic::constant_conversion::integer_value(*ty, *bits),
            )))
        }
        GoalExpression::Datum(GoalDatum::Literal(CheckedValue::ConstGeneric {
            declaration,
            ty,
        })) => Some(Sum::term(at_entry(
            Root::ConstGeneric(*declaration, *ty),
            Vec::new(),
        ))),
        GoalExpression::Datum(GoalDatum::Parameter {
            ordinal,
            projections,
            ..
        }) => {
            let mut projections = projections.iter();
            let mut steps = Vec::with_capacity(projections.len());
            if supplier.referent(*ordinal)? {
                let Some(GoalProjection::Deref) = projections.next() else {
                    return None;
                };
                steps.push(ReadStep::Referent);
            }
            let captured = |value: &CapturedValue| {
                if let Some((_, goal)) = captures.iter().find(|(captured, _)| captured == value) {
                    return computed(supplier, goal, captures);
                }
                match value.term {
                    CapturedTerm::Literal(value) => {
                        Some(Sum::constant(Num::from(i128::from(value))))
                    }
                    CapturedTerm::Const(declaration) => Some(Sum::term(at_entry(
                        Root::ConstGeneric(declaration, IntegerType::U64),
                        Vec::new(),
                    ))),
                    _ => None,
                }
            };
            for projection in projections {
                match projection {
                    GoalProjection::Deref => steps.push(ReadStep::Field(0)),
                    GoalProjection::Field(field) => steps.push(ReadStep::Field(*field)),
                    GoalProjection::Payload { variant, field } => steps.push(ReadStep::Payload {
                        variant: *variant,
                        field: *field,
                    }),
                    GoalProjection::Measure(measure) => steps.push(ReadStep::Measure(*measure)),
                    GoalProjection::Subscript(value) => {
                        steps.push(ReadStep::Index(Shared::new(captured(value)?.linear())))
                    }
                    GoalProjection::Page(value) => {
                        steps.push(ReadStep::Pages);
                        steps.push(ReadStep::Index(Shared::new(captured(value)?.linear())));
                    }
                    GoalProjection::FormalSubscript { ordinal } => {
                        let offset = Sum::term(at_entry(Root::Parameter(*ordinal), Vec::new()));
                        steps.push(ReadStep::Index(Shared::new(offset.linear())));
                    }
                    _ => return None,
                }
            }
            Some(Sum::term(at_entry(Root::Parameter(*ordinal), steps)))
        }
        GoalExpression::Operation { row, arguments, .. } => {
            let operands = arguments
                .iter()
                .map(|argument| computed(supplier, argument, captures))
                .collect::<Option<Vec<_>>>()?;
            let (family, types) = match row {
                GoalOperation::Integer {
                    operation,
                    operand_type,
                } => {
                    if let [left, right] = operands.as_slice()
                        && let Some(sum) = affine(*operation, left, right)
                    {
                        return Some(sum);
                    }
                    (operation.spelling(), vec![*operand_type])
                }
                GoalOperation::NumericConversion {
                    mode: CheckedConversionMode::Exact,
                    source: CheckedNumericType::Integer(source),
                    destination: CheckedNumericType::Integer(destination),
                } => (
                    "cvt",
                    vec![
                        CheckedType::Integer(*source),
                        CheckedType::Integer(*destination),
                    ],
                ),
                _ => return None,
            };
            let applied = Application {
                row: SelectedRow { family, types },
                operands: operands.iter().map(Sum::linear).collect(),
            };
            Some(Sum::term(at_entry(
                Root::Apply(Shared::new(applied)),
                Vec::new(),
            )))
        }
        _ => None,
    }
}

/// The sum `operation` gives of two sums, where its exact result is one.
fn affine(
    operation: CheckedIntegerOperation,
    left: &Sum<Read>,
    right: &Sum<Read>,
) -> Option<Sum<Read>> {
    let plus = |scale: i128| {
        let mut sum = left.clone();
        sum.add_scaled(right, &Num::from(scale));
        sum
    };
    match operation {
        CheckedIntegerOperation::AddExact => Some(plus(1)),
        CheckedIntegerOperation::SubtractExact => Some(plus(-1)),
        CheckedIntegerOperation::MultiplyExact => match (left.as_constant(), right.as_constant()) {
            (Some(scale), _) => Some(right.scaled(scale)),
            (_, Some(scale)) => Some(left.scaled(scale)),
            (None, None) => None,
        },
        _ => None,
    }
}

/// The analysis instructions of `point`'s block from it on, each with its
/// point, the proof instructions left out.
fn following<'f>(
    state: &State<'f>,
    point: Point,
) -> impl Iterator<Item = (Point, &'f IrAnalysisInstruction)> {
    let block = &state.form().blocks[point.block.index()];
    block
        .instructions
        .iter()
        .enumerate()
        .skip(point.index)
        .filter_map(move |(index, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Proof(_)) => None,
            IrInstruction::Analysis(instruction) => Some((Point { index, ..point }, instruction)),
            _ => None,
        })
}

/// The call the judgment at `point` stands before.
fn next_call<'f>(state: &State<'f>, point: Point) -> Result<Made<'f>, StateFailure> {
    match following(state, point).next() {
        Some((
            at,
            IrAnalysisInstruction::Call { call, .. }
            | IrAnalysisInstruction::ContextStart { call, .. },
        )) => Ok(Made {
            call,
            before: at,
            after: Point {
                index: at.index + 1,
                ..at
            },
        }),
        _ => Err(StateFailure(format!(
            "the judgment at {point:?} stands before no call"
        ))),
    }
}

/// The place the write the judgment at `point` stands before writes.
fn next_write(state: &State<'_>, point: Point) -> Result<IrPlaceId, StateFailure> {
    match following(state, point).next() {
        Some((_, IrAnalysisInstruction::Write { place, .. })) => Ok(*place),
        _ => Err(StateFailure(format!(
            "the judgment at {point:?} stands before no write"
        ))),
    }
}

/// The call the judgment at `point` stands after, whose result is delivered
/// there: a call, or the start its await names.
fn returned_call<'f>(state: &State<'f>, point: Point) -> Result<Made<'f>, StateFailure> {
    let block = &state.form().blocks[point.block.index()];
    let last = block.instructions[..point.index]
        .iter()
        .enumerate()
        .rev()
        .find_map(|(index, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Proof(_)) => None,
            IrInstruction::Analysis(instruction) => {
                Some((Point { index, ..point }, Some(instruction)))
            }
            _ => Some((point, None)),
        });
    let made = match last {
        Some((
            at,
            Some(
                IrAnalysisInstruction::Call { call, .. }
                | IrAnalysisInstruction::ContextStart { call, .. },
            ),
        )) => Some((at, &**call)),
        Some((_, Some(IrAnalysisInstruction::ContextAwait { start, .. }))) => {
            started(state, *start)
        }
        _ => None,
    };
    let (before, call) = made
        .ok_or_else(|| StateFailure(format!("the judgment at {point:?} stands after no call")))?;
    Ok(Made {
        call,
        before,
        after: point,
    })
}

/// The judgments that stand behind the record; `None` where the record is no
/// question about places.
pub(crate) fn judgments<'c>(
    function: &'c CheckedFunction,
    record: &ObligationRecord,
) -> Option<&'c [u32]> {
    question(function, record).map(|question| question.judgments.as_slice())
}

/// The question about places the record asks, if it is one.
pub(crate) fn question<'c>(
    function: &'c CheckedFunction,
    record: &ObligationRecord,
) -> Option<&'c CheckedCallSeparation> {
    let ObligationSubject::Source { family, .. } = record.subject else {
        return None;
    };
    let (ObligationFamily::CallSeparation(query)
    | ObligationFamily::ExchangeSeparation(query)
    | ObligationFamily::ReferencePreservation(query)) = family
    else {
        return None;
    };
    function.call_separations.get(query as usize)
}

/// Each judgment of `function` no record of it stands behind, which would
/// leave it unreported.
pub(crate) fn unrecorded(function: &CheckedFunction) -> Vec<u32> {
    let recorded = function
        .obligations
        .iter()
        .filter_map(|record| judgments(function, record))
        .flatten()
        .copied()
        .collect::<std::collections::HashSet<_>>();
    (0..)
        .zip(&function.separations)
        .map(|(number, _)| number)
        .filter(|number| !recorded.contains(number))
        .collect()
}

/// Whether `walk`, which need not be over, proves each judgment of the separation `record`, one no
/// rule of the specification judges never.
pub(crate) fn proved(walk: &Walk<'_>, record: &ObligationRecord) -> bool {
    judgments(walk.context.function, record).is_some_and(|judgments| {
        !judgments.is_empty()
            && judgments.iter().all(|judgment| {
                let settled = walk
                    .separations
                    .get(*judgment as usize)
                    .and_then(Option::as_ref);
                matches!(settled, Some(Ok(settled)) if settled.answer.outcome == Outcome::Proved)
            })
    })
}

/// Gives each record of a judgment the judgment's answer, or lists why it
/// has none.
pub(crate) fn answer_records(walk: &mut Walk<'_>) -> Result<(), StateFailure> {
    let function = walk.context.function;
    let judged = std::mem::take(&mut walk.separations);
    for (index, record) in function.obligations.iter().enumerate() {
        let number =
            u32::try_from(index).map_err(|_| StateFailure("too many records".to_owned()))?;
        if !obligations::kind(function, record).separation() {
            continue;
        }
        let Some(judgments) = judgments(function, record).filter(|judgments| !judgments.is_empty())
        else {
            return Err(StateFailure(format!(
                "the separation record {number} has no judgment"
            )));
        };
        let mut kept: Option<&Answer> = None;
        let mut stopped = None;
        for judgment in judgments {
            match judged.get(*judgment as usize).and_then(Option::as_ref) {
                None => {
                    stopped.get_or_insert(Unsupported::Unreached);
                }
                Some(Err(why)) => stopped = Some(why.clone()),
                // The first not proved, else one proved only where the
                // state is contradictory, stands for them all.
                Some(Ok(Settled { answer, .. })) => {
                    let weaker = kept.is_none_or(|kept| {
                        kept.outcome == Outcome::Proved
                            && (answer.outcome != Outcome::Proved
                                || answer.contradictory == Some(true)
                                    && kept.contradictory != Some(true))
                    });
                    if weaker {
                        kept = Some(answer);
                    }
                }
            }
        }
        match (stopped, kept) {
            (Some(why), _) => walk.stop(number, why),
            (None, Some(answer)) => {
                walk.sources.answers[index] = Slot::One(Box::new(answer.clone()))
            }
            (None, None) => {}
        }
    }
    walk.sources.separations = judged;
    Ok(())
}
